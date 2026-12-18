-- Prove2me | Definitions.hex_e4.hex_fd.Def_OptCorrEqEFG_T5K_MGA
-- name    : OptCorrEqEFG_T5K_MGA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:02:34.307473+00:00
-- url     : https://prove2.me/theorems/e4fd9fc2-4254-5f58-90bf-4b4906973dd8
-- title:
--   Theorem 5 proof library: reach and value decompositions
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains general facts on extensive-form games: the reach probability factors into the player's own factor and the opponents' factor, and the deviation gain at an information set is a weighted sum of value differences.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_52.hex_82.Def_OptCorrEqEFG_NashSystem
section PK_Sol5_MGAME_Efg
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace OptCorrEqEFG.T5.MG
open Classical
open OptCorrEqEFG OptCorrEqEFG.EFG
variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)
theorem path_succ (hg : G.WellFormed) {w u : V} {l} (e : G.inEdge w = some (u,l)) :
    G.path w = G.path u ++ [(u,l)] := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  let below (v : V) := Finset.univ.filter (fun z => r z < r v)
  have smaller {x y : V} (h : r x < r y) : (below x).card < (below y).card := by
    apply Finset.card_lt_card
    have sub : below x ⊆ below y := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz).2 : r z < r x).trans h⟩
    apply (Finset.ssubset_iff_of_subset sub).2
    exact ⟨x,by simp [below,h],by simp [below]⟩
  have stable (k : ℕ) (v : V) (hk : (below v).card ≤ k) :
      G.pathAux (k+1) v = G.pathAux k v := by
    induction k generalizing v with
    | zero =>
      cases he : G.inEdge v with
      | none => simp [pathAux,he]
      | some pl => obtain ⟨p,b⟩ := pl; have := smaller (hr v p b he); omega
    | succ k ih =>
      cases he : G.inEdge v with
      | none => simp [pathAux,he]
      | some pl =>
        obtain ⟨p,b⟩ := pl
        have h := smaller (hr v p b he)
        simpa only [pathAux,he,List.append_cancel_right_eq] using
          congrArg (fun t => t ++ [(p,b)]) (ih p (by omega))
  unfold path
  rw [← stable (Fintype.card V) w (Finset.card_le_univ _)]
  simp only [pathAux,e]
theorem root_path {w : V} (e : G.inEdge w = none) : G.path w = [] := by
  unfold path
  cases Fintype.card V <;> simp [pathAux,e]
theorem prior_rank (r : V → ℕ)
    (hr : ∀ v u l, G.inEdge v = some (u,l) → r u < r v)
    (v : V) : ∀ u l, (u,l) ∈ G.path v → r u < r v := by
  have aux (k) (w : V) : ∀ u l, (u,l) ∈ G.pathAux k w → r u < r w := by
    induction k generalizing w with
    | zero => simp [pathAux]
    | succ k ih =>
      cases he : G.inEdge w with
      | none => simp [pathAux,he]
      | some pl =>
        obtain ⟨p,b⟩ := pl
        intro u l hm
        simp only [pathAux,he,List.mem_append,List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact (ih p u l hm).trans (hr _ _ _ he)
        · cases hm; exact hr _ _ _ he
  exact aux _ v
theorem from_rec (hg : G.WellFormed) (τ : G.BProf) {w u : V} {l}
    (he : G.inEdge w = some (u,l)) (v : V) (hne : v ≠ w) :
    G.reachFrom τ v w = G.reachFrom τ v u * G.edgeWeight τ (u,l) := by
  classical
  have hp := path_succ G hg he
  have iff' : G.Reaches v w ↔ G.Reaches v u := by
    simp [Reaches,hp,hne,or_comm,or_left_comm,exists_or]
  by_cases hv : G.Reaches v u
  · have pref (z : V) (hz : G.Reaches v z) : (G.path v).length ≤ (G.path z).length := by
      obtain ⟨r,hr⟩ := hg.acyclic
      induction z using (measure r).wf.induction with
      | h z ih =>
        rcases hz with rfl | ⟨c,hc⟩
        · rfl
        cases hpar : G.inEdge z with
        | none => simp [root_path G hpar] at hc
        | some pl =>
          obtain ⟨y,b⟩ := pl
          rw [path_succ G hg hpar] at hc ⊢
          apply Nat.le_trans (m := (G.path y).length)
          · apply ih y (hr _ _ _ hpar)
            rcases List.mem_append.mp hc with hm | hm
            · exact Or.inr ⟨c,hm⟩
            · simp only [List.mem_singleton,Prod.mk.injEq] at hm
              exact Or.inl hm.1
          · simp
    simp [reachFrom,hv,iff'.2 hv,hp,List.drop_append,pref u hv,
      Nat.sub_eq_zero_of_le (pref u hv)]
  · simp [reachFrom,hv,iff',hv]
theorem reach_nn (hg : G.WellFormed) (τ : G.BProf) (hτ : G.IsBehavioral τ) (w : V) :
    0 ≤ G.reach τ w := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction w using (measure r).wf.induction with
  | h w ih =>
    cases he : G.inEdge w with
    | none => simp [reach,root_path G he]
    | some pl =>
      obtain ⟨v,l⟩ := pl
      have eqn : G.reach τ w = G.reach τ v * G.edgeWeight τ (v,l) := by
        simp [reach,path_succ G hg he]
      rw [eqn]
      apply mul_nonneg (ih v (hr _ _ _ he))
      cases hk : G.kind v with
      | leaf _ => cases l <;> simp [edgeWeight,hk]
      | chance =>
        obtain ⟨q,rfl,hq⟩ := hg.chance_label w v l he hk
        simpa [edgeWeight,hk] using hq
      | player j J =>
        cases l with
        | inl _ => simp [edgeWeight,hk]
        | inr a =>
          simp only [edgeWeight,hk,bval]
          split <;> try rfl
          split <;> try rfl
          exact (hτ _ _).1 _
noncomputable def oppF (τ : G.BProf) (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : ℝ :=
  match G.kind e.1, e.2 with
  | .player j _, .inr _ => if j = i then 1 else G.edgeWeight τ e
  | _, _ => G.edgeWeight τ e
theorem opp_def (τ : G.BProf) (i : Fin G.n) (v : V) :
    G.opponentsReach τ i v = ((G.path v).map (oppF G τ i)).prod := rfl
theorem opp_succ (hg : G.WellFormed) (τ : G.BProf) (i : Fin G.n) {w u : V} {l}
    (he : G.inEdge w = some (u,l)) :
    G.opponentsReach τ i w = G.opponentsReach τ i u * oppF G τ i (u,l) := by
  simp [opp_def, path_succ G hg he]
theorem opp_root (τ : G.BProf) (i : Fin G.n) {w : V} (he : G.inEdge w = none) :
    G.opponentsReach τ i w = 1 := by
  simp [opp_def, root_path G he]
theorem edgeWeight_nn (hg : G.WellFormed) (τ : G.BProf) (i : Fin G.n)
    (hτ : ∀ j, j ≠ i → G.IsBStrat (τ j)) {w u : V} {l} (he : G.inEdge w = some (u,l)) :
    0 ≤ oppF G τ i (u,l) := by
  rcases l with q | a
  · cases hk : G.kind u with
    | leaf _ => simp [oppF, edgeWeight, hk]
    | chance =>
      obtain ⟨q',hq,hq0⟩ := hg.chance_label w u _ he hk
      cases hq; simpa [oppF, edgeWeight, hk] using hq0
    | player j J => simp [oppF, edgeWeight, hk]
  · cases hk : G.kind u with
    | leaf _ => simp [oppF, edgeWeight, hk]
    | chance => simp [oppF, edgeWeight, hk]
    | player j J =>
      by_cases hj : j = i
      · simp [oppF, hk, hj]
      · simp only [oppF, hk, hj, if_false, edgeWeight, bval]
        split <;> try rfl
        split <;> try rfl
        exact (hτ j hj _).1 _
theorem opp_nn (hg : G.WellFormed) (τ : G.BProf) (i : Fin G.n)
    (hτ : ∀ j, j ≠ i → G.IsBStrat (τ j)) (w : V) : 0 ≤ G.opponentsReach τ i w := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction w using (measure r).wf.induction with
  | h w ih =>
    cases he : G.inEdge w with
    | none => simp [opp_root G τ i he]
    | some pl =>
      obtain ⟨v,l⟩ := pl
      rw [opp_succ G hg τ i he]
      exact mul_nonneg (ih v (hr _ _ _ he)) (edgeWeight_nn G hg τ i hτ he)
theorem reachFrom_self (τ : G.BProf) (v : V) : G.reachFrom τ v v = 1 := by
  simp [reachFrom, Reaches]
theorem child_not_reach (hg : G.WellFormed) {c v : V} {l} (he : G.inEdge c = some (v,l)) :
    ¬ G.Reaches c v := by
  obtain ⟨r,hr⟩ := hg.acyclic
  have h1 := hr _ _ _ he
  rintro (e | ⟨b,hb⟩)
  · subst e; exact (lt_irrefl _ h1)
  · exact (lt_asymm (prior_rank G r hr _ _ _ hb)) h1
theorem reachFrom_not (τ : G.BProf) {v w : V} (h : ¬ G.Reaches v w) : G.reachFrom τ v w = 0 := by
  simp [reachFrom, h]
noncomputable def childW (τ : G.BProf) (v c : V) : ℝ :=
  match G.inEdge c with
  | some (u,l) => if u = v then G.edgeWeight τ (u,l) else 0
  | none => 0
theorem first_step (hg : G.WellFormed) (τ : G.BProf) (v ℓ : V) (hne : v ≠ ℓ) :
    G.reachFrom τ v ℓ = ∑ c, childW G τ v c * G.reachFrom τ c ℓ := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction ℓ using (measure r).wf.induction generalizing v with
  | h ℓ ih =>
    cases hℓ : G.inEdge ℓ with
    | none =>
      have h0 (z : V) (hz : z ≠ ℓ) : G.reachFrom τ z ℓ = 0 := by
        apply reachFrom_not
        rintro (e | ⟨b,hb⟩)
        · exact hz e
        · simp [root_path G hℓ] at hb
      rw [h0 v hne]
      symm
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : c = ℓ
      · subst hc; simp [childW, hℓ]
      · rw [h0 c hc, mul_zero]
    | some pl =>
      obtain ⟨u,l⟩ := pl
      rw [from_rec G hg τ hℓ v hne]
      by_cases huv : u = v
      · subst huv
        rw [reachFrom_self, one_mul]
        rw [Finset.sum_eq_single ℓ]
        · simp [childW, hℓ, reachFrom_self]
        · intro c _ hc
          rw [from_rec G hg τ hℓ c hc]
          cases hc' : G.inEdge c with
          | none => simp [childW, hc']
          | some pl' =>
            obtain ⟨u',l'⟩ := pl'
            by_cases hu' : u' = u
            · subst hu'
              rw [reachFrom_not G τ (child_not_reach G hg hc')]
              simp
            · simp [childW, hc', hu']
        · simp
      · rw [ih u (hr _ _ _ hℓ) v (Ne.symm huv), Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : c = ℓ
        · subst hc; simp [childW, hℓ, huv]
        · rw [from_rec G hg τ hℓ c hc]; ring
theorem reach_decomp (hg : G.WellFormed) (τ : G.BProf) (v ℓ : V) :
    G.reachFrom τ v ℓ = (if ℓ = v then 1 else 0) + ∑ c, childW G τ v c * G.reachFrom τ c ℓ := by
  by_cases h : ℓ = v
  · subst h
    rw [reachFrom_self, if_pos rfl]
    have : ∑ c, childW G τ ℓ c * G.reachFrom τ c ℓ = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      cases hc : G.inEdge c with
      | none => simp [childW, hc]
      | some pl =>
        obtain ⟨u,l⟩ := pl
        by_cases hu : u = ℓ
        · subst hu; rw [reachFrom_not G τ (child_not_reach G hg hc)]; simp
        · simp [childW, hc, hu]
    rw [this]; simp
  · rw [if_neg h, zero_add]; exact first_step G hg τ v ℓ (Ne.symm h)
noncomputable def val (τ : G.BProf) (i : Fin G.n) (v : V) : ℝ :=
  ∑ ℓ ∈ G.leaves, G.reachFrom τ v ℓ * G.util ℓ i
theorem util_of_not_leaf (v : V) (i : Fin G.n) (h : v ∉ G.leaves) : G.util v i = 0 := by
  have hl : ¬ G.IsLeaf v := by simpa [leaves] using h
  unfold util
  cases hk : G.kind v with
  | leaf u => exact absurd ⟨u, hk⟩ hl
  | chance => rfl
  | player _ _ => rfl
theorem val_rec (hg : G.WellFormed) (τ : G.BProf) (i : Fin G.n) (v : V) :
    val G τ i v = G.util v i + ∑ c, childW G τ v c * val G τ i c := by
  unfold val
  simp_rw [reach_decomp G hg τ v, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (util_of_not_leaf G v i h).symm
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro ℓ _
    ring
def own (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1, e.2 with
  | NodeKind.player j I, Sum.inr a => if j = i then some (I,a) else none
  | _, _ => none
theorem factor (τ : G.BProf) (i : Fin G.n) (α : G.BStrat i)
    (p : List (V × (ℚ ⊕ ℕ))) :
    (p.map (G.edgeWeight (G.bdeviate τ i α))).prod =
      ((p.filterMap (own G i)).map (fun z => G.bval (G.bdeviate τ i α) i z.1 z.2)).prod *
      (p.map (fun e => if (own G i e).isSome then 1 else G.edgeWeight τ e)).prod := by
  induction p with
  | nil => simp
  | cons e p ih =>
    let f := fun z : ℕ × ℕ => G.bval (G.bdeviate τ i α) i z.1 z.2
    have step : G.edgeWeight (G.bdeviate τ i α) e =
        ((own G i e).map f).getD 1 *
        (if (own G i e).isSome then 1 else G.edgeWeight τ e) := by
      rcases e with ⟨u, l⟩
      cases hk : G.kind u with
      | player j I =>
        cases l with
        | inl q => simp [own, edgeWeight, hk]
        | inr a =>
          by_cases hj : j = i
          · subst j; simp [f, own, hk, edgeWeight]
          · simp [own, hk, hj, edgeWeight, bval, bdeviate]
      | chance => cases l <;> simp [own, hk, edgeWeight]
      | leaf u' => cases l <;> simp [own, hk, edgeWeight]
    simp only [List.map_cons, List.prod_cons, ih, step, List.filterMap_cons]
    cases ho : own G i e with
    | none => simp <;> ring
    | some z => simp [f] <;> ring
theorem filterMap_own (i : Fin G.n) (v : V) : (G.path v).filterMap (own G i) = G.hist i v := rfl
theorem own_opp (τ : G.BProf) (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) :
    (if (own G i e).isSome then 1 else G.edgeWeight τ e) = oppF G τ i e := by
  rcases e with ⟨u, l⟩
  cases hk : G.kind u with
  | leaf _ => cases l <;> simp [own, oppF, hk]
  | chance => cases l <;> simp [own, oppF, hk]
  | player j J =>
    cases l with
    | inl q => simp [own, oppF, hk]
    | inr a => by_cases hj : j = i <;> simp [own, oppF, hk, hj]
noncomputable def ownP (τ : G.BProf) (i : Fin G.n) (α : G.BStrat i) (v : V) : ℝ :=
  ((G.hist i v).map (fun z => G.bval (G.bdeviate τ i α) i z.1 z.2)).prod
theorem reach_dev (τ : G.BProf) (i : Fin G.n) (α : G.BStrat i) (v : V) :
    G.reach (G.bdeviate τ i α) v = ownP G τ i α v * G.opponentsReach τ i v := by
  unfold reach ownP
  rw [factor, filterMap_own, opp_def]
  congr 1
  congr 1
  exact List.map_congr_left (fun e _ => own_opp G τ i e)
noncomputable def WI (τ : G.BProf) (i : Fin G.n) (I : ℕ) : ℝ :=
  ∑ u ∈ Finset.univ.filter (G.InInfo i I), G.opponentsReach τ i u
theorem reachInfo_dev (hp : G.PerfectRecall) (τ : G.BProf) (i : Fin G.n) (α : G.BStrat i)
    (I : ℕ) (v : V) (hv : G.InInfo i I v) :
    G.reachInfo (G.bdeviate τ i α) i I = ownP G τ i α v * WI G τ i I := by
  unfold reachInfo WI
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [reach_dev]
  unfold ownP
  rw [hp i I u v (Finset.mem_filter.mp hu).2 hv]
theorem path_edge (v : V) : ∀ e ∈ G.path v, ∃ c, G.inEdge c = some e := by
  have aux (k : ℕ) (w : V) : ∀ e ∈ G.pathAux k w, ∃ c, G.inEdge c = some e := by
    induction k generalizing w with
    | zero => simp [pathAux]
    | succ k ih =>
      cases he : G.inEdge w with
      | none => simp [pathAux, he]
      | some pl =>
        intro e hm
        simp only [pathAux, he, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact ih _ e hm
        · exact ⟨w, by rw [he, hm]⟩
  exact aux _ v
theorem hist_valid (hg : G.WellFormed) (i : Fin G.n) (v : V) (z : ℕ × ℕ) (hz : z ∈ G.hist i v) :
    z.1 < G.numInfo i ∧ z.2 < G.numAct i z.1 := by
  unfold hist at hz
  obtain ⟨⟨u, l⟩, he, hf⟩ := List.mem_filterMap.mp hz
  obtain ⟨c, hc⟩ := path_edge G v _ he
  cases hk : G.kind u with
  | leaf _ => simp [hk] at hf
  | chance => simp [hk] at hf
  | player j J =>
    cases l with
    | inl q => simp [hk] at hf
    | inr a =>
      by_cases hj : j = i
      · subst hj
        simp only [hk, if_true, Option.some.injEq] at hf
        subst hf
        obtain ⟨hJ, _, lab, _⟩ := hg.player_node u j J hk
        obtain ⟨a', ha', hlt⟩ := lab c _ hc
        cases ha'
        exact ⟨hJ, hlt⟩
      · simp [hk, hj] at hf
theorem numAct_pos (hg : G.WellFormed) (i : Fin G.n) (I : Fin (G.numInfo i)) : 0 < G.numAct i I.val := by
  obtain ⟨u, hu⟩ := hg.info_nonempty i I.val I.isLt
  exact (hg.player_node u i I.val hu).2.1
noncomputable def unif (i : Fin G.n) : G.BStrat i := fun I _ => 1 / (G.numAct i I.val : ℝ)
theorem unif_bstrat (hg : G.WellFormed) (i : Fin G.n) : G.IsBStrat (unif G i) := by
  intro I
  have h := numAct_pos G hg i I
  refine ⟨fun a => by unfold unif; positivity, ?_⟩
  simp only [unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem ownP_unif_pos (hg : G.WellFormed) (τ : G.BProf) (i : Fin G.n) (v : V) :
    0 < ownP G τ i (unif G i) v := by
  unfold ownP
  apply List.prod_pos
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  obtain ⟨h1, h2⟩ := hist_valid G hg i v z hz
  have hpos : 0 < G.numAct i z.1 := lt_of_le_of_lt (Nat.zero_le _) h2
  simp only [bval, dif_pos h1, dif_pos h2, bdeviate, Function.update_self, unif]
  positivity
theorem ownP_nn (τ : G.BProf) (i : Fin G.n) (α : G.BStrat i) (hα : G.IsBStrat α) (v : V) :
    0 ≤ ownP G τ i α v := by
  unfold ownP
  apply List.prod_nonneg
  intro y hy
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
  simp only [bval, bdeviate, Function.update_self]
  split <;> try rfl
  split <;> try rfl
  exact (hα _).1 _
theorem WI_nn (hg : G.WellFormed) (τ : G.BProf) (i : Fin G.n)
    (hτ : ∀ j, j ≠ i → G.IsBStrat (τ j)) (I : ℕ) : 0 ≤ WI G τ i I :=
  Finset.sum_nonneg fun u _ => opp_nn G hg τ i hτ u
theorem reachable_iff (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf) (i : Fin G.n)
    (hτ : ∀ j, j ≠ i → G.IsBStrat (τ j)) (I : ℕ) :
    G.ReachableUnder τ i I ↔ 0 < WI G τ i I := by
  constructor
  · rintro ⟨α, hα, hpos⟩
    by_cases hex : ∃ v, G.InInfo i I v
    · obtain ⟨v, hv⟩ := hex
      rw [reachInfo_dev G hp τ i α I v hv] at hpos
      exact pos_of_mul_pos_right hpos (ownP_nn G τ i α hα v)
    · exfalso
      have : G.reachInfo (G.bdeviate τ i α) i I = 0 := by
        unfold reachInfo
        apply Finset.sum_eq_zero
        intro u hu
        exact absurd ⟨u, (Finset.mem_filter.mp hu).2⟩ hex
      linarith
  · intro hW
    have hex : ∃ v, G.InInfo i I v := by
      by_contra hn
      push Not at hn
      have : WI G τ i I = 0 := by
        unfold WI
        apply Finset.sum_eq_zero
        intro u hu
        exact absurd (Finset.mem_filter.mp hu).2 (hn u)
      linarith
    obtain ⟨v, hv⟩ := hex
    refine ⟨unif G i, unif_bstrat G hg i, ?_⟩
    rw [reachInfo_dev G hp τ i _ I v hv]
    exact mul_pos (ownP_unif_pos G hg τ i v) hW
theorem infoDist_eq (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf) (i : Fin G.n)
    (hτ : ∀ j, j ≠ i → G.IsBStrat (τ j)) (I : ℕ) (hW : 0 < WI G τ i I) (v : V) :
    G.infoDist τ i I v = ind (G.InInfo i I v) * G.opponentsReach τ i v / WI G τ i I := by
  have hr : G.ReachableUnder τ i I := (reachable_iff G hg hp τ i hτ I).2 hW
  unfold infoDist
  rw [dif_pos hr]
  obtain ⟨hα, hpos⟩ := Classical.choose_spec hr
  by_cases hv : G.InInfo i I v
  · rw [reachInfo_dev G hp τ i _ I v hv] at hpos ⊢
    rw [reach_dev]
    have hne : ownP G τ i (Classical.choose hr) v ≠ 0 := by
      intro h; rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
    field_simp
  · simp [ind, hv]
noncomputable def aft (τ : G.BProf) (i : Fin G.n) (v : V) (a : ℕ) : ℝ :=
  match G.actChild v a with
  | some w => val G τ i w
  | none => 0
theorem delta_eq (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf) (i : Fin G.n)
    (hτ : ∀ j, j ≠ i → G.IsBStrat (τ j)) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val))
    (hW : 0 < WI G τ i I.val) :
    G.delta τ i I a = (∑ v ∈ Finset.univ.filter (G.InInfo i I.val),
      G.opponentsReach τ i v * (aft G τ i v a.val - val G τ i v)) / WI G τ i I.val := by
  have hr : G.ReachableUnder τ i I.val := (reachable_iff G hg hp τ i hτ I.val).2 hW
  have hA : G.expFromAct τ i I.val a.val = ∑ v ∈ Finset.univ.filter (G.InInfo i I.val),
      G.infoDist τ i I.val v * aft G τ i v a.val := by
    unfold expFromAct
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    unfold aft val
    cases G.actChild v a.val with
    | none => simp
    | some w =>
      simp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      ring
  have hI : G.expFromInfo τ i I.val = ∑ v ∈ Finset.univ.filter (G.InInfo i I.val),
      G.infoDist τ i I.val v * val G τ i v := by
    unfold expFromInfo
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    unfold val
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ _
    ring
  unfold delta
  rw [if_pos hr, hA, hI, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v hv
  rw [infoDist_eq G hg hp τ i hτ I.val hW v]
  simp only [ind, if_pos (Finset.mem_filter.mp hv).2]
  ring

end OptCorrEqEFG.T5.MG
end PK_Sol5_MGAME_Efg


