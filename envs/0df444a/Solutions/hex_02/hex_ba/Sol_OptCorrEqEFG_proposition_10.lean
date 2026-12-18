-- Prove2me | solution 1 for OptCorrEqEFG.proposition_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:49:24.967852+00:00
-- url     : https://prove2.me/submissions/ebfaf259-89fa-4ba5-a382-67a812652419

import Theorems.hex_f8.hex_f0.Thm_OptCorrEqEFG_proposition_6
import Definitions.hex_9e.hex_e4.Def_OptCorrEqEFG_Sys
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
open Classical
open OptCorrEqEFG OptCorrEqEFG.EFG
variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

private theorem path_succ (hg : G.WellFormed) {w u : V} {l} (e : G.inEdge w = some (u,l)) :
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

private theorem root_path {w : V} (e : G.inEdge w = none) : G.path w = [] := by
  unfold path
  cases Fintype.card V <;> simp [pathAux,e]


private def lab (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1, e.2 with
  | .player j I, .inr a => if j = i then some (I,a) else none
  | _, _ => none

private theorem hist_step (hg : G.WellFormed) (i : Fin G.n) {w v : V} {l}
    (he : G.inEdge w = some (v,l)) :
    G.hist i w = G.hist i v ++ (lab G i (v,l)).toList := by
  change (G.path w).filterMap (lab G i) = _;rw [path_succ G hg he]
  rw [List.filterMap_append]; congr 1

private theorem at_info (hp : G.PerfectRecall) (i) (I) (v : V) (h : G.InInfo i I v) :
    G.infoHist i I = G.hist i v := by
  unfold infoHist
  split
  next he => exact hp i I _ _ (Classical.choose_spec he) h
  next he => exact (he ⟨v,h⟩).elim

private theorem hist_entry (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I a : ℕ) (v : V)
    (hm : (I,a) ∈ G.hist i v) : (G.infoHist i I ++ [(I,a)]) <+: G.hist i v := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [hist,root_path G he] at hm
    | some pl =>
      obtain ⟨u,l⟩ := pl
      rw [hist_step G hg i he] at hm ⊢
      rcases List.mem_append.mp hm with hm|hm
      · exact (ih u (hr _ _ _ he) hm).trans (List.prefix_append ..)
      · cases hk : G.kind u <;> cases l <;> simp [lab,hk] at hm ⊢
        obtain ⟨rfl,rfl,rfl⟩ := hm
        simp [at_info G hp _ _ u hk]
private theorem no_self (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I a : ℕ) :
    (I,a) ∉ G.infoHist i I := by
  intro hm
  unfold infoHist at hm
  split at hm
  next he =>
    have pref := hist_entry G hg hp i I a _ hm
    rw [at_info G hp _ _ _ (Classical.choose_spec he)] at pref
    have := pref.length_le; simp at this
  next => simp at hm

private theorem unique_info (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (v : V) :
    ((G.hist i v).map Prod.fst).Nodup := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [hist,root_path G he]
    | some pl =>
      obtain ⟨u,l⟩ := pl
      have hu := ih u (hr _ _ _ he)
      rw [hist_step G hg i he,List.map_append]
      cases hk : G.kind u <;> cases l <;> simp [lab,hk,hu,List.nodup_append]
      rename_i j I b
      by_cases hij : j = i
      · subst j; simp
        intro a x hm he;subst a
        exact no_self G hg hp i I x ((at_info G hp i I u hk).symm ▸ hm)
      · simp [hij]

private theorem below_iff (hg : G.WellFormed) (i) (I) (v : V) (hl : G.IsLeaf v) :
    G.BelowInfo i I v ↔ ∃ a, (I,a) ∈ G.hist i v := by
  constructor
  · rintro ⟨u,hu,rfl|⟨l,hm⟩⟩
    · obtain ⟨uu,he⟩ := hl
      cases (show G.kind u = _ from hu).symm.trans he
    · have exists_edge (z : V) (hm' : (u,l) ∈ G.path z) : ∃ w, G.inEdge w = some (u,l) := by
        obtain ⟨r,hr⟩ := hg.acyclic
        induction z using (measure r).wf.induction with
        | h z ih =>
          cases he : G.inEdge z with
          | none => simp [root_path G he] at hm'
          | some pl =>
            obtain ⟨p,b⟩ := pl
            rw [path_succ G hg he] at hm'
            rcases List.mem_append.mp hm' with hm'|hm'
            · exact ih p (hr _ _ _ he) hm'
            · simp only [List.mem_singleton] at hm'
              exact ⟨z,hm'.symm ▸ he⟩
      obtain ⟨w,hw⟩ := exists_edge v hm
      obtain ⟨a,rfl,_⟩ := (hg.player_node u i I hu).2.2.1 _ _ hw
      refine ⟨a,List.mem_filterMap.mpr ⟨_,hm,?_⟩⟩
      simp [show G.kind u = _ from hu]
  · rintro ⟨a,ha⟩
    obtain ⟨⟨u,l⟩,hm,hu⟩ := List.mem_filterMap.mp ha
    change lab G i (u,l) = some (I,a) at hu
    cases hk : G.kind u <;> cases l <;> simp [lab,hk] at hu
    obtain ⟨rfl,rfl,rfl⟩ := hu
    exact ⟨u,hk,Or.inr ⟨_,hm⟩⟩

private theorem member_of_pre {α : Type} {x : α} {h t : List α}
    (hp : h ++ [x] <+: t) : x ∈ t := hp.subset (by simp)

private theorem act_update {i : Fin G.n} (σ : G.Strat i) (I : Fin (G.numInfo i))
    (a : Fin (G.numAct i I.val)) (k : ℕ) :
    G.stratAct (Function.update σ I a) k = if k = I.val then some a.val else G.stratAct σ k := by
  by_cases he : k = I.val
  · subst k; simp [stratAct,I.isLt]
  · by_cases hk : k < G.numInfo i
    · have hn : (⟨k,hk⟩ : Fin (G.numInfo i)) ≠ I := fun h => he (congrArg Fin.val h)
      simp [stratAct,he,hk,Function.update_of_ne hn]
    · simp [stratAct,hk,he]

private theorem af_split (hg : G.WellFormed) (hp : G.PerfectRecall)
    (σ : G.Prof) (i : Fin G.n) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val))
    (v : V) (hl : G.IsLeaf v) :
    (G.ProfCons (G.deviate σ i (Function.update (σ i) I a)) v ∧ G.BelowInfo i I.val v) ↔
    (G.infoHist i I.val ++ [(I.val,a.val)] <+: G.hist i v) ∧ G.ProfConsH σ (G.devAFCCE v i I.val) := by
  classical
  by_cases hb : G.BelowInfo i I.val v
  · obtain ⟨b,hm⟩ := (below_iff G hg i _ v hl).mp hb
    obtain ⟨t,ht⟩ := hist_entry G hg hp i _ _ v hm
    have hn := unique_info G hg hp i v
    rw [← ht] at hn
    have hpre (p : ℕ × ℕ) (hm : p ∈ G.infoHist i I.val) : p.1 ≠ I.val := by
      rintro he
      exact no_self G hg hp i I.val p.2 (by simpa [← he] using hm)
    have hpost (p : ℕ × ℕ) (hm : p ∈ t) : p.1 ≠ I.val := by
      rw [List.map_append,List.map_append,List.nodup_append] at hn
      intro he
      exact hn.2.2 I.val (by simp) I.val (by simpa only [he] using (List.mem_map_of_mem (f := Prod.fst) hm)) rfl
    have own : G.StratCons (Function.update (σ i) I a) (G.hist i v) ↔
        a.val = b ∧ G.StratCons (σ i) (G.infoHist i I.val ++ t) := by
      rw [← ht]
      constructor
      · intro honor
        have hmid := honor (I.val,b) (by simp)
        rw [act_update] at hmid
        refine ⟨by simpa using hmid,?_⟩
        intro p hm
        rcases List.mem_append.mp hm with h|h
        · simpa [act_update,hpre p h] using (honor p (by simp [h]))
        · simpa [act_update,hpost p h] using (honor p (by simp [h]))
      · rintro ⟨rfl,h⟩ p hm
        rcases List.mem_append.mp hm with hm|hm
        · rcases List.mem_append.mp hm with hm|hm
          · simpa [act_update,hpre p hm] using h p (by simp [hm])
          · simp only [List.mem_singleton] at hm;subst p;simp [act_update]
        · simpa [act_update,hpost p hm] using h p (by simp [hm])
    have pref : (G.infoHist i I.val ++ [(I.val,a.val)] <+: G.hist i v) ↔ a.val = b := by
      rw [← ht,List.append_assoc];simp
    have hd : (G.hist i v).drop ((G.infoHist i I.val).length + 1) = t := by
      rw [← ht]; simpa using (List.drop_left (l₁ := G.infoHist i I.val ++ [(I.val,b)]) (l₂ := t))
    rw [pref,and_iff_left hb]
    constructor
    · intro h
      have hh : G.StratCons (Function.update (σ i) I a) (G.hist i v) := by simpa [deviate,histTuple] using h i
      refine ⟨(own.mp hh).1,?_⟩
      intro j
      by_cases hj : j = i
      · subst j;simpa [devAFCCE,hd] using (own.mp hh).2
      · simpa [devAFCCE,deviate,Function.update_of_ne hj] using h j
    · rintro ⟨he,h⟩ j
      by_cases hj : j = i
      · subst j; apply (show G.StratCons _ _ → _ from fun h' => by simpa [deviate,histTuple] using h')
        apply own.mpr;exact ⟨he,by simpa [devAFCCE,hd] using h i⟩
      · simpa [devAFCCE,deviate,Function.update_of_ne hj] using h j
  · have hn : ¬ (G.infoHist i I.val ++ [(I.val,a.val)] <+: G.hist i v) :=
      fun h => hb ((below_iff G hg i _ v hl).mpr ⟨_,member_of_pre h⟩)
    simp [hb,hn]

private noncomputable def moment (μ : G.Prof → ℝ) (h : G.HTuple) : ℝ :=
  ∑ σ, μ σ * ind (G.ProfConsH σ h)

private theorem small_sys (hg : G.WellFormed) (hp : G.PerfectRecall) (μ : G.Prof → ℝ)
    (hμ : G.IsPlan μ) (H : Finset G.HTuple) :
    ∃ S : Finset G.Prof, S.card ≤ H.card + 1 ∧ ∃ x, G.SysC S H x (moment G μ) := by
  classical
  obtain ⟨S,x,hx,hS,hcard,hmatch⟩ := proposition_6 G hg hp μ hμ H
  refine ⟨S,hcard,x,?_,?_,?_⟩
  · intro σ _
    exact ⟨hx.1 σ, hx.2 ▸ Finset.single_le_sum (fun z _ => hx.1 z) (Finset.mem_univ σ)⟩
  · rw [hS,Finset.sum_filter,← hx.2]
    apply Finset.sum_congr rfl;intro σ _;by_cases he : x σ = 0 <;> simp [he]
  · intro h hm
    rw [moment,hmatch h hm,hS,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _; by_cases he : x σ = 0 <;> simp [he]

private theorem plan_of_sys {S : Finset G.Prof} {H : Finset G.HTuple} {x p}
    (hc : G.SysC S H x p) :
    ∃ μ, G.IsPlan μ ∧ ∀ h ∈ H, p h = moment G μ h := by
  classical
  refine ⟨fun σ => if σ ∈ S then x σ else 0,⟨?_,?_⟩,?_⟩
  · intro σ;dsimp only;split_ifs with hm;exact (hc.1 _ hm).1;exact le_rfl
  · simpa [Finset.sum_ite_mem] using hc.2.1
  · intro h hm
    rw [hc.2.2 h hm,moment]
    simp [ite_mul,Finset.sum_ite_mem]

private theorem sum_moment (μ : G.Prof → ℝ) (c : V → ℝ) (hs : V → G.HTuple) :
    (∑ σ, ∑ v ∈ G.leaves, μ σ * c v * ind (G.ProfConsH σ (hs v))) =
      ∑ v ∈ G.leaves, c v * moment G μ (hs v) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _;rw [moment,Finset.mul_sum]
  apply Finset.sum_congr rfl;intros;ring

private theorem threshold_moment (μ : G.Prof → ℝ) (ω : Fin G.n → ℚ) :
    G.expObj μ ω = ∑ v ∈ G.leaves, (∑ i, (ω i : ℝ) * G.util v i) * G.chanceProb v * moment G μ (G.histTuple v) := by
  unfold expObj
  have hpay (i : Fin G.n) : G.expPay μ i = ∑ v ∈ G.leaves, (G.chanceProb v * G.util v i) * moment G μ (G.histTuple v) := by
    rw [← sum_moment];unfold expPay
    apply Finset.sum_congr rfl;intro σ _;apply Finset.sum_congr rfl;intro v _
    unfold ProfCons;ring
  simp only [hpay,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v _;simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl;intros;ring

private theorem aggregate (μ : G.Prof → ℝ) (i : Fin G.n) (A B : G.Prof → V → Prop)
    (C : V → Prop) (h : V → G.HTuple)
    (he : ∀ σ v, v ∈ G.leaves → (A σ v ∧ B σ v ↔ C v ∧ G.ProfConsH σ (h v))) :
    (∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (A σ v) * ind (B σ v)) =
     ∑ v ∈ G.leaves, ind (C v) * G.util v i * G.chanceProb v * moment G μ (h v) := by
  rw [← sum_moment]
  apply Finset.sum_congr rfl;intro σ _
  apply Finset.sum_congr rfl;intro v hv
  have hh := he σ v hv
  by_cases ha : A σ v <;> by_cases hb : B σ v <;> by_cases hc : C v <;>
    by_cases hd : G.ProfConsH σ (h v) <;> simp_all [ind] <;> ring

private theorem thr_match {μ : G.Prof → ℝ} {p : G.HTuple → ℝ} (ω : Fin G.n → ℚ) (lam : ℚ)
    (hm : ∀ v ∈ G.leaves, p (G.histTuple v) = moment G μ (G.histTuple v)) :
    G.SysThreshold ω lam p ↔ (lam : ℝ) ≤ G.expObj μ ω := by
  rw [threshold_moment];unfold SysThreshold
  exact iff_of_eq (congrArg _ (Finset.sum_congr rfl (fun v hv => by rw [hm v hv])))

private theorem agent_tuple (σ : G.Prof) (v : V) (i : Fin G.n) (I : Fin (G.numInfo i))
    (a : Fin (G.numAct i I.val)) :
    G.ProfConsH σ (G.devAFCE v i I.val a.val) ↔ G.ProfConsH σ (G.devAFCCE v i I.val) ∧ σ i I = a := by
  classical
  have mid : G.stratAct (σ i) I.val = some a.val ↔ σ i I = a := by simp [stratAct,I.isLt,Fin.ext_iff]
  have cons (s t : List (ℕ × ℕ)) : G.StratCons (σ i) (s ++ [(I.val,a.val)] ++ t) ↔
      G.StratCons (σ i) (s ++ t) ∧ σ i I = a := by
    unfold StratCons; simp only [List.mem_append,List.mem_singleton,or_imp,forall_and]
    grind
  constructor
  · intro h
    have hi := h i
    simp only [devAFCE,Function.update_self] at hi
    obtain ⟨hh,ha⟩ := cons _ _ |>.mp hi
    refine ⟨?_,ha⟩; intro j
    by_cases hji : j = i
    · subst j;simpa [devAFCCE] using hh
    · simpa [devAFCCE,devAFCE,Function.update_of_ne hji] using h j
  · rintro ⟨h,ha⟩ j
    by_cases hji : j = i
    · subst j;simp only [devAFCE,Function.update_self];apply (cons _ _).mpr
      exact ⟨by simpa [devAFCCE] using h i,ha⟩
    · simpa [devAFCCE,devAFCE,Function.update_of_ne hji] using h j

private noncomputable def earnA (p : G.HTuple → ℝ) (i : Fin G.n) (I a : ℕ) : ℝ :=
  ∑ v ∈ G.leaves, G.util v i * G.chanceProb v * p (G.histTuple v) * ind ((I,a) ∈ G.hist i v)

private noncomputable def devA (p : G.HTuple → ℝ) (i : Fin G.n) (I a b : ℕ) : ℝ :=
  ∑ v ∈ G.leaves, ind (G.infoHist i I ++ [(I,b)] <+: G.hist i v) * G.util v i * G.chanceProb v * p (G.devAFCE v i I a)

private theorem aggregate3 (μ : G.Prof → ℝ) (i : Fin G.n) (A B D : G.Prof → V → Prop)
    (C : V → Prop) (h : V → G.HTuple)
    (he : ∀ σ v, v ∈ G.leaves → ((A σ v ∧ B σ v) ∧ D σ v ↔ C v ∧ G.ProfConsH σ (h v))) :
    (∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (A σ v) * ind (B σ v) * ind (D σ v)) =
     ∑ v ∈ G.leaves, ind (C v) * G.util v i * G.chanceProb v * moment G μ (h v) := by
  rw [← aggregate G μ i _ _ _ _ he]
  apply Finset.sum_congr rfl;intro σ _
  apply Finset.sum_congr rfl;intro v _
  by_cases ha : A σ v <;> by_cases hb : B σ v <;> simp [ind,ha,hb]

private theorem agent_good (hg : G.WellFormed) (hp : G.PerfectRecall) (μ : G.Prof → ℝ)
    (p : G.HTuple → ℝ) (hm : ∀ h ∈ G.relAFCE, p h = moment G μ h) (i : Fin G.n)
    (I : Fin (G.numInfo i)) (a b : Fin (G.numAct i I.val)) :
    ((∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
      ind (G.ProfCons (G.deviate σ i (Function.update (σ i) I b)) v) * ind (σ i I = a) * ind (G.BelowInfo i I.val v))
        = devA G p i I.val a.val b.val) ∧
    ((∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (G.ProfCons σ v) *
      ind (σ i I = a) * ind (G.BelowInfo i I.val v)) = earnA G p i I.val a.val) := by
  classical
  constructor
  · have split (σ : G.Prof) (v : V) (hv : v ∈ G.leaves) :
        ((G.ProfCons (G.deviate σ i (Function.update (σ i) I b)) v ∧ σ i I = a) ∧ G.BelowInfo i I.val v) ↔
        (G.infoHist i I.val ++ [(I.val,b.val)] <+: G.hist i v) ∧ G.ProfConsH σ (G.devAFCE v i I.val a.val) := by
      rw [agent_tuple]
      have := af_split G hg hp σ i I b v (Finset.mem_filter.mp hv).2
      tauto
    rw [aggregate3 G μ i _ _ _ _ _ split]
    unfold devA
    apply Finset.sum_congr rfl;intro v hv
    by_cases he : G.infoHist i I.val ++ [(I.val,b.val)] <+: G.hist i v
    · have hb := (below_iff G hg i I.val v (Finset.mem_filter.mp hv).2).mpr ⟨_,member_of_pre he⟩
      apply congrArg
      symm;apply hm;apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr;refine ⟨i,Finset.mem_univ _,?_⟩
      apply Finset.mem_biUnion.mpr;refine ⟨I,Finset.mem_univ _,?_⟩
      apply Finset.mem_biUnion.mpr;refine ⟨a,Finset.mem_univ _,?_⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv,hb⟩)
    · simp [ind,he]
  · have honest (σ : G.Prof) (v : V) (hv : v ∈ G.leaves) :
        ((G.ProfCons σ v ∧ σ i I = a) ∧ G.BelowInfo i I.val v) ↔
        ((I.val,a.val) ∈ G.hist i v) ∧ G.ProfConsH σ (G.histTuple v) := by
      rw [below_iff G hg i I.val v (Finset.mem_filter.mp hv).2]
      constructor
      · rintro ⟨⟨hc,ha⟩,z,hz⟩
        have he := hc i (I.val,z) hz
        simp [stratAct,I.isLt,ha] at he
        exact ⟨he ▸ hz,hc⟩
      · rintro ⟨hv,hc⟩
        have he := hc i (I.val,a.val) hv
        exact ⟨⟨hc,Fin.ext (by simpa [stratAct,I.isLt] using he)⟩,_,hv⟩
    rw [aggregate3 G μ i _ _ _ _ _ honest]
    unfold earnA
    apply Finset.sum_congr rfl;intro v hv
    rw [hm _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))]
    ring

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∃ μ : G.Prof → ℝ, G.IsPlan μ ∧ G.IsAFCE μ ∧ (lam : ℝ) ≤ G.expObj μ ω) ↔
      ∃ S : Finset G.Prof, S.card ≤ G.relAFCE.card + 1 ∧ G.SysAFCE ω lam S := by
  classical
  constructor
  · rintro ⟨μ,hμ,eq,thr⟩
    obtain ⟨S,hS,x,hc⟩ := small_sys G hG hPR μ hμ G.relAFCE
    refine ⟨S,hS,x,moment G μ,earnA G _,devA G _,hc,fun _ _ _ => rfl,fun _ _ _ _ => rfl,?_,?_⟩
    · intro i I a b
      obtain ⟨hd,he⟩ := agent_good G hG hPR μ _ (fun _ _ => rfl) i I a b
      rw [← hd,← he];exact eq i I a b
    · exact (thr_match G ω lam (fun _ _ => rfl)).mpr thr
  · rintro ⟨S,_,x,p,e,d,hc,he,hd,hle,ht⟩
    obtain ⟨μ,hμ,hm⟩ := plan_of_sys G hc
    refine ⟨μ,hμ,?_,(thr_match G ω lam (fun v hv => hm _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))).mp ht⟩
    intro i I a b
    obtain ⟨h1,h2⟩ := agent_good G hG hPR μ p hm i I a b
    rw [h1,h2];unfold devA earnA;rw [← hd i I a b,← he i I a];exact hle i I a b
