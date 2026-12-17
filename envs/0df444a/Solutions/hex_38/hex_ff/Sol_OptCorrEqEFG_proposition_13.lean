-- Prove2me | solution 1 for OptCorrEqEFG.proposition_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:22:37.51068+00:00
-- url     : https://prove2.me/submissions/928f8586-9957-4eb5-a615-321ec77d535a

import Theorems.hex_cb.hex_a6.Thm_OptCorrEqEFG_proposition_1
import Theorems.hex_d2.hex_1a.Thm_OptCorrEqEFG_lemma_8
import Theorems.hex_cd.hex_27.Thm_OptCorrEqEFG_proposition_12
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

private theorem prior_rank (r : V → ℕ)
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

private theorem from_rec (hg : G.WellFormed) (τ : G.BProf) {w u : V} {l}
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

private noncomputable def shift (τ σ : G.BProf) (z : V) : ℝ :=
  match G.inEdge z with
  | none => 0
  | some (v,l) => G.reach σ v * (G.edgeWeight σ (v,l) - G.edgeWeight τ (v,l))

private theorem difference (hg : G.WellFormed) (τ σ : G.BProf) (w : V) :
    G.reach σ w - G.reach τ w = ∑ z, shift G τ σ z * G.reachFrom τ z w := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  induction w using (measure r).wf.induction with
  | h w ih =>
    cases he : G.inEdge w with
    | none =>
      simp only [reach,root_path G he,List.map_nil,List.prod_nil,sub_self]
      symm
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z = w
      · subst z; simp [shift,he]
      · simp [reachFrom,Reaches,root_path G he,hz]
    | some pl =>
      obtain ⟨v,l⟩ := pl
      have hz (z) : G.reachFrom τ z w =
          G.reachFrom τ z v * G.edgeWeight τ (v,l) + if z = w then 1 else 0 := by
        split_ifs with h
        · subst z
          have hn : ¬ G.Reaches w v := by
            have hlt := hr _ _ _ he
            rintro (e|⟨b,hb⟩)
            · rw [e] at hlt; exact hlt.false
            · exact (prior_rank G r hr _ _ _ hb).asymm hlt
          simp [reachFrom,Reaches,hn] at * <;> aesop
        · simpa using from_rec G hg τ he z h
      simp_rw [hz,mul_add,← mul_assoc]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← ih v (hr _ _ _ he)]
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
        shift,he,reach,path_succ G hg he,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
      ring

private theorem reach_nn (hg : G.WellFormed) (τ : G.BProf) (hτ : G.IsBehavioral τ) (w : V) :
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

private theorem weight_info (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf)
    (hτ : G.IsBehavioral τ) (i) (α : G.BStrat i) (hα : G.IsBStrat α)
    (I : ℕ) (v : V) (hv : G.InInfo i I v) :
    G.reach (G.bdeviate τ i α) v =
      G.reachInfo (G.bdeviate τ i α) i I * G.infoDist τ i I v := by
  classical
  have hb : G.IsBehavioral (G.bdeviate τ i α) := by
    intro j; by_cases h : j = i
    · subst j; simpa [bdeviate] using hα
    · simpa [bdeviate,h] using hτ j
  unfold infoDist
  split
  next h =>
    obtain ⟨hs,hr⟩ := Classical.choose_spec h
    have he := proposition_12 G hg hp τ i (fun j _ => hτ j) I α _ hα hs v hv
    simp only [ind,if_pos hv,one_mul]
    field_simp [hr.ne']
    linarith
  next h =>
    have hn : ¬ 0 < G.reachInfo (G.bdeviate τ i α) i I := fun hh => h ⟨α,hα,hh⟩
    have le := Finset.single_le_sum (f := G.reach (G.bdeviate τ i α))
      (fun w _ => reach_nn G hg _ hb w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
    simp only [mul_zero]
    exact le_antisymm (le.trans (le_of_not_gt hn)) (reach_nn G hg _ hb v)

private noncomputable def afterAct (K : V → ℝ) (v : V) (a : ℕ) :=
  match G.actChild v a with
  | some z => K z
  | none => 0

private theorem weighted_shift (hg : G.WellFormed) (τ : G.BProf) (i) (α : G.BStrat i)
    (K : V → ℝ) :
    ∑ z, shift G τ (G.bdeviate τ i α) z * K z =
      ∑ I : Fin (G.numInfo i), ∑ a : Fin (G.numAct i I.val),
        ∑ v ∈ Finset.univ.filter (G.InInfo i I.val),
          G.reach (G.bdeviate τ i α) v * (α I a - τ i I a) * afterAct G K v a.val := by
  classical
  let D (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) (v z : V) :=
    if G.inEdge z = some (v,Sum.inr a.val) then
      G.reach (G.bdeviate τ i α) v * (α I a - τ i I a) * K z else 0
  have splitChild (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) (v : V)
      (hv : G.InInfo i I.val v) :
      G.reach (G.bdeviate τ i α) v * (α I a - τ i I a) * afterAct G K v a.val = ∑ z, D I a v z := by
    obtain ⟨z,hz,hu⟩ := (hg.player_node v i I.val hv).2.2.2 a.val a.isLt
    rw [Finset.sum_eq_single z]
    · have h : ∃ y, G.inEdge y = some (v,Sum.inr a.val) := ⟨z,hz⟩
      simp [D,hz,afterAct,actChild,h,hu _ (Classical.choose_spec h)]
    · intro b _ hb
      have hn : G.inEdge b ≠ some (v,Sum.inr a.val) := fun e => hb (hu b e)
      simp [D,hn]
    · simp
  have point (z : V) : shift G τ (G.bdeviate τ i α) z * K z =
      ∑ I : Fin (G.numInfo i), ∑ a : Fin (G.numAct i I.val),
        ∑ v ∈ Finset.univ.filter (G.InInfo i I.val), D I a v z := by
    cases he : G.inEdge z with
    | none => simp [shift,D,he]
    | some pl =>
      obtain ⟨v,l⟩ := pl
      cases l with
      | inl q =>
        cases hk : G.kind v <;> simp [shift,D,he,edgeWeight,hk]
      | inr b =>
        have one (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) :
            ∑ u ∈ Finset.univ.filter (G.InInfo i I.val), D I a u z =
              if G.InInfo i I.val v ∧ b = a.val then
                G.reach (G.bdeviate τ i α) v * (α I a - τ i I a) * K z else 0 := by
          by_cases hv : G.InInfo i I.val v
          · rw [Finset.sum_eq_single v]
            · simp [D,he,hv]
            · intro u _ hu; simp [D,he,Ne.symm hu]
            · simp [hv]
          · rw [Finset.sum_eq_zero]
            · simp [hv]
            · intro u hu
              have hn : v ≠ u := fun e => hv (e ▸ (Finset.mem_filter.mp hu).2)
              simp [D,he,hn]
        simp_rw [one]
        cases hk : G.kind v with
        | leaf _ => simp [shift,he,edgeWeight,hk,InInfo]
        | chance => simp [shift,he,edgeWeight,hk,InInfo]
        | player j J =>
          by_cases hj : j = i
          · subst j
            obtain ⟨hJ,_,lab,_⟩ := hg.player_node v i J hk
            obtain ⟨b',hl,hb⟩ := lab z _ he
            cases hl
            let I : Fin (G.numInfo i) := ⟨J,hJ⟩
            let a : Fin (G.numAct i I.val) := ⟨b,hb⟩
            rw [Finset.sum_eq_single I,Finset.sum_eq_single a]
            · simp [shift,he,edgeWeight,hk,bval,bdeviate,hJ,hb,I,a,InInfo]
            · intro c _ hc
              have hn : b ≠ c.val := fun e => hc (Fin.ext e.symm)
              simp [hn]
            · simp
            · intro J' _ hn
              have hn' : J ≠ J'.val := fun e => hn (Fin.ext e.symm)
              simp [InInfo,hk,hn']
            · simp
          · simp [shift,he,edgeWeight,hk,bval,bdeviate,hj,InInfo]
  calc
    _ = ∑ z, ∑ I : Fin (G.numInfo i), ∑ a : Fin (G.numAct i I.val),
          ∑ v ∈ Finset.univ.filter (G.InInfo i I.val), D I a v z := Finset.sum_congr rfl (fun z _ => point z)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro I _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v hv
      exact (splitChild I a v (Finset.mem_filter.mp hv).2).symm

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hg : G.WellFormed)
    (hp : G.PerfectRecall) (τ : G.BProf) (hτ : G.IsBehavioral τ) (hfix : G.fMap τ = τ) :
    G.IsNash τ := by
  classical
  intro i α hα
  let σ := G.bdeviate τ i α
  have hb : G.IsBehavioral σ := by
    intro j; by_cases h : j = i
    · subst j; simpa [σ,bdeviate] using hα
    · simpa [σ,bdeviate,h] using hτ j
  have dif (w : V) : G.reach σ w - G.reach τ w =
      ∑ I : Fin (G.numInfo i), ∑ a : Fin (G.numAct i I.val),
        (G.reachInfo σ i I.val * (α I a - τ i I a)) *
        ∑ v ∈ Finset.univ.filter (G.InInfo i I.val),
          G.infoDist τ i I.val v * afterAct G (fun z => G.reachFrom τ z w) v a.val := by
    rw [difference G hg,weighted_shift G hg τ i α]
    apply Finset.sum_congr rfl; intro I _
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v hv
    change G.reach (G.bdeviate τ i α) v * _ * _ = _
    rw [weight_info G hg hp τ hτ i α hα I.val v (Finset.mem_filter.mp hv).2]
    dsimp only [σ]; ring
  have localI (I : Fin (G.numInfo i)) :
      ∑ a, (α I a - τ i I a) * G.expFromAct τ i I.val a.val ≤ 0 := by
    have hd (a) : G.delta τ i I a = G.expFromAct τ i I.val a.val - G.expFromInfo τ i I.val := by
      by_cases hr : G.ReachableUnder τ i I.val
      · simp [delta,hr]
      · simp [delta,hr,expFromAct,expFromInfo,infoDist]
    have hz := proposition_1 G hg hp τ hτ i I
    have hn : ∑ a, α I a * G.delta τ i I a ≤ 0 := Finset.sum_nonpos fun a _ =>
      mul_nonpos_of_nonneg_of_nonpos ((hα I).1 a) (lemma_8 G hg hp τ hτ hfix i I a)
    simp_rw [hd,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,(hα I).2,one_mul] at hn
    simp_rw [hd,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,(hτ i I).2,one_mul] at hz
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    linarith
  apply sub_nonpos.mp
  change G.bexpPay σ i - G.bexpPay τ i ≤ 0
  unfold bexpPay
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul,dif,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos; intro I _
  rw [Finset.sum_comm]
  have eqn (a : Fin (G.numAct i I.val)) :
      ∑ w ∈ G.leaves, G.reachInfo σ i I.val * (α I a - τ i I a) *
        (∑ v ∈ Finset.univ.filter (G.InInfo i I.val),
          G.infoDist τ i I.val v * afterAct G (fun z => G.reachFrom τ z w) v a.val) * G.util w i =
        G.reachInfo σ i I.val * ((α I a - τ i I a) * G.expFromAct τ i I.val a.val) := by
    rw [← mul_assoc]
    unfold expFromAct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [mul_assoc]
    rfl
  rw [Finset.sum_congr rfl (fun a _ => eqn a),← Finset.mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos
    (Finset.sum_nonneg fun w _ => reach_nn G hg σ hb w) (localI I)
