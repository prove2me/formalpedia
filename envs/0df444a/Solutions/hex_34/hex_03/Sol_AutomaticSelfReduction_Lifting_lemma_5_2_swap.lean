-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.lemma_5_2_swap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:21:37.223477+00:00
-- url     : https://prove2.me/submissions/b9e99df3-87bd-4b92-80e5-f92ab94804c4

import Theorems.hex_35.hex_64.Thm_AutomaticSelfReduction_Lifting_local_kernel
import Theorems.hex_b2.hex_bf.Thm_AutomaticSelfReduction_Lifting_expError_swap
import Theorems.hex_06.hex_d3.Thm_AutomaticSelfReduction_Lifting_execution_measurable
import Theorems.hex_8d.hex_57.Thm_AutomaticSelfReduction_Lifting_lemma_5_4
open MeasureTheory AutomaticSelfReduction.Lifting
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace K2L52
section Ms
variable {L : Type} [DecidableEq L]
theorem sum_count_sub (M N : Multiset L) :
    ∑ ℓ ∈ (M + N).toFinset, (M.count ℓ - N.count ℓ) = Multiset.card (M - N) := by
  have : ∀ ℓ ∈ (M + N).toFinset, M.count ℓ - N.count ℓ = (M - N).count ℓ := by
    intro ℓ _; rw [Multiset.count_sub]
  rw [Finset.sum_congr rfl this, Multiset.sum_count_eq_card]
  intro a ha
  rw [Multiset.mem_toFinset]
  exact Multiset.mem_add.2 (Or.inl (Multiset.mem_of_le (Multiset.sub_le_self M N) ha))
theorem card_sub_symm (M N : Multiset L) (h : Multiset.card M = Multiset.card N) :
    Multiset.card (M - N) = Multiset.card (N - M) := by
  have h1 := congrArg Multiset.card (Multiset.sub_add_inter M N)
  have h2 := congrArg Multiset.card (Multiset.sub_add_inter N M)
  rw [Multiset.card_add] at h1 h2
  rw [Multiset.inter_comm] at h2
  omega
theorem multisetDist_eq (M N : Multiset L) (h : Multiset.card M = Multiset.card N) :
    multisetDist M N = Multiset.card (M - N) := by
  unfold multisetDist
  have e : ∀ ℓ ∈ (M + N).toFinset, Int.natAbs ((M.count ℓ : ℤ) - (N.count ℓ : ℤ)) =
      (M.count ℓ - N.count ℓ) + (N.count ℓ - M.count ℓ) := by
    intro ℓ _; omega
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_count_sub, add_comm M N, sum_count_sub,
    ← card_sub_symm M N h]
  omega
theorem card_sub_triangle (A B C : Multiset L) :
    Multiset.card (A - C) ≤ Multiset.card (A - B) + Multiset.card (B - C) := by
  rw [← Multiset.card_add]
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_add, Multiset.count_sub, Multiset.count_sub, Multiset.count_sub]
  omega
theorem card_sub_map_le {d : ℕ} (g h : Fin d → L) :
    Multiset.card (Finset.univ.val.map g - Finset.univ.val.map h) ≤
      (Finset.univ.filter fun k => g k ≠ h k).card := by
  classical
  have key : Finset.univ.val.map g ≤
      (Finset.univ.filter fun k => g k ≠ h k).val.map g + Finset.univ.val.map h := by
    have e1 : Finset.univ.val.map g =
        (Finset.univ.val.filter fun k => g k = h k).map g +
          (Finset.univ.val.filter fun k => ¬ g k = h k).map g := by
      rw [← Multiset.map_add, Multiset.filter_add_not]
    have e2 : (Finset.univ.val.filter fun k => g k = h k).map g =
        (Finset.univ.val.filter fun k => g k = h k).map h := by
      apply Multiset.map_congr rfl
      intro k hk; exact (Multiset.of_mem_filter hk :)
    rw [e1, e2, add_comm]
    apply add_le_add
    · exact le_of_eq rfl
    · exact Multiset.map_le_map (Multiset.filter_le _ _)
  have := Multiset.card_le_card ((Multiset.sub_le_iff_le_add).2 key)
  rw [Multiset.card_map] at this
  exact this
theorem map_perm {d : ℕ} {β : Type} (g : Fin d → β) (σ : Equiv.Perm (Fin d)) :
    Finset.univ.val.map (fun k => g (σ k)) = Finset.univ.val.map g := by
  have h1 : Finset.univ.val.map (fun k => g (σ k)) = (Finset.univ.val.map σ).map g := by
    rw [Multiset.map_map]; rfl
  have h2 : Finset.univ.val.map σ = (Finset.univ : Finset (Fin d)).val := by
    have := congrArg Finset.val (Finset.map_univ_equiv σ)
    rw [Finset.map_val] at this
    exact this
  rw [h1, h2]
theorem distToSet_self (C : Multiset L) (𝒞 : Set (Multiset L)) (h : C ∈ 𝒞) :
    distToSet C 𝒞 = 0 := by
  unfold distToSet
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨C, h, ?_⟩
  simp [multisetDist]
theorem distToSet_triangle (M M' : Multiset L) (𝒞 : Set (Multiset L)) (k : ℕ)
    (hne : 𝒞.Nonempty) (hc : ∀ C ∈ 𝒞, Multiset.card C = k)
    (hM : Multiset.card M = k) (hM' : Multiset.card M' = k) :
    distToSet M' 𝒞 ≤ distToSet M 𝒞 + Multiset.card (M' - M) := by
  unfold distToSet
  have hne' : ((fun C₂ => multisetDist M C₂) '' 𝒞).Nonempty := hne.image _
  obtain ⟨C, hC, hCe⟩ := Nat.sInf_mem hne'
  rw [← hCe]
  calc sInf ((fun C₂ => multisetDist M' C₂) '' 𝒞) ≤ multisetDist M' C :=
        Nat.sInf_le ⟨C, hC, rfl⟩
    _ = Multiset.card (M' - C) := multisetDist_eq _ _ (by rw [hM', hc C hC])
    _ ≤ Multiset.card (M' - M) + Multiset.card (M - C) := card_sub_triangle _ _ _
    _ = multisetDist M C + Multiset.card (M' - M) := by
        rw [multisetDist_eq _ _ (by rw [hM, hc C hC])]; ring
end Ms
section Sel
variable {Ω : Type} [MeasurableSpace Ω] {L : Type} [Fintype L] [DecidableEq L] {δ : ℕ}
def good (V : Finset (Fin δ → L)) (d : Ω → (Fin δ → L) → ℝ) (z : Ω) (C : Fin δ → L) : Prop :=
  C ∈ V ∧ ∀ C' ∈ V, d z C < d z C' ∨
    (d z C = d z C' ∧ Fintype.equivFin (Fin δ → L) C ≤ Fintype.equivFin (Fin δ → L) C')
theorem good_exists (V : Finset (Fin δ → L)) (hV : V.Nonempty) (d : Ω → (Fin δ → L) → ℝ) (z : Ω) :
    ∃ C, good V d z C := by
  obtain ⟨C, hC, hmin⟩ := V.exists_min_image
    (fun C => toLex (d z C, Fintype.equivFin (Fin δ → L) C)) hV
  refine ⟨C, hC, fun C' hC' => ?_⟩
  have := hmin C' hC'
  rw [Prod.Lex.le_iff] at this
  simpa using this
theorem good_unique (V : Finset (Fin δ → L)) (d : Ω → (Fin δ → L) → ℝ) (z : Ω)
    {C C' : Fin δ → L} (h : good V d z C) (h' : good V d z C') : C = C' := by
  rcases h.2 C' h'.1 with h1 | ⟨h1, h2⟩ <;> rcases h'.2 C h.1 with h3 | ⟨h3, h4⟩
  · linarith
  · linarith
  · linarith
  · exact (Fintype.equivFin (Fin δ → L)).injective (le_antisymm h2 h4)
noncomputable def sel (V : Finset (Fin δ → L)) (hV : V.Nonempty) (d : Ω → (Fin δ → L) → ℝ)
    (z : Ω) : Fin δ → L :=
  Classical.choose (good_exists V hV d z)
theorem sel_good (V : Finset (Fin δ → L)) (hV : V.Nonempty) (d : Ω → (Fin δ → L) → ℝ) (z : Ω) :
    good V d z (sel V hV d z) :=
  Classical.choose_spec (good_exists V hV d z)
theorem sel_eq_iff (V : Finset (Fin δ → L)) (hV : V.Nonempty) (d : Ω → (Fin δ → L) → ℝ) (z : Ω)
    (C : Fin δ → L) : sel V hV d z = C ↔ good V d z C :=
  ⟨fun h => h ▸ sel_good V hV d z, fun h => good_unique V d z (sel_good V hV d z) h⟩
theorem sel_le (V : Finset (Fin δ → L)) (hV : V.Nonempty) (d : Ω → (Fin δ → L) → ℝ) (z : Ω)
    (C' : Fin δ → L) (hC' : C' ∈ V) : d z (sel V hV d z) ≤ d z C' := by
  rcases (sel_good V hV d z).2 C' hC' with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem measurableSet_good (V : Finset (Fin δ → L)) (d : Ω → (Fin δ → L) → ℝ)
    (hd : ∀ C, Measurable fun z => d z C) (C : Fin δ → L) :
    MeasurableSet {z | good V d z C} := by
  classical
  have : {z | good V d z C} = {_z | C ∈ V} ∩ ⋂ C' ∈ V, ({z | d z C < d z C'} ∪
      ({z | d z C = d z C'} ∩ {_z | Fintype.equivFin (Fin δ → L) C ≤ Fintype.equivFin (Fin δ → L) C'})) := by
    ext z; simp [good]
  rw [this]
  refine (MeasurableSet.const _).inter ?_
  refine MeasurableSet.biInter (Set.to_countable _) fun C' _ => ?_
  exact (measurableSet_lt (hd C) (hd C')).union
    ((measurableSet_eq_fun (hd C) (hd C')).inter (MeasurableSet.const _))
theorem measurableSet_sel (V : Finset (Fin δ → L)) (hV : V.Nonempty) (d : Ω → (Fin δ → L) → ℝ)
    (hd : ∀ C, Measurable fun z => d z C) (C : Fin δ → L) :
    MeasurableSet {z | sel V hV d z = C} := by
  have : {z | sel V hV d z = C} = {z | good V d z C} := by
    ext z; exact sel_eq_iff V hV d z C
  rw [this]; exact measurableSet_good V d hd C
theorem measurableSet_sel_apply (V : Finset (Fin δ → L)) (hV : V.Nonempty) (d : Ω → (Fin δ → L) → ℝ)
    (hd : ∀ C, Measurable fun z => d z C) (j : Fin δ) (ℓ : L) :
    MeasurableSet {z | sel V hV d z j = ℓ} := by
  have : {z | sel V hV d z j = ℓ} = ⋃ C : {C : Fin δ → L // C j = ℓ}, {z | sel V hV d z = C.1} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨C, hC⟩ => hC ▸ C.2⟩
  rw [this]; exact MeasurableSet.iUnion fun C => measurableSet_sel V hV d hd C.1
theorem measurable_of_sel (V : Finset (Fin δ → L)) (hV : V.Nonempty)
    (d : Ω → (Fin δ → L) → ℝ) (hd : ∀ C, Measurable fun z => d z C) (φ : (Fin δ → L) → ENNReal) :
    Measurable fun z => φ (sel V hV d z) := by
  have : (fun z => φ (sel V hV d z)) = fun z => ∑ C : Fin δ → L,
      if sel V hV d z = C then φ C else 0 := by
    funext z; rw [Finset.sum_ite_eq]; simp
  rw [this]
  exact Finset.measurable_sum _ fun C _ =>
    Measurable.ite (measurableSet_sel V hV d hd C) measurable_const measurable_const
end Sel
section Fin
variable {L : Type} [Fintype L] [DecidableEq L] {δ : ℕ}
theorem tupleProb_nonneg (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (Z : Fin δ → L) :
    0 ≤ tupleProb p Z :=
  Finset.prod_nonneg fun i _ => hp.1 i (Z i)
theorem marg (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (j : Fin δ) (g : L → ℝ) :
    ∑ Z : Fin δ → L, tupleProb p Z * g (Z j) = ∑ ℓ, p j ℓ * g ℓ := by
  have hq : ∀ Z : Fin δ → L, ∏ i, (p i (Z i) * if i = j then g (Z i) else 1) =
      tupleProb p Z * g (Z j) := by
    intro Z; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp [tupleProb]
  have hs : ∀ i, ∑ ℓ, (p i ℓ * if i = j then g ℓ else 1) =
      if i = j then ∑ ℓ, p j ℓ * g ℓ else 1 := by
    intro i; split_ifs with h
    · subst h; rfl
    · simp [hp.2 i]
  calc ∑ Z : Fin δ → L, tupleProb p Z * g (Z j)
      = ∑ Z : Fin δ → L, ∏ i, (p i (Z i) * if i = j then g (Z i) else 1) := by simp only [hq]
    _ = ∏ i, ∑ ℓ, (p i ℓ * if i = j then g ℓ else 1) := (Fintype.prod_sum (κ := fun _ => L) (fun i ℓ => p i ℓ * if i = j then g ℓ else 1)).symm
    _ = ∑ ℓ, p j ℓ * g ℓ := by simp only [hs]; rw [Finset.prod_ite_eq']; simp
theorem disc_eq (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (C : Fin δ → L) :
    ∑ Z : Fin δ → L, tupleProb p Z * ((Finset.univ.filter fun j => C j ≠ Z j).card : ℝ) =
      disc p C := by
  have h1 : ∀ Z : Fin δ → L, ((Finset.univ.filter fun j => C j ≠ Z j).card : ℝ) =
      ∑ j, if Z j ≠ C j then (1 : ℝ) else 0 := by
    intro Z; rw [Finset.card_filter]; push_cast; apply Finset.sum_congr rfl; intro j _
    by_cases h : C j = Z j <;> simp [h, eq_comm]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold disc
  apply Finset.sum_congr rfl; intro j _
  rw [marg p hp j (fun ℓ => if ℓ ≠ C j then (1 : ℝ) else 0)]
  have : ∀ ℓ, p j ℓ * (if ℓ ≠ C j then (1 : ℝ) else 0) = p j ℓ - if C j = ℓ then p j ℓ else 0 := by
    intro ℓ; by_cases h : ℓ = C j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, hp.2 j]
theorem ennreal_sum (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (n : (Fin δ → L) → ℕ) :
    ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb p Z) * (n Z : ENNReal) =
      ENNReal.ofReal (∑ Z : Fin δ → L, tupleProb p Z * (n Z : ℝ)) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun Z _ => mul_nonneg (tupleProb_nonneg p hp Z) (Nat.cast_nonneg _))]
  apply Finset.sum_congr rfl; intro Z _
  rw [ENNReal.ofReal_mul (tupleProb_nonneg p hp Z), ENNReal.ofReal_natCast]
end Fin
section Graph
variable {S : Type} [MeasurableSpace S] {L : Type} [Fintype L] [DecidableEq L] {n Δ δ t : ℕ}
theorem measurableSet_lab (A : Algorithm S L Δ δ (t + 1)) (G : Instance n Δ δ) (v : Fin G.nB)
    (j : Fin δ) (ℓ : L) :
    MeasurableSet {ω : Rand S G | output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j)) = ℓ} := by
  have e : {ω : Rand S G | output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j)) = ℓ} =
      ⋃ σ : PortOrder δ, ({ω : Rand S G | (ω.2.2 v).1 = σ} ∩
        {ω | output A G ω (G.edge.symm (v, σ.perm j)) = ℓ}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨σ, h1, h2⟩ => h1 ▸ h2⟩
  rw [e]
  refine MeasurableSet.iUnion fun σ => MeasurableSet.inter ?_
    ((execution_measurable (S := S) (L := L) (T := t + 1) G).2 A _ ℓ)
  have hm : Measurable fun ω : Rand S G => (ω.2.2 v).1 :=
    measurable_fst.comp ((measurable_pi_apply v).comp (measurable_snd.comp measurable_snd))
  exact hm (MeasurableSpace.measurableSet_top : MeasurableSet[⊤] ({σ} : Set (PortOrder δ)))
theorem measurable_node (A : Algorithm S L Δ δ (t + 1)) (G : Instance n Δ δ) (v : Fin G.nB)
    (F : S → State δ Δ t → (Fin δ → L) → ENNReal)
    (hF : ∀ Z, Measurable (fun z : S × State δ Δ t => F z.1 z.2 Z)) :
    Measurable (fun ω : Rand S G => F ω.1 ((states G ω t).2 v)
      (fun j => output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j)))) := by
  have hx : Measurable (fun ω : Rand S G => (ω.1, (states G ω t).2 v)) :=
    measurable_fst.prodMk ((measurable_pi_apply v).comp
      (measurable_snd.comp ((execution_measurable (S := S) (L := L) (T := t + 1) G).1 t)))
  have heq : (fun ω : Rand S G => F ω.1 ((states G ω t).2 v)
      (fun j => output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j)))) =
      fun ω => ∑ Z : Fin δ → L, if (fun j => output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j))) = Z
        then F ω.1 ((states G ω t).2 v) Z else 0 := by
    funext ω; rw [Finset.sum_ite_eq]; simp
  rw [heq]
  refine Finset.measurable_sum _ fun Z _ => Measurable.ite ?_ ((hF Z).comp hx) measurable_const
  have : {ω : Rand S G | (fun j => output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j))) = Z} =
      ⋂ j, {ω | output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j)) = Z j} := by
    ext ω; simp [funext_iff]
  rw [this]; exact MeasurableSet.iInter fun j => measurableSet_lab A G v j (Z j)
theorem white_zero (P : Problem L Δ δ) (A' : Algorithm S L δ Δ t) (hA' : A'.WhiteValid P.swap)
    (G : Instance n Δ δ) (ω : Rand S G) :
    whiteError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
      A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) = 0 := by
  unfold whiteError
  apply Finset.sum_eq_zero
  intro v _
  apply distToSet_self
  show Finset.univ.val.map (fun k => A'.rule ω.1 ((states G ω t).2 v) ((ω.2.2 v).1.perm.symm k)) ∈ P.CB
  rw [map_perm (fun k => A'.rule ω.1 ((states G ω t).2 v) k) (ω.2.2 v).1.perm.symm]
  exact hA' ω.1 _
theorem reindex (A : Algorithm S L Δ δ (t + 1)) (A' : Algorithm S L δ Δ t) (G : Instance n Δ δ)
    (ω : Rand S G) :
    ∑ w : Fin G.nW, (Finset.univ.filter fun k : Fin Δ =>
        A'.rule ω.1 ((states G ω t).2 (G.edge (w, k)).1) ((ω.2.2 (G.edge (w, k)).1).1.perm.symm (G.edge (w, k)).2)
          ≠ output A G ω (w, k)).card =
    ∑ v : Fin G.nB, (Finset.univ.filter fun j =>
        A'.rule ω.1 ((states G ω t).2 v) j ≠ output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j))).card := by
  classical
  simp only [Finset.card_filter]
  set φ : Fin G.nB × Fin δ → ℕ := fun y =>
    if A'.rule ω.1 ((states G ω t).2 y.1) ((ω.2.2 y.1).1.perm.symm y.2) ≠ output A G ω (G.edge.symm y)
    then 1 else 0 with hφ
  have h1 : ∑ w : Fin G.nW, ∑ k : Fin Δ, (if A'.rule ω.1 ((states G ω t).2 (G.edge (w, k)).1)
        ((ω.2.2 (G.edge (w, k)).1).1.perm.symm (G.edge (w, k)).2) ≠ output A G ω (w, k) then 1 else 0)
      = ∑ x : Fin G.nW × Fin Δ, φ (G.edge x) := by
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_congr rfl; intro x _
    simp only [hφ, Equiv.symm_apply_apply]
  rw [h1, Equiv.sum_comp G.edge φ, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro v _
  rw [← Equiv.sum_comp (ω.2.2 v).1.perm]
  apply Finset.sum_congr rfl; intro j _
  simp only [hφ, Equiv.symm_apply_apply]
theorem pointwise (P : Problem L Δ δ) (hW : P.CW.Nonempty) (A : Algorithm S L Δ δ (t + 1))
    (A' : Algorithm S L δ Δ t) (hA' : A'.WhiteValid P.swap) (G : Instance n Δ δ) (ω : Rand S G) :
    whiteError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
        A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) +
      blackError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
        A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) ≤
    whiteError P G (output A G ω) + ∑ v : Fin G.nB, (Finset.univ.filter fun j =>
        A'.rule ω.1 ((states G ω t).2 v) j ≠ output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j))).card := by
  rw [white_zero P A' hA' G ω, zero_add, ← reindex A A' G ω]
  unfold blackError whiteError
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  show distToSet (Finset.univ.val.map fun k : Fin Δ =>
      A'.rule ω.1 ((states G ω t).2 (G.edge (w, k)).1) ((ω.2.2 (G.edge (w, k)).1).1.perm.symm (G.edge (w, k)).2)) P.CW ≤ _
  refine le_trans (distToSet_triangle (L := L) (whiteConf G (output A G ω) w) _ P.CW Δ hW P.CW_card
    (by simp [whiteConf]) (by simp)) ?_
  exact add_le_add le_rfl (card_sub_map_le (L := L) (fun k : Fin Δ =>
      A'.rule ω.1 ((states G ω t).2 (G.edge (w, k)).1) ((ω.2.2 (G.edge (w, k)).1).1.perm.symm (G.edge (w, k)).2))
      (fun k => output A G ω (w, k)))
end Graph
end K2L52
open K2L52 in
theorem solution {L : Type} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ)
    (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ) (hb : P.Dominant b)
    {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (n t : ℕ) (𝒢 : Set (Instance n Δ δ))
    (hgirth : ∀ G ∈ 𝒢, G.GirthAtLeast (2 * t + 5))
    (A : Algorithm S L Δ δ (t + 1)) (hA : ∀ G ∈ 𝒢, expWhiteError P μ A G = 0) :
    ∃ A' : Algorithm S L δ Δ t, A'.WhiteValid P.swap ∧
      ∀ G ∈ 𝒢, expError P.swap μ A' G.swap ≤ 16 * (1 + (b : ENNReal)) * expError P μ A G := by
  classical
  obtain ⟨C₀, hC₀⟩ := hN.2.1
  have hW : P.CW.Nonempty := hN.1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin δ → L, tupleMs c₀ ∈ P.CB := by
    have hcard := P.CB_card C₀ hC₀
    obtain ⟨c, hc⟩ : ∃ c : Fin δ → L, Finset.univ.val.map c = C₀ := by
      subst hcard
      refine ⟨fun i => C₀.toList.get (Fin.cast (by simp) i), ?_⟩
      rw [Fin.univ_val_map]
      conv_rhs => rw [← Multiset.coe_toList C₀]
      congr 1
      apply List.ext_get <;> simp
    exact ⟨c, by unfold tupleMs; rw [hc]; exact hC₀⟩
  by_cases hdeg : 0 < δ ∧ 0 < Δ
  · haveI : Nonempty L := ⟨c₀ ⟨0, hdeg.1⟩⟩
    obtain ⟨p, hp1, hp2, hK⟩ := local_kernel μ (Or.inr hdeg.2) A
    set V : Finset (Fin δ → L) := Finset.univ.filter (fun C => tupleMs C ∈ P.CB) with hVdef
    have hV : V.Nonempty := ⟨c₀, by simp [hVdef, hc₀]⟩
    set d : S × State δ Δ t → (Fin δ → L) → ℝ := fun z C => disc (p z.1 z.2) C with hddef
    have hd : ∀ C, Measurable fun z => d z C := by
      intro C
      simp only [hddef, disc]
      exact Finset.measurable_sum _ fun i _ => measurable_const.sub (hp2 i (C i))
    let A' : Algorithm S L δ Δ t :=
      ⟨fun s x => sel V hV d (s, x), fun i ℓ => measurableSet_sel_apply V hV d hd i ℓ⟩
    have hA'v : A'.WhiteValid P.swap := by
      intro s x
      exact (Finset.mem_filter.1 (sel_good V hV d (s, x)).1).2
    refine ⟨A', hA'v, ?_⟩
    intro G hG
    rw [expError_swap]
    set F₁ : S → State δ Δ t → (Fin δ → L) → ENNReal := fun s x Z =>
      ((Finset.univ.filter fun j => sel V hV d (s, x) j ≠ Z j).card : ENNReal) with hF₁def
    set F₂ : S → State δ Δ t → (Fin δ → L) → ENNReal := fun _ _ Z =>
      (distToSet (tupleMs Z) P.CB : ENNReal) with hF₂def
    have hF₁ : ∀ Z, Measurable (fun z : S × State δ Δ t => F₁ z.1 z.2 Z) := fun Z =>
      measurable_of_sel V hV d hd (fun C => ((Finset.univ.filter fun j => C j ≠ Z j).card : ENNReal))
    have hF₂ : ∀ Z, Measurable (fun z : S × State δ Δ t => F₂ z.1 z.2 Z) := fun Z => measurable_const
    set lab : (v : Fin G.nB) → Rand S G → Fin δ → L := fun v ω j =>
      output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j)) with hlab
    have hK₁ := fun v => hK G (hgirth G hG) v F₁ hF₁
    have hK₂ := fun v => hK G (hgirth G hG) v F₂ hF₂
    have hpt : ∀ (s : S) (x : State δ Δ t),
        ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (p s x) Z) * F₁ s x Z ≤
          16 * (1 + (b : ENNReal)) *
            ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (p s x) Z) * F₂ s x Z := by
      intro s x
      simp only [hF₁def, hF₂def]
      rw [ennreal_sum (p s x) (hp1 s x), ennreal_sum (p s x) (hp1 s x), disc_eq (p s x) (hp1 s x)]
      have h1 : disc (p s x) (sel V hV d (s, x)) ≤ minDisc (p s x) P.CB := by
        unfold minDisc
        haveI : Nonempty {Z : Fin δ → L // tupleMs Z ∈ P.CB} := ⟨⟨c₀, hc₀⟩⟩
        apply le_ciInf
        intro C
        exact sel_le V hV d (s, x) C.1 (by simp [hVdef, C.2])
      have h2' := lemma_5_4 P hN h2 b hb (p s x) (hp1 s x)
      have h3 : (∑ Z : Fin δ → L, tupleProb (p s x) Z * ((distToSet (tupleMs Z) P.CB : ℕ) : ℝ)) =
          nodeError (p s x) P.CB := rfl
      rw [h3]
      calc ENNReal.ofReal (disc (p s x) (sel V hV d (s, x)))
          ≤ ENNReal.ofReal (16 * ((b : ℝ) + 1) * nodeError (p s x) P.CB) :=
            ENNReal.ofReal_le_ofReal (h1.trans h2')
        _ = 16 * (1 + (b : ENNReal)) * ENNReal.ofReal (nodeError (p s x) P.CB) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_add (by positivity) (by norm_num)]
            simp [add_comm]
    have hD : ∀ v, Measurable fun ω : Rand S G => F₁ ω.1 ((states G ω t).2 v) (lab v ω) :=
      fun v => measurable_node A G v F₁ hF₁
    have hE : ∀ v, Measurable fun ω : Rand S G => F₂ ω.1 ((states G ω t).2 v) (lab v ω) :=
      fun v => measurable_node A G v F₂ hF₂
    have hpw : ∀ ω : Rand S G,
        ((whiteError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) +
          blackError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) : ℕ) : ENNReal) ≤
        (whiteError P G (output A G ω) : ENNReal) +
          ∑ v : Fin G.nB, F₁ ω.1 ((states G ω t).2 v) (lab v ω) := by
      intro ω
      have := pointwise P hW A A' hA'v G ω
      have h' : ((whiteError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) +
          blackError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) : ℕ) : ENNReal) ≤
          ((whiteError P G (output A G ω) + ∑ v : Fin G.nB, (Finset.univ.filter fun j =>
            A'.rule ω.1 ((states G ω t).2 v) j ≠
              output A G ω (G.edge.symm (v, (ω.2.2 v).1.perm j))).card : ℕ) : ENNReal) := by
        exact_mod_cast this
      refine h'.trans (le_of_eq ?_)
      push_cast
      rfl
    have hbl : ∀ ω : Rand S G, ∑ v : Fin G.nB, F₂ ω.1 ((states G ω t).2 v) (lab v ω) ≤
        (((whiteError P G (output A G ω) + blackError P G (output A G ω)) : ℕ) : ENNReal) := by
      intro ω
      have e : ∑ v : Fin G.nB, F₂ ω.1 ((states G ω t).2 v) (lab v ω) =
          (blackError P G (output A G ω) : ENNReal) := by
        unfold blackError
        push_cast
        apply Finset.sum_congr rfl; intro v _
        simp only [hF₂def, hlab, tupleMs, blackConf]
        congr 2
        exact map_perm (fun j => output A G ω (G.edge.symm (v, j))) (ω.2.2 v).1.perm
      rw [e]; exact_mod_cast Nat.le_add_left _ _
    have hwz : ∫⁻ ω, (whiteError P G (output A G ω) : ENNReal) ∂(randMeasure μ G) = 0 := hA G hG
    calc ∫⁻ ω, ((whiteError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) +
          blackError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) : ℕ) : ENNReal)
          ∂(randMeasure μ G)
        ≤ ∫⁻ ω, ((whiteError P G (output A G ω) : ENNReal) +
            ∑ v : Fin G.nB, F₁ ω.1 ((states G ω t).2 v) (lab v ω)) ∂(randMeasure μ G) :=
          lintegral_mono hpw
      _ = ∫⁻ ω, (whiteError P G (output A G ω) : ENNReal) ∂(randMeasure μ G) +
            ∫⁻ ω, ∑ v : Fin G.nB, F₁ ω.1 ((states G ω t).2 v) (lab v ω) ∂(randMeasure μ G) :=
          lintegral_add_right _ (Finset.measurable_sum _ fun v _ => hD v)
      _ = ∑ v : Fin G.nB, ∫⁻ ω, F₁ ω.1 ((states G ω t).2 v) (lab v ω) ∂(randMeasure μ G) := by
          rw [hwz, zero_add, lintegral_finsetSum _ fun v _ => hD v]
      _ = ∑ v : Fin G.nB, ∫⁻ ω, ∑ Z : Fin δ → L,
            ENNReal.ofReal (tupleProb (p ω.1 ((states G ω t).2 v)) Z) *
              F₁ ω.1 ((states G ω t).2 v) Z ∂(randMeasure μ G) :=
          Finset.sum_congr rfl fun v _ => hK₁ v
      _ ≤ ∑ v : Fin G.nB, ∫⁻ ω, 16 * (1 + (b : ENNReal)) * ∑ Z : Fin δ → L,
            ENNReal.ofReal (tupleProb (p ω.1 ((states G ω t).2 v)) Z) *
              F₂ ω.1 ((states G ω t).2 v) Z ∂(randMeasure μ G) :=
          Finset.sum_le_sum fun v _ => lintegral_mono fun ω => hpt _ _
      _ = 16 * (1 + (b : ENNReal)) * ∑ v : Fin G.nB,
            ∫⁻ ω, F₂ ω.1 ((states G ω t).2 v) (lab v ω) ∂(randMeasure μ G) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (by simp)), hK₂ v]
      _ = 16 * (1 + (b : ENNReal)) *
            ∫⁻ ω, ∑ v : Fin G.nB, F₂ ω.1 ((states G ω t).2 v) (lab v ω) ∂(randMeasure μ G) := by
          rw [lintegral_finsetSum _ fun v _ => hE v]
      _ ≤ 16 * (1 + (b : ENNReal)) * expError P μ A G := by
          gcongr
          exact lintegral_mono hbl
  · 
    let A' : Algorithm S L δ Δ t := ⟨fun _ _ => c₀, fun i ℓ => MeasurableSet.const _⟩
    have hA'v : A'.WhiteValid P.swap := fun s x => hc₀
    refine ⟨A', hA'v, ?_⟩
    intro G hG
    rw [expError_swap]
    have hz : ∀ ω : Rand S G, ((whiteError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) +
          blackError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) : ℕ) : ENNReal) = 0 := by
      intro ω
      rw [white_zero P A' hA'v G ω, zero_add]
      have : blackError P.swap G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) = 0 := by
        unfold blackError
        apply Finset.sum_eq_zero
        intro w _
        by_cases hΔ : Δ = 0
        · subst hΔ
          obtain ⟨C, hC⟩ := hW
          have hC0 : C = 0 := Multiset.card_eq_zero.1 (P.CW_card C hC)
          apply distToSet_self
          show blackConf G.swap _ w ∈ P.CW
          have : blackConf G.swap (fun e : Fin G.nB × Fin δ =>
            A'.rule ω.1 ((states G ω t).2 e.1) ((ω.2.2 e.1).1.perm.symm e.2)) w = 0 := by
            unfold blackConf; simp
          rw [this, ← hC0]; exact hC
        · exfalso
          have hδ : δ = 0 := by omega
          have := (G.edge (w, ⟨0, Nat.pos_of_ne_zero hΔ⟩)).2.isLt
          omega
      rw [this]; simp
    simp only [hz, lintegral_zero, zero_le]
