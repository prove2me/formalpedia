-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:53:43.252416+00:00
-- url     : https://prove2.me/submissions/3c679869-227d-4fc6-a702-bac480bf2340

import Theorems.hex_d9.hex_5f.Thm_FacilityIncompatibilities_UniformMatroid_lemma_6
import Theorems.hex_22.hex_c4.Thm_FacilityIncompatibilities_UniformMatroid_lemma_9
set_option autoImplicit false

open scoped ENNReal

namespace FacilityIncompatibilities.UniformMatroid.MS4L10

variable {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)

theorem dist_nonneg (hI : I.Valid) (j : C) (i : F) : 0 ≤ I.dist j i := by
  have h := hI.d_triangle (Sum.inl j) (Sum.inr i) (Sum.inl j)
  rw [hI.d_self, hI.d_comm (Sum.inr i) (Sum.inl j)] at h
  unfold Instance.dist; linarith

theorem connCost_nonneg (hI : I.Valid) (σ : C → F) : 0 ≤ I.connCost σ :=
  Finset.sum_nonneg fun j _ => dist_nonneg I hI j (σ j)

theorem openCost_nonneg (hI : I.Valid) (X : Finset F) : 0 ≤ I.openCost X :=
  Finset.sum_nonneg fun i _ => hI.f_nonneg i

theorem A_eq_of_opt {X : Finset F} {σ : C → F} (h : I.IsOptAssignment X σ) :
    I.A X = ENNReal.ofReal (I.connCost σ) := by
  apply le_antisymm
  · exact iInf₂_le σ h.1
  · exact le_iInf₂ fun σ' h' => ENNReal.ofReal_le_ofReal (h.2 σ' h')

theorem exists_opt {X : Finset F} (hX : I.IsFeasible X) : ∃ σ, I.IsOptAssignment X σ := by
  classical
  obtain ⟨σ0, h0⟩ := hX
  have : Nonempty {σ : C → F // I.IsFeasibleAssignment X σ} := ⟨⟨σ0, h0⟩⟩
  obtain ⟨⟨σ, hσ⟩, hmin⟩ := Finite.exists_min (fun s : {σ : C → F // I.IsFeasibleAssignment X σ} =>
    I.connCost s.1)
  exact ⟨σ, hσ, fun σ' h' => hmin ⟨σ', h'⟩⟩

theorem fa_of_subset {X Y : Finset F} (hXY : X ⊆ Y) {σ : C → F} (h : I.IsFeasibleAssignment X σ) :
    I.IsFeasibleAssignment Y σ := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun j => hXY (h1 j), fun i hi => ?_⟩
  by_cases hiX : i ∈ X
  · exact h2 i hiX
  · have : σ ⁻¹' {i} = ∅ := by
      ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; exact hiX (h ▸ h1 j)
    rw [this]; exact I.M.empty_indep

theorem feas_of_subset {X Y : Finset F} (hXY : X ⊆ Y) (hX : I.IsFeasible X) : I.IsFeasible Y := by
  obtain ⟨σ, h⟩ := hX
  exact ⟨σ, fa_of_subset I hXY h⟩

noncomputable def Ar (X : Finset F) : ℝ := (I.A X).toReal

theorem Ar_nonneg (X : Finset F) : 0 ≤ Ar I X := ENNReal.toReal_nonneg

theorem A_ne_top {X : Finset F} (hX : I.IsFeasible X) : I.A X ≠ ⊤ := by
  obtain ⟨σ, hσ⟩ := exists_opt I hX
  rw [A_eq_of_opt I hσ]; exact ENNReal.ofReal_ne_top

theorem A_eq_ofReal {X : Finset F} (hX : I.IsFeasible X) : I.A X = ENNReal.ofReal (Ar I X) := by
  unfold Ar; rw [ENNReal.ofReal_toReal (A_ne_top I hX)]

theorem A_anti {X Y : Finset F} (hXY : X ⊆ Y) : I.A Y ≤ I.A X :=
  le_iInf₂ fun σ h => iInf₂_le σ (fa_of_subset I hXY h)

theorem Ar_anti {X Y : Finset F} (hXY : X ⊆ Y) (hX : I.IsFeasible X) : Ar I Y ≤ Ar I X :=
  ENNReal.toReal_mono (A_ne_top I hX) (A_anti I hXY)

theorem Ar_super (hI : I.Valid) (X Y : Finset F) (h : I.IsFeasible (X ∩ Y)) :
    Ar I X + Ar I Y ≤ Ar I (X ∪ Y) + Ar I (X ∩ Y) := by
  have hX : I.IsFeasible X := feas_of_subset I Finset.inter_subset_left h
  have hY : I.IsFeasible Y := feas_of_subset I Finset.inter_subset_right h
  have hU : I.IsFeasible (X ∪ Y) := feas_of_subset I Finset.subset_union_left hX
  have hs := lemma_6 I hI X Y
  rw [A_eq_ofReal I hX, A_eq_ofReal I hY, A_eq_ofReal I hU, A_eq_ofReal I h,
    ← ENNReal.ofReal_add (Ar_nonneg I _) (Ar_nonneg I _),
    ← ENNReal.ofReal_add (Ar_nonneg I _) (Ar_nonneg I _)] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Ar_nonneg I _) (Ar_nonneg I _))).1 hs

theorem cost_real (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) :
    I.cost X = ENNReal.ofReal (I.openCost X + Ar I X) := by
  unfold Instance.cost
  rw [A_eq_ofReal I hX, ENNReal.ofReal_add (openCost_nonneg I hI X) (Ar_nonneg I X)]

theorem cost_le_real (hI : I.Valid) {X Y : Finset F} (hX : I.IsFeasible X) (hY : I.IsFeasible Y)
    (h : I.cost X ≤ I.cost Y) : I.openCost X + Ar I X ≤ I.openCost Y + Ar I Y := by
  rw [cost_real I hI hX, cost_real I hI hY] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (openCost_nonneg I hI Y) (Ar_nonneg I Y))).1 h

theorem del_chain (hI : I.Valid) (S P : Finset F) (hP : I.IsFeasible P) (hPS : P ⊆ S) (T : Finset F)
    (hT : ∀ i ∈ T, i ∈ S ∧ i ∉ P) :
    ∑ i ∈ T, (Ar I (S.erase i) - Ar I S) ≤ Ar I (S \ T) - Ar I S := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T' haT ih =>
    have ih' := ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    obtain ⟨haS, haP⟩ := hT a (Finset.mem_insert_self a T')
    have e1 : S.erase a ∪ (S \ T') = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hx : x = a
        · subst hx; exact Or.inr ⟨h, haT⟩
        · exact Or.inl ⟨hx, h⟩
    have e2 : S.erase a ∩ (S \ T') = S \ insert a T' := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      tauto
    have hfe : I.IsFeasible (S \ insert a T') := by
      apply feas_of_subset I _ hP
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      refine ⟨hPS hx, ?_⟩
      rintro (h | h)
      · subst h; exact haP hx
      · exact (hT x (Finset.mem_insert_of_mem h)).2 hx
    have hsup := Ar_super I hI (S.erase a) (S \ T') (by rw [e2]; exact hfe)
    rw [e1, e2] at hsup
    rw [Finset.sum_insert haT]
    linarith

theorem main (hI : I.Valid) (S O : Finset F) (σO π : C → F) (hS : I.IsDeleteLocalOpt S)
    (hσO : I.IsOptAssignment O σO) (hπ : I.IsWMin S σO π) :
    ENNReal.ofReal (I.openCost (S \ assignImage π)) ≤ 2 * I.A O := by
  classical
  set P := assignImage π with hPdef
  have hSf : I.IsFeasible S := hS.1
  have hOf : I.IsFeasible O := ⟨σO, hσO.1⟩
  have hPS : P ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
    exact hπ.1.1 j
  have hPf : I.IsFeasible P := by
    refine ⟨π, fun j => Finset.mem_image_of_mem π (Finset.mem_univ j), fun i _ => ?_⟩
    by_cases hiS : i ∈ S
    · exact hπ.1.2 i hiS
    · have : π ⁻¹' {i} = ∅ := by
        ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h; exact hiS (h ▸ hπ.1.1 j)
      rw [this]; exact I.M.empty_indep
  have hstep : ∀ i ∈ S \ P, I.f i ≤ Ar I (S.erase i) - Ar I S := by
    intro i hi
    obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.1 hi
    have hfe : I.IsFeasible (S.erase i) := by
      apply feas_of_subset I _ hPf
      intro x hx; exact Finset.mem_erase.2 ⟨fun h => hiP (h ▸ hx), hPS hx⟩
    have h := cost_le_real I hI hSf hfe (hS.2 i hiS hfe)
    have ho : I.openCost S = I.f i + I.openCost (S.erase i) := by
      unfold Instance.openCost; rw [Finset.add_sum_erase _ _ hiS]
    rw [ho] at h; linarith
  have hch := del_chain I hI S P hPf hPS (S \ P) (fun i hi => Finset.mem_sdiff.1 hi)
  have hSSP : S \ (S \ P) = P := Finset.sdiff_sdiff_eq_self hPS
  rw [hSSP] at hch
  have h9 := lemma_9 I hI S O σO π hσO hπ
  rw [A_eq_ofReal I hPf, A_eq_ofReal I hSf, A_eq_ofReal I hOf] at h9
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (Ar I O) = ENNReal.ofReal (2 * Ar I O) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [h2, ← ENNReal.ofReal_add (Ar_nonneg I S) (by linarith [Ar_nonneg I O])] at h9
  have h9' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Ar_nonneg I S)
    (by linarith [Ar_nonneg I O]))).1 h9
  have hsum : I.openCost (S \ P) ≤ ∑ i ∈ S \ P, (Ar I (S.erase i) - Ar I S) :=
    Finset.sum_le_sum hstep
  rw [A_eq_ofReal I hOf, h2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end FacilityIncompatibilities.UniformMatroid.MS4L10

open FacilityIncompatibilities.UniformMatroid in
theorem solution {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)
    (hI : I.Valid) (S O : Finset F) (σO π : C → F) (hS : I.IsDeleteLocalOpt S)
    (hσO : I.IsOptAssignment O σO) (hπ : I.IsWMin S σO π) :
    ENNReal.ofReal (I.openCost (S \ assignImage π)) ≤ 2 * I.A O :=
  FacilityIncompatibilities.UniformMatroid.MS4L10.main I hI S O σO π hS hσO hπ
