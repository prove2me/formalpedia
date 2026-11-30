-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:31:20.058639+00:00
-- url     : https://prove2.me/submissions/11900719-a4ba-43c8-a3ba-61bca5b9d082

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
import Theorems.hex_ec.hex_0e.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_row_reduction
import Theorems.hex_93.hex_7c.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_lift
import Theorems.hex_b1.hex_c8.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_lower
import Theorems.hex_f5.hex_c8.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_indep_core
import Theorems.hex_8a.hex_a6.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_block_form
import Theorems.hex_96.hex_45.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_det_diagU
import Theorems.hex_39.hex_b5.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_lower_left
import Theorems.hex_86.hex_f8.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_lower_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (w : Lˣ) (hw : (w : L) = algebraMap O L ϖ)
    (κ : GL (Ix n) O) :
    ∃ (a : GL (Fin n) L) (b : Matrix (Fin n) (Fin n) L) (κ₂ : GL (Ix n) O) (dd : GL (Fin n) L) (u : Oˣ),
      Matrix.GeneralLinearGroup.det dd =
        Units.map (algebraMap O L).toMonoidHom u * w ^ (dBlk (resK κ)).rank ∧
      inL κ * (tauM w)⁻¹ = pM a dd⁻¹ b * inL κ₂ := by
  classical
  have hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : IsLocalRing.residue O ϖ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, hmax]
    exact Ideal.mem_span_singleton_self ϖ
  obtain ⟨Pb, Rb, e, hPR, hcard⟩ :=
    GlobalTheory.CompanionTheory.Jp.Hgt.exists_row_reduction
      (GlobalTheory.CompanionTheory.Jp.dBlk (GlobalTheory.CompanionTheory.Jp.resK κ))
  obtain ⟨P, hP⟩ := GlobalTheory.CompanionTheory.Jp.Hgt.exists_lift Pb
  have hPm : ∀ (N : Matrix (Fin n) (Fin n) O) (j c : Fin n),
      IsLocalRing.residue O ((P.1 * N) j c) = (Pb.1 * N.map (IsLocalRing.residue O)) j c := by
    intro N j c
    rw [← hP, ← Matrix.map_mul] <;> rfl
  have hmapC : (GlobalTheory.CompanionTheory.Jp.lowerLeftBlock κ).map (IsLocalRing.residue O) =
      GlobalTheory.CompanionTheory.Jp.lowerLeftBlock (GlobalTheory.CompanionTheory.Jp.resK κ) := by
    ext a c
    first
    | rfl
    | simp [GlobalTheory.CompanionTheory.Jp.lowerLeftBlock, GlobalTheory.CompanionTheory.Jp.resK, Matrix.GeneralLinearGroup.map_apply,
        Matrix.toBlocks₂₁]
  have hmapD : (GlobalTheory.CompanionTheory.Jp.dBlk κ).map (IsLocalRing.residue O) =
      GlobalTheory.CompanionTheory.Jp.dBlk (GlobalTheory.CompanionTheory.Jp.resK κ) := by
    ext a c
    first
    | rfl
    | simp [GlobalTheory.CompanionTheory.Jp.dBlk, GlobalTheory.CompanionTheory.Jp.resK, Matrix.GeneralLinearGroup.map_apply,
        Matrix.toBlocks₂₂]
  have hdiv : ∀ j c, ∃ t : O, e j = 0 → (P.1 * GlobalTheory.CompanionTheory.Jp.dBlk κ) j c = ϖ * t := by
    intro j c
    by_cases hj : e j = 0
    · have hmem : (P.1 * GlobalTheory.CompanionTheory.Jp.dBlk κ) j c ∈ IsLocalRing.maximalIdeal O := by
        rw [← IsLocalRing.residue_eq_zero_iff, hPm, hmapD, hPR, Matrix.diagonal_mul, hj, zero_mul]
      rw [hmax, Ideal.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h0 => absurd h0 hj⟩
  choose t ht using hdiv
  obtain ⟨M, hMl, hMr⟩ : ∃ M : Matrix (Fin n) (GlobalTheory.CompanionTheory.Jp.Ix n) O,
      (∀ j c, M j (Sum.inl c) = if e j = 0 then (P.1 * GlobalTheory.CompanionTheory.Jp.lowerLeftBlock κ) j c
        else ϖ * (P.1 * GlobalTheory.CompanionTheory.Jp.lowerLeftBlock κ) j c) ∧
      (∀ j c, M j (Sum.inr c) = if e j = 0 then t j c else (P.1 * GlobalTheory.CompanionTheory.Jp.dBlk κ) j c) :=
    ⟨fun j => Sum.elim (fun c => if e j = 0 then (P.1 * GlobalTheory.CompanionTheory.Jp.lowerLeftBlock κ) j c
        else ϖ * (P.1 * GlobalTheory.CompanionTheory.Jp.lowerLeftBlock κ) j c)
      (fun c => if e j = 0 then t j c else (P.1 * GlobalTheory.CompanionTheory.Jp.dBlk κ) j c),
      fun _ _ => rfl, fun _ _ => rfl⟩
  have hli : LinearIndependent (IsLocalRing.ResidueField O)
      (fun j c => IsLocalRing.residue O (M j c)) := by
    refine GlobalTheory.CompanionTheory.Jp.Hgt.indep_core
      (GlobalTheory.CompanionTheory.Jp.resK κ) Pb Rb e hPR _ ?_ ?_ ?_
    · intro j c hj
      show IsLocalRing.residue O (M j (Sum.inl c)) = _
      rw [hMl, if_pos hj, hPm, hmapC]
    · intro j c hj
      show IsLocalRing.residue O (M j (Sum.inl c)) = 0
      rw [hMl, if_neg hj, map_mul, hϖ0, zero_mul]
    · intro j c hj
      show IsLocalRing.residue O (M j (Sum.inr c)) = _
      rw [hMr, if_neg hj, hPm, hmapD]
  obtain ⟨κ₂, hκ₂⟩ := GlobalTheory.CompanionTheory.Jp.Hgt.exists_lower M hli
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → Lˣ, ∀ j, δ j = if e j = 0 then 1 else w :=
    ⟨fun j => if e j = 0 then 1 else w, fun _ => rfl⟩
  obtain ⟨dd, hdddef⟩ : ∃ dd : GL (Fin n) L,
      dd = GlobalTheory.CompanionTheory.Jp.Hgt.diagU δ * Matrix.GeneralLinearGroup.map (algebraMap O L) P := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : GL (GlobalTheory.CompanionTheory.Jp.Ix n) L,
      X = GlobalTheory.CompanionTheory.Jp.inL κ * (GlobalTheory.CompanionTheory.Jp.tauM w)⁻¹ := ⟨_, rfl⟩
  have hX : ∀ m c, X.1 (Sum.inr m) (Sum.inl c) = algebraMap O L (GlobalTheory.CompanionTheory.Jp.lowerLeftBlock κ m c) := by
    intro m c
    rw [hXdef]
    exact GlobalTheory.CompanionTheory.Jp.Hgt.lower_left κ w m c
  have hX' : ∀ m c, X.1 (Sum.inr m) (Sum.inr c) =
      algebraMap O L (GlobalTheory.CompanionTheory.Jp.dBlk κ m c) * ((w⁻¹ : Lˣ) : L) := by
    intro m c
    rw [hXdef]
    exact GlobalTheory.CompanionTheory.Jp.Hgt.lower_right κ w m c
  have hdd : ∀ j m, dd.1 j m = (δ j : L) * algebraMap O L (P.1 j m) := by
    intro j m
    rw [hdddef, Units.val_mul]
    show (Matrix.diagonal (fun i => (δ i : L)) *
      (Matrix.GeneralLinearGroup.map (algebraMap O L) P).1) j m = _
    rw [Matrix.diagonal_mul, Matrix.GeneralLinearGroup.map_apply]
  have hentry : ∀ j col, (dd.1 * X.1.submatrix Sum.inr id) j col =
      (δ j : L) * ∑ m, algebraMap O L (P.1 j m) * X.1 (Sum.inr m) col := by
    intro j col
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hdd, Matrix.submatrix_apply, id_eq, mul_assoc]
  have hκ₂L : ∀ j col, (GlobalTheory.CompanionTheory.Jp.inL κ₂).1 (Sum.inr j) col =
      algebraMap O L (M j col) := by
    intro j col
    rw [← hκ₂ j col]
    first
    | rfl
    | simp [GlobalTheory.CompanionTheory.Jp.inL, Matrix.GeneralLinearGroup.map_apply]
  have hPC : ∀ j c, ∑ m, algebraMap O L (P.1 j m) * algebraMap O L (GlobalTheory.CompanionTheory.Jp.lowerLeftBlock κ m c) =
      algebraMap O L ((P.1 * GlobalTheory.CompanionTheory.Jp.lowerLeftBlock κ) j c) := by
    intro j c
    rw [Matrix.mul_apply, map_sum]
    simp only [map_mul]
  have hPD : ∀ j c, ∑ m, algebraMap O L (P.1 j m) *
      (algebraMap O L (GlobalTheory.CompanionTheory.Jp.dBlk κ m c) * ((w⁻¹ : Lˣ) : L)) =
      algebraMap O L ((P.1 * GlobalTheory.CompanionTheory.Jp.dBlk κ) j c) * ((w⁻¹ : Lˣ) : L) := by
    intro j c
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    simp only [map_mul, mul_assoc]
  have hbot : dd.1 * X.1.submatrix Sum.inr id =
      (GlobalTheory.CompanionTheory.Jp.inL κ₂).1.submatrix Sum.inr id := by
    ext j col
    rw [hentry, Matrix.submatrix_apply, id_eq, hκ₂L]
    rcases col with c | c
    · simp only [hX]
      rw [hPC, hMl]
      by_cases hj : e j = 0
      · simp only [hδ j, if_pos hj, Units.val_one, one_mul]
      · simp only [hδ j, if_neg hj, map_mul, ← hw]
    · simp only [hX']
      rw [hPD, hMr]
      by_cases hj : e j = 0
      · simp only [hδ j, if_pos hj, Units.val_one, one_mul]
        rw [ht j c hj, map_mul, ← hw, mul_comm (w : L), mul_assoc, Units.mul_inv, mul_one]
      · simp only [hδ j, if_neg hj]
        rw [mul_comm (w : L), mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨a, b, hab⟩ := GlobalTheory.CompanionTheory.Jp.Hgt.block_form X
    (GlobalTheory.CompanionTheory.Jp.inL κ₂) dd hbot
  have hprod : ∏ j, δ j = w ^ (GlobalTheory.CompanionTheory.Jp.dBlk (GlobalTheory.CompanionTheory.Jp.resK κ)).rank := by
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.prod_const,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hδ j]
    by_cases hj : e j = 0 <;> simp [hj]
  have hdet : Matrix.GeneralLinearGroup.det dd = Units.map (algebraMap O L).toMonoidHom
      (Matrix.GeneralLinearGroup.det P) * w ^ (GlobalTheory.CompanionTheory.Jp.dBlk (GlobalTheory.CompanionTheory.Jp.resK κ)).rank := by
    rw [hdddef, map_mul, GlobalTheory.CompanionTheory.Jp.Hgt.det_diagU, hprod, Matrix.GeneralLinearGroup.map_det]
    exact mul_comm _ _
  refine ⟨a, b, κ₂, dd, Matrix.GeneralLinearGroup.det P, hdet, ?_⟩
  rw [← hXdef]
  exact hab
end GlobalTheory.CompanionTheory.Jp.Hgt
