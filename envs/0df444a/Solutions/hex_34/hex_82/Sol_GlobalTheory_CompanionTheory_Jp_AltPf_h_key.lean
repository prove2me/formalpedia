-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.h_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:29:43.673916+00:00
-- url     : https://prove2.me/submissions/11aa3753-e868-4384-96bc-c3788ccd0cc6

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Theorems.hex_af.hex_7b.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_map_nU
import Theorems.hex_13.hex_83.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_h_pM_mul
import Theorems.hex_65.hex_4d.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_h_inL
import Theorems.hex_12.hex_f0.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_tau_nU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution (hIw : JpIw) (hHgt : JpHgt) [Fintype (IsLocalRing.ResidueField O)] {ϖ : O} (hϖ : Irreducible ϖ)
    {w : Lˣ} (hw : (w : L) = algebraMap O L ϖ) {nv : Lˣ →* ℝ≥0} (hnv : NvOK (O := O) nv w)
    {h : GL (Ix n) L → ℝ≥0} (hh : IsHgt (O := O) nv h) (κ κ' : GL (Ix n) O)
    (a d : GL (Fin n) L) (b : Matrix (Fin n) (Fin n) L)
    (e : inL κ * tauM w = pM a d b * inL κ') (y : Matrix (Fin n) (Fin n) O) :
    h (inL κ * nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L))) *
        (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) ^ (2 * iD (resK κ')) =
      (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) ^ (2 * iD (resK (κ' * nU y))) := by
  set q : ℝ≥0 := (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) with hq
  set C : ℝ≥0 := nv (Matrix.GeneralLinearGroup.det a) / nv (Matrix.GeneralLinearGroup.det d) with hC
  have hq0 : q ≠ 0 := by
    simp [hq, Fintype.card_ne_zero]
  have e1 : (inL κ : GL (Ix n) L) = pM a d b * (inL κ' * (tauM w)⁻¹) := by
    rw [← mul_assoc, ← e, mul_inv_cancel_right]
  have e2 : (inL κ * nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)) : GL (Ix n) L) =
      pM a d b * (inL (κ' * nU y) * (tauM w)⁻¹) := by
    have t := tau_nU w (y.map (algebraMap O L))
    have t' : (nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)) : GL (Ix n) L) =
        tauM w * nU (y.map (algebraMap O L)) * (tauM w)⁻¹ := by
      rw [t, mul_inv_cancel_right]
    rw [t', map_mul, map_nU, ← mul_assoc, ← mul_assoc, ← mul_assoc, e, mul_assoc _ (inL κ')]
  have h1 : (1 : ℝ≥0) = C * (q ^ (2 * iD (resK κ')) / q ^ n) := by
    have := h_inL (L := L) hh κ
    rw [e1, h_pM_mul hIw hh, hHgt O L n ϖ hϖ w hw nv hnv h hh κ'] at this
    exact this.symm
  have h2 : h (inL κ * nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L))) =
      C * (q ^ (2 * iD (resK (κ' * nU y))) / q ^ n) := by
    rw [e2, h_pM_mul hIw hh, hHgt O L n ϖ hϖ w hw nv hnv h hh]
  rw [h2]
  calc C * (q ^ (2 * iD (resK (κ' * nU y))) / q ^ n) * q ^ (2 * iD (resK κ'))
      = q ^ (2 * iD (resK (κ' * nU y))) * (C * (q ^ (2 * iD (resK κ')) / q ^ n)) := by
        simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [← h1, mul_one]
end GlobalTheory.CompanionTheory.Jp.AltPf
