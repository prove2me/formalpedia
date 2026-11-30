-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.twist_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:58.968273+00:00
-- url     : https://prove2.me/submissions/e6ebc86c-1c9f-4064-9ea0-67b2094cbde8

import Definitions.hex_be.hex_14.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomBf
import Definitions.hex_2b.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTwMeas
import Definitions.hex_10.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
import Definitions.hex_7f.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomInt2
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f0.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_ofReal_norm_sq
import Theorems.hex_d2.hex_03.Thm_Formalism_MainNotions_BesselShellMomentBounds_quot_conc
import Theorems.hex_d8.hex_10.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Fu_leftS
import Theorems.hex_d7.hex_f6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Fu_meas
import Theorems.hex_7a.hex_1a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Fu_on
import Theorems.hex_e2.hex_6a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_laLeftS_proved
import Theorems.hex_6a.hex_0e.Thm_Formalism_MainNotions_S_Pv_Mom_lA_twT
import Theorems.hex_49.hex_3d.Thm_Formalism_MainNotions_S_Pv_Mom_map_muS_cjM
import Theorems.hex_40.hex_0f.Thm_Formalism_MainNotions_S_Pv_Mom_twT_conj_S
import Theorems.hex_a8.hex_6d.Thm_Formalism_MainNotions_S_Pv_Mom_twT_mem_UH
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.LowestKTypeMultiplicity
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution (hLN : Formalism.MainNotions.S.Pv.QuotUniq.QuotLeftNorm)
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UH (Hpk k r)) σ)
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) (c : ℂ)
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)}
    (hπ : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {B : H → Wp} (hB : IsBesselMapSm z (psi k r z c) σ π B)
    {μG μW ν : Measure (Mt k r)} (κN : ℝ≥0∞) (hG : IsHaarOn (UH (Hpk k r)) μG) (hW : IsHaarOn (UWset k r z) μW)
    (hS : IsHaarOn (Sset k r z) (muS μW (haarLie (Nset k r) κN)))
    (hq : IsQuotMeas μG (muS μW (haarLie (Nset k r) κN)) ν) {u : H} (hu : IsSmoothVec (k := k) (r := r) σ u)
    {Φ0 : (Fin (r + 1) → ℝ) → ℝ≥0∞} (hΦ0 : Measurable Φ0) :
    ∫⁻ x, Φ0 (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (twT k r) (σ (Matrix.of x) u))‖₊ : ℝ≥0∞) ^ 2 ∂ν =
      ∫⁻ x, Φ0 (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (Matrix.of x) u)‖₊ : ℝ≥0∞) ^ 2 ∂ν := by
  have hconc := Formalism.MainNotions.BesselShellMomentBounds.quot_conc z μG _ ν hG hS hq
  have hae : ∀ᵐ x ∂ν, Matrix.of x ∈ UH (Hpk k r) := by rw [ae_iff]; exact hconc
  have hFm := Fu_meas hσ hB hu hΦ0
  have hmap := map_muS_cjM (z := z) κN hW
  have key : ∫⁻ x, Fu σ z B Φ0 u (fun i j => (twT k r * Matrix.of x) i j) ∂ν = ∫⁻ x, Fu σ z B Φ0 u x ∂ν :=
    hLN k r z μG (muS μW (haarLie (Nset k r) κN)) ν hz hT hG hS hq (twT k r) twT_mem_UH
      (fun s hs => twT_conj_S hs) hmap (Fu σ z B Φ0 u) hFm (Fu_leftS laLeftS_proved hσ hz c hπ hB Φ0 hu)
  have E1 : ∫⁻ x, Φ0 (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (twT k r) (σ (Matrix.of x) u))‖₊ : ℝ≥0∞) ^ 2 ∂ν =
      ∫⁻ x, Fu σ z B Φ0 u (fun i j => (twT k r * Matrix.of x) i j) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hx' : Matrix.of (fun i j => (twT k r * Matrix.of x) i j) ∈ UH (Hpk k r) := WeylGroupFacts.uh_mul twT_mem_UH hx
    rw [Fu_on z B Φ0 u _ hx']
    have e0 : (Matrix.of (fun i j => (twT k r * Matrix.of x) i j) : Matrix _ _ ℂ) = twT k r * Matrix.of x := rfl
    have e1 : σ (twT k r * Matrix.of x) u = σ (twT k r) (σ (Matrix.of x) u) := by
      rw [hσ.1.2 _ twT_mem_UH _ hx]; rfl
    have e2 : (fun a => lA k r z (twT k r * Matrix.of x) a) = (fun a => lA k r z (Matrix.of x) a) :=
      funext fun a => lA_twT hz _ a
    rw [e0, e1, e2, Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq]
  have E2 : ∫⁻ x, Φ0 (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (Matrix.of x) u)‖₊ : ℝ≥0∞) ^ 2 ∂ν =
      ∫⁻ x, Fu σ z B Φ0 u x ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [Fu_on z B Φ0 u x hx, Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq]
  rw [E1, E2, key]
end Formalism.MainNotions.S.Pv.Mom
