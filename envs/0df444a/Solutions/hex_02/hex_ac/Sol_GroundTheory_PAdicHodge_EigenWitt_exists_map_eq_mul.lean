-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.exists_map_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:10.644814+00:00
-- url     : https://prove2.me/submissions/e233f5a8-2c05-442e-9727-1aed9aaf971c

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Theorems.hex_21.hex_3d.Thm_GroundTheory_PAdicHodge_EigenWitt_map_padicIntToWittFpbar
import Theorems.hex_17.hex_47.Thm_GroundTheory_PAdicHodge_EigenWitt_map_frobenius_comm
import Theorems.hex_5e.hex_60.Thm_GroundTheory_PAdicHodge_EigenWitt_exists_padicInt_of_frobenius_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution {w : ℤ_[p]ˣ} {b : (WittVector p (Fpbar p))ˣ}
    (hb : WittVector.frobenius (b : WittVector p (Fpbar p)) = (b : WittVector p (Fpbar p)) * padicIntToWittFpbar (w : ℤ_[p]))
    (τ : Fpbar p →+* Fpbar p) :
    ∃ z : ℤ_[p], WittVector.map τ (b : WittVector p (Fpbar p)) = padicIntToWittFpbar z * b := by
  set W := padicIntToWittFpbar (p := p)
  have hWu : IsUnit (W w) := (w.isUnit).map _
  set y := WittVector.map τ (b : WittVector p (Fpbar p)) * ((b⁻¹ : (WittVector p (Fpbar p))ˣ) :
    WittVector p (Fpbar p)) with hy
  have hfb : WittVector.frobenius ((b⁻¹ : (WittVector p (Fpbar p))ˣ) : WittVector p (Fpbar p)) *
      (b * W w) = 1 := by
    rw [← hb, ← map_mul, Units.inv_mul, map_one]
  have hfy : WittVector.frobenius y = y := by
    rw [hy, map_mul, ← map_frobenius_comm, hb, map_mul, map_padicIntToWittFpbar]
    have e : WittVector.frobenius ((b⁻¹ : (WittVector p (Fpbar p))ˣ) : WittVector p (Fpbar p)) =
        ((b⁻¹ : (WittVector p (Fpbar p))ˣ) : WittVector p (Fpbar p)) * hWu.unit⁻¹ := by
      have h1 : (b : WittVector p (Fpbar p)) * W w * (((b⁻¹ : (WittVector p (Fpbar p))ˣ) :
          WittVector p (Fpbar p)) * hWu.unit⁻¹) = 1 := by
        calc (b : WittVector p (Fpbar p)) * W w * (((b⁻¹ : (WittVector p (Fpbar p))ˣ) :
              WittVector p (Fpbar p)) * hWu.unit⁻¹)
            = ((b : WittVector p (Fpbar p)) * ((b⁻¹ : (WittVector p (Fpbar p))ˣ) :
              WittVector p (Fpbar p))) * (W w * hWu.unit⁻¹) := by ring
          _ = 1 := by rw [Units.mul_inv, IsUnit.mul_val_inv, one_mul]
      calc WittVector.frobenius ((b⁻¹ : (WittVector p (Fpbar p))ˣ) : WittVector p (Fpbar p))
          = WittVector.frobenius ((b⁻¹ : (WittVector p (Fpbar p))ˣ) : WittVector p (Fpbar p)) *
              ((b * W w) * (((b⁻¹ : (WittVector p (Fpbar p))ˣ) : WittVector p (Fpbar p)) *
                hWu.unit⁻¹)) := by rw [h1, mul_one]
        _ = _ := by rw [← mul_assoc, hfb, one_mul]
    rw [e]
    calc WittVector.map τ (b : WittVector p (Fpbar p)) * W w *
          (((b⁻¹ : (WittVector p (Fpbar p))ˣ) : WittVector p (Fpbar p)) * hWu.unit⁻¹)
        = WittVector.map τ (b : WittVector p (Fpbar p)) *
            ((b⁻¹ : (WittVector p (Fpbar p))ˣ) : WittVector p (Fpbar p)) * (W w * hWu.unit⁻¹) := by
          ring
      _ = y := by rw [IsUnit.mul_val_inv, mul_one]
  obtain ⟨z, hz⟩ := exists_padicInt_of_frobenius_eq hfy
  refine ⟨z, ?_⟩
  rw [hz, hy, mul_assoc, Units.inv_mul, mul_one]
end GroundTheory.PAdicHodge.EigenWitt
