-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice1.sm_lev_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:44:04.127569+00:00
-- url     : https://prove2.me/submissions/ee08f265-7cb0-465d-814c-2396d2caf0b3

import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_7f.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRestrictionSmooth
import Theorems.hex_fc.hex_0a.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_contDiff_blockOne
import Theorems.hex_25.hex_78.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_blockOne_val
import Theorems.hex_e7.hex_ba.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_exists_val_of_mem_invSet
import Theorems.hex_cb.hex_6f.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_toL_val_mem_invSet
import Theorems.hex_98.hex_51.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_infGL
import Theorems.hex_26.hex_be.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_mul_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice1
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (F : GA E (r + s) → ℂ)
    (hF : F ∈ Sm E (r + s)) : (fun m : GA E r => F (lev (Ad E) r s (m, 1))) ∈ Sm E r := by
  intro g
  have hmaps : Set.MapsTo (blockOne E r s) (invSet E r) (invSet E (r + s)) := by
    intro x hx
    obtain ⟨y, rfl⟩ := exists_val_of_mem_invSet hx
    rw [blockOne_val]
    exact toL_val_mem_invSet _
  have hcomp := (hF (lev (Ad E) r s (g, 1))).comp contDiff_blockOne.contDiffOn hmaps
  refine hcomp.congr fun x hx => ?_
  obtain ⟨y, rfl⟩ := exists_val_of_mem_invSet hx
  rw [Function.comp_apply, blockOne_val, chart_val, chart_val]
  have e1 : lev (Ad E) r s (infGL E r y, 1) = infGL E (r + s) (lev (Cinf E) r s (y, 1)) := by
    rw [← lev_infGL, map_one]
  rw [← e1, lev_mul_one]
end GlobalTheory.CompanionTheory.CTFin.Slice1
