-- Prove2me | solution 1 for GlobalTheory.Cyc.map_mem_E0_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:56:04.766909+00:00
-- url     : https://prove2.me/submissions/e3be800c-8ca1-424b-8c46-b92c8dbe4e51

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_9a.hex_d3.Thm_GlobalTheory_Cyc_io_mem_E0
import Theorems.hex_11.hex_d1.Thm_GlobalTheory_Cyc_inv_X_mem_E0
import Theorems.hex_d0.hex_ae.Thm_GlobalTheory_Cyc_map_mem_E0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}
variable (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l)
variable {io}
namespace GlobalTheory.Cyc
theorem _root_.solution (hX : IsUnit (inclW l (io PowerSeries.X))) (σ : WCb l →+* WCb l) (c : ℤ_[l]ˣ)
    (hσ : ∀ a, σ (inclW l (io a)) = inclW l (io (act l ℤ_[l] c a))) {x : WCb l} (hx : x ∈ E0 io) :
    σ x ∈ E0 io := by
  obtain ⟨v, hv, h⟩ := act_X_unit l ℤ_[l] c
  obtain ⟨v', hv'⟩ := hv.exists_right_inv
  obtain ⟨w, hw⟩ := hX.exists_right_inv
  refine map_mem_E0 σ _ hσ ⟨w * inclW l (io v'),
    (E0 io).mul_mem (inv_X_mem_E0 io hw) (io_mem_E0 io _), ?_⟩ hx
  rw [h, map_mul, map_mul, mul_mul_mul_comm, hw, ← map_mul, ← map_mul, hv', map_one, map_one, mul_one]
end GlobalTheory.Cyc
