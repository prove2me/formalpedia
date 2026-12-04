-- Prove2me | solution 1 for GlobalTheory.Cyc.map_mem_EurT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:20:14.141294+00:00
-- url     : https://prove2.me/submissions/eb2266e9-7696-4b4a-ab73-7aab59e948a8

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_3b.hex_7a.Thm_GlobalTheory_Cyc_tmul_mem_EurT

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
variable {G : Type} [Group G] [TopologicalSpace G]
variable {LL : FinExt l} {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)}
namespace GlobalTheory.Cyc
theorem _root_.solution {T' : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)} (σ : WCb l →ₐ[ℤ_[l]] WCb l)
    (hσ : ∀ x ∈ Eur io, σ x ∈ Eur io) (f : ↥T.L.T →ₗ[↥(OL LL)] ↥T'.L.T) {z : TW (RW LL) T}
    (hz : z ∈ EurT LL io T) :
    TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id ↥(OL LL) ↥(OL LL)) σ).toLinearMap f z ∈
      EurT LL io T' := by
  refine (Submodule.span_le (p := (EurT LL io T').comap (TensorProduct.map
    (Algebra.TensorProduct.map (AlgHom.id ↥(OL LL) ↥(OL LL)) σ).toLinearMap f))).2 ?_ hz
  rintro _ ⟨w, hw, t, rfl⟩
  exact tmul_mem_EurT (hσ w hw) (f t)
end GlobalTheory.Cyc
