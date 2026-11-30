-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.WeilVac.areaOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:59.594625+00:00
-- url     : https://prove2.me/submissions/c5b11475-6cec-4cdc-8cb9-21a4e3a8fa4b

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_0b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLatticeSesquilinearFormIsHerm
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasis
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Theorems.hex_32.hex_06.Thm_GlobalTheory_Mem_Col2_ThetaVec_area_eq
import Theorems.hex_f9.hex_6c.Thm_GlobalTheory_OddTheta_area_eq
import Theorems.hex_15.hex_f3.Thm_GlobalTheory_PlaneLattice_area_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker Complex Classical
open Formalism.L2.Th1.H (matH alphaQ qOf opU slice pow4)
open scoped BigOperators ComplexConjugate Real
open GlobalTheory.Mem.Col2.WeilVac
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace GlobalTheory.Mem.Col2.WeilVac
theorem _root_.solution (B : Base D cc δ) : B.AreaOK := by
  rw [Base.AreaOK, ThetaVec.area_eq]
  exact GlobalTheory.OddTheta.area_eq B.L _ fun z => by rw [← B.lat]; rfl
end GlobalTheory.Mem.Col2.WeilVac
