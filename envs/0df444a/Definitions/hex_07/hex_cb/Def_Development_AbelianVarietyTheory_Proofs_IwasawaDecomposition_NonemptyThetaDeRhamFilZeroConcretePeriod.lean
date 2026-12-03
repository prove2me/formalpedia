-- Prove2me | Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:02.728589+00:00
-- url     : https://prove2.me/theorems/07cb6693-a9c3-524a-85f5-846548e78fa8
-- title:
--   Nonempty Theta De Rham Fil Zero Concrete Period
-- statement:
--   Definitions and structural lemmas for Nonempty Theta De Rham Fil Zero Concrete Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyThetaDeRhamFilZeroConcretePeriod.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
namespace GlobalTheory.MemLoc.TiedTheta
variable {l : ℕ} [Fact l.Prime]
open Classical in

def thetaExt (x : Per.BdR l) : ℂ_[l] :=
  if h : ∃ y : Per.BdRp l, algebraMap (Per.BdRp l) (Per.BdR l) y = x then Per.θD l h.choose else 0
end GlobalTheory.MemLoc.TiedTheta


