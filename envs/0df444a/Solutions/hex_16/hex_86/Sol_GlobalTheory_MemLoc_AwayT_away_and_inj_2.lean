-- Prove2me | solution 2 for GlobalTheory.MemLoc.AwayT.away_and_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:34.995477+00:00
-- url     : https://prove2.me/submissions/8722ee23-3624-4ff3-923c-51513472bb00

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_26.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisEqAcrisLocalizationPeriodTStatement
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Theorems.hex_55.hex_58.Thm_GlobalTheory_MemLoc_AwayT_plusInj
import Theorems.hex_2f.hex_d5.Thm_GlobalTheory_MemLoc_AwayT_awayT
import Theorems.hex_d9.hex_a1.Thm_GlobalTheory_MemLoc_AwayT_plusAwayT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.AwayT
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.AwayT
theorem _root_.solution (l : ℕ) [Fact l.Prime] (C : Core l) : C.AwayT ∧ C.PlusAwayT ∧ C.PlusInj :=
  ⟨awayT C, plusAwayT C, plusInj C⟩
end GlobalTheory.MemLoc.AwayT
