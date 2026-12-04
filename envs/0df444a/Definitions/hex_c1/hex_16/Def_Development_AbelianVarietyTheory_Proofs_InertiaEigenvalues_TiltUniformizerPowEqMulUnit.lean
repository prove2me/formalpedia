-- Prove2me | Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUniformizerPowEqMulUnit
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUniformizerPowEqMulUnit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T20:32:35.153199+00:00
-- url     : https://prove2.me/theorems/c11678fa-3863-5dbf-b717-bf3fbc2ba574
-- title:
--   Tilt Uniformizer Pow Eq Mul Unit
-- statement:
--   Definitions and structural lemmas for Tilt Uniformizer Pow Eq Mul Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUniformizerPowEqMulUnit.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_ce.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTeichmullerLogUnitBcrisStatement
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Definitions.hex_8c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltOfTiltRootFlatAlgebraicAndGaloisFix
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.TiltDiv
variable {l : ℕ} [Fact l.Prime]
def ofCompatible (y : ℕ → Per.OC l) (hy : ∀ n, y (n + 1) ^ l = y n) : OCb l :=
  (⟨fun n => Ideal.Quotient.mk _ (y n), fun n => by rw [← map_pow, hy]⟩ :
    Perfection (ModP (Per.OC l) l) l)
end GlobalTheory.TiltDiv
end
noncomputable section
namespace GlobalTheory.TiltDiv
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.TiltDiv
end
noncomputable section
namespace GlobalTheory.TiltDiv
end GlobalTheory.TiltDiv
end


