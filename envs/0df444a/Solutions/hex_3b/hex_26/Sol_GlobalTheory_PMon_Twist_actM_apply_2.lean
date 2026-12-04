-- Prove2me | solution 2 for GlobalTheory.PMon.Twist.actM_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:12.591069+00:00
-- url     : https://prove2.me/submissions/3e58d825-8940-49b5-adf7-badb8765a35b

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisExtra
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_af.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasHodgeTateWeightFrameCharacterTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Twist
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.PMon.Twist
theorem _root_.solution (g : GQ l) (b : P.R.BdR) : actM P g b = P.actQdR g b := rfl
end GlobalTheory.PMon.Twist
