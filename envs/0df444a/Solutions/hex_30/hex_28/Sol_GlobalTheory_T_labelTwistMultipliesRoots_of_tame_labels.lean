-- Prove2me | solution 1 for GlobalTheory.T.labelTwistMultipliesRoots_of_tame_labels
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:00:31.848105+00:00
-- url     : https://prove2.me/submissions/02f9a76a-4ef0-4063-9f08-8b79f20f7bf0

import Mathlib
import Definitions.hex_ec.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelTwistMultipliesRootsOfTameLabels
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_a0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelTwistMultipliesRootsOfTameLabelsStatement
import Theorems.hex_cc.hex_76.Thm_P2M_Riemann_LabelTwistMultipliesRootsOfTameLabels_main
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, SumRepresentations.tie0 D → IneRep D → LabDepth D → LabGen D → LabChar D := by
  first | exact @main | exact main | (intros; apply main <;> assumption)
