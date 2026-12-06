-- Prove2me | solution 2 for GlobalTheory.T.plane_strong_approx_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:12:12.030338+00:00
-- url     : https://prove2.me/submissions/b43adea6-0ad5-49ca-b319-7a55bc8fbe52

import Mathlib
import Definitions.hex_47.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxGenerator
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_3c.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxGeneratorStatement
import Theorems.hex_25.hex_fc.Thm_GlobalTheory_CompanionTheory_SaGen_propGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Sa2.PropGen := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.propGen | exact GlobalTheory.CompanionTheory.SaGen.propGen | (intros; apply GlobalTheory.CompanionTheory.SaGen.propGen <;> assumption)
end _root_.GlobalTheory.T
