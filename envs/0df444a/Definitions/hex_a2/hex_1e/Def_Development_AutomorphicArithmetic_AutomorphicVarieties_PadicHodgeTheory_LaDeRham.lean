-- Prove2me | Definitions.hex_a2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaDeRham
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaDeRham
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T11:26:43.715313+00:00
-- url     : https://prove2.me/theorems/a21e77e0-c9df-588f-8334-23bf3bfe73f4
-- title:
--   La De Rham
-- statement:
--   Definitions and structural lemmas for La De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/LaDeRham.lean

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_c9.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HeckeLAdicParameterAbove_3b4df0594ed887d0
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_d0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaGlob
import Definitions.hex_c7.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteEmb
import Definitions.hex_a1.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RankOneCharacterIsdRAndJumpsZero
import Definitions.hex_25.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfIsNilpotentOfFinrankEqOne
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
section
open GlobalTheory.Pst GlobalTheory.TripleGal
end


