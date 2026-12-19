-- Prove2me | Definitions.hex_fd.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IndLoc0
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IndLoc0
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T18:39:31.265146+00:00
-- url     : https://prove2.me/theorems/fde66bb4-cba4-584b-8145-51a15564a974
-- title:
--   Ind Loc0
-- statement:
--   Definitions and structural lemmas for Ind Loc0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/IndLoc0.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_de.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedFlagCondition
import Definitions.hex_5b.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedDeletionCondition
import Definitions.hex_3c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InertiaActsTriviallyOnRootsOfUnity
import Definitions.hex_a9.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SeedDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.GalN.V
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S2


