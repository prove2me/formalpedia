-- Prove2me | Definitions.hex_77.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetHerm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetHerm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T10:10:44.488993+00:00
-- url     : https://prove2.me/theorems/775b10b6-2065-5bb6-9a1b-d2827a44f3d2
-- title:
--   Pet Herm
-- statement:
--   Definitions and structural lemmas for Pet Herm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/CocycleCoefficients/PetHerm.lean

import Definitions.hex_6b.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CoefFieldEq
import Definitions.hex_1e.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_Thorne
import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolMap
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripIm
import Definitions.hex_0e.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_TailFin
import Definitions.hex_1d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolumeOpenPosUpperHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato UpperTheory.V.Lit CongruenceSubgroup
open scoped Matrix MatrixGroups ModularForm ComplexConjugate


