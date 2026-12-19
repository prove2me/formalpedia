-- Prove2me | Definitions.hex_75.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticFieldSplitPrimeTwoPlaces
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticFieldSplitPrimeTwoPlaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T14:25:27.903973+00:00
-- url     : https://prove2.me/theorems/75b339ba-58f5-5654-8fc9-b3cb4b5a0c95
-- title:
--   Quadratic Field Split Prime Two Places
-- statement:
--   Definitions and structural lemmas for Quadratic Field Split Prime Two Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/QuadraticFieldSplitPrimeTwoPlaces.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.S2
open scoped Pointwise


