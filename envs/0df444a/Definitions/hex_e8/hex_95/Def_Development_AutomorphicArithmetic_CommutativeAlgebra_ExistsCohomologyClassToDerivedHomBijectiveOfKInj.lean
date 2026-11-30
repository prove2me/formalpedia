-- Prove2me | Definitions.hex_e8.hex_95.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCohomologyClassToDerivedHomBijectiveOfKInj
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCohomologyClassToDerivedHomBijectiveOfKInj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:16.532998+00:00
-- url     : https://prove2.me/theorems/e8955236-ebd5-5d80-8ef9-0df144f1edbb
-- title:
--   Exists Cohomology Class To Derived Hom Bijective Of KInj
-- statement:
--   Definitions and structural lemmas for Exists Cohomology Class To Derived Hom Bijective Of KInj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsCohomologyClassToDerivedHomBijectiveOfKInj.lean

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_e1.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExtFreeEtaleSheafYoneda
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc


