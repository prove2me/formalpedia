-- Prove2me | Definitions.hex_6d.hex_5c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ProjectiveLineStdOpensBasicOpenGenerators
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ProjectiveLineStdOpensBasicOpenGenerators
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:08.486405+00:00
-- url     : https://prove2.me/theorems/6d5c3625-90f8-57c0-b520-6d681b3577a8
-- title:
--   Projective Line Std Opens Basic Open Generators
-- statement:
--   Definitions and structural lemmas for Projective Line Std Opens Basic Open Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ProjectiveLineStdOpensBasicOpenGenerators.lean

import Mathlib
import Definitions.hex_24.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineOne
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsMultivariableHensel
namespace UpperTheory.ProjectiveLineClosure
open GroundTheory.Arith.SchemeCoh ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
end UpperTheory.ProjectiveLineClosure


