-- Prove2me | Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:54:28.930575+00:00
-- url     : https://prove2.me/theorems/4eb9c368-9ad5-5bf8-80c9-d85a0a0dde92
-- title:
--   Main Theorem Fields
-- statement:
--   Definitions and structural lemmas for Main Theorem Fields, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
namespace Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
section Torsion
variable {F : Type*} [Field F] [Algebra F ℂ] (A : WeierstrassCurve F)
variable [A.IsElliptic]
end Torsion
section TorsionField
variable {K : Type*} [Field K] [Algebra K ℂ]
end TorsionField
section Frobenius
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
end Frobenius
end
end Elliptic
end GroundTheory.Global


