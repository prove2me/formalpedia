-- Prove2me | Definitions.hex_fa.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusFieldComplexRootsNormEqOneCompact
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusFieldComplexRootsNormEqOneCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:12:29.520915+00:00
-- url     : https://prove2.me/theorems/faabb81d-f6a7-58f8-9f39-41c413618a2f
-- title:
--   Torus Field Complex Roots Norm Eq One Compact
-- statement:
--   Definitions and structural lemmas for Torus Field Complex Roots Norm Eq One Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TorusFieldComplexRootsNormEqOneCompact.lean

import Mathlib
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CxRootsInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll GlobalTheory.TrEll.RealTorus
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.RealTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  (P : PPol σ r) {w : InfinitePlace F} (τ : EmbOver E w)
end GlobalTheory.TrEll.RealTorus


