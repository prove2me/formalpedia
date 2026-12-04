-- Prove2me | Definitions.hex_49.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GermComapEqAlgebraMapGermOfFiniteEtale
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GermComapEqAlgebraMapGermOfFiniteEtale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T14:06:53.605502+00:00
-- url     : https://prove2.me/theorems/49eb5699-7268-5a29-89c6-85719c155532
-- title:
--   Germ Comap Eq Algebra Map Germ Of Finite Etale
-- statement:
--   Definitions and structural lemmas for Germ Comap Eq Algebra Map Germ Of Finite Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GermComapEqAlgebraMapGermOfFiniteEtale.lean

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.HodgeCoh GlobalTheory.CechDR ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace UpperTheory.Cb
section Alg
variable {B B' K L : Type} [CommRing B] [CommRing B'] [IsDomain B] [IsDomain B'] [Field K] [Field L]
  [Algebra B B'] [Algebra B K] [Algebra K L] [Algebra B' L] [Algebra B L]
  [IsScalarTower B K L] [IsScalarTower B B' L] [IsFractionRing B K] [IsFractionRing B' L]
end Alg
end UpperTheory.Cb


