-- Prove2me | Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
-- name    : GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:40:00.518641+00:00
-- url     : https://prove2.me/theorems/ef47707f-de52-56cd-b2a4-6a5d2e207301
-- title:
--   Quadratic Dirichlet Conductor
-- statement:
--   Definitions and structural lemmas for Quadratic Dirichlet Conductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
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
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Norm
variable {v : HeightOneSpectrum (𝓞 ℚ)}
end Norm
section Padic
variable {p : ℕ} [Fact p.Prime]
end Padic
section Local
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end Local
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global


