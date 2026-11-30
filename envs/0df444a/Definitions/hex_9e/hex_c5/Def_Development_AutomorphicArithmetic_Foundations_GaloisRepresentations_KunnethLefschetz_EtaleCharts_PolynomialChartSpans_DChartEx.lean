-- Prove2me | Definitions.hex_9e.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_DChartEx
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_DChartEx
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:04:47.755122+00:00
-- url     : https://prove2.me/theorems/9ec594c0-3e52-525d-9eee-0d1cb190381f
-- title:
--   DChart Ex
-- statement:
--   Definitions and structural lemmas for DChart Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/DChartEx.lean

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.DifferentialFormSections
open scoped TensorProduct
namespace UpperTheory.Gal.KunnethLefschetz.G
section alg
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
end alg
section geo
variable {R : Type} [CommRing R]
end geo
end UpperTheory.Gal.KunnethLefschetz.G


