-- Prove2me | Definitions.hex_6a.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProperOfProjOver
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProperOfProjOver
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T21:01:47.798382+00:00
-- url     : https://prove2.me/theorems/6afb4ae5-8825-5c09-8bea-a9862e89fc59
-- title:
--   Proper Of Proj Over
-- statement:
--   Definitions and structural lemmas for Proper Of Proj Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/ProperOfProjOver.lean

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_84.hex_a0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_ProjProd
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsProjOver PSpace Sp)


