-- Prove2me | Definitions.hex_95.hex_60.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralSpanMembershipOfEigen
-- name    : Development_AutomorphicArithmetic_DivisorFrames_IntegralSpanMembershipOfEigen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:27.26859+00:00
-- url     : https://prove2.me/theorems/9560304d-1f01-5138-ac18-dc65db344600
-- title:
--   Integral Span Membership Of Eigen
-- statement:
--   Definitions and structural lemmas for Integral Span Membership Of Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IntegralSpanMembershipOfEigen.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_26.hex_e3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_Casimir
import Definitions.hex_8a.hex_3a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_LocalGen
import Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_NormGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame


