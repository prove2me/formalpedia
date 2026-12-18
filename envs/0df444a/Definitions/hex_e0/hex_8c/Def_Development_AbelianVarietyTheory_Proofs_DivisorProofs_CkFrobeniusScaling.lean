-- Prove2me | Definitions.hex_e0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScaling
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScaling
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:14:31.398283+00:00
-- url     : https://prove2.me/theorems/e08c15e8-6622-5605-81af-3d29111b6441
-- title:
--   Ck Frobenius Scaling
-- statement:
--   Definitions and structural lemmas for Ck Frobenius Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkFrobeniusScaling.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_b8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowupStatement
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_31.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassPullbackFibreDegreeStatement
import Definitions.hex_e7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftPullbackStatement
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KillingElementPullbackStatement
import Definitions.hex_dc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFrobeniusScalingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
end


