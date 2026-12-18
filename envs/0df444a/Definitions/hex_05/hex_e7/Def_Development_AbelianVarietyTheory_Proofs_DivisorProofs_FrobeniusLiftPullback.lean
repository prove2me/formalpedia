-- Prove2me | Definitions.hex_05.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:58:12.550091+00:00
-- url     : https://prove2.me/theorems/05e74348-8b1e-5fe1-86bc-a8cb8d701147
-- title:
--   Frobenius Lift Pullback
-- statement:
--   Definitions and structural lemmas for Frobenius Lift Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusLiftPullback.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSubschemeCounitIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MixedLocalChains.PullFrob
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
end GlobalTheory.MixedLocalChains.PullFrob


