-- Prove2me | Definitions.hex_5b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalOfSymmetricMultiadditive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalOfSymmetricMultiadditive
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:29.278659+00:00
-- url     : https://prove2.me/theorems/5bf09c8f-cbc4-55f8-966e-36a9c78b658c
-- title:
--   Exists Linear Functional Of Symmetric Multiadditive
-- statement:
--   Definitions and structural lemmas for Exists Linear Functional Of Symmetric Multiadditive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearFunctionalOfSymmetricMultiadditive.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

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
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
namespace GlobalTheory.MixHt.PolForm
def expv {ι : Type} {n : ℕ} (c : Fin n → ι) : ι →₀ ℕ := ∑ a, Finsupp.single (c a) 1
end GlobalTheory.MixHt.PolForm
namespace GlobalTheory.MixHt
end GlobalTheory.MixHt


