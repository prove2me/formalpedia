-- Prove2me | solution 1 for GlobalTheory.T.p_adic_norm_le_one_iff_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:14:39.154319+00:00
-- url     : https://prove2.me/submissions/8cbb48c2-e5ee-4f0a-b42f-6879b75df984

import Mathlib
import Definitions.hex_59.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicNormLeOneIffValuation
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_ea.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicNormLeOneIffValuationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_PlaceNorm_norm_le_one_iff_valuation_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime] (T : CDVR) (io : K →+* T.Fr) (e : ℕ), OverLa la T.V io e → ∀ (k : T.Fr →+* ℂ_[p]) (kO : T.V →+* 𝓞_ℂ_[p]), (∀ a, algebraMap 𝓞_ℂ_[p] ℂ_[p] (kO a) = k (algebraMap T.V T.Fr a)) → ∀ a : K, ‖k (io a)‖ ≤ 1 ↔ la.valuation K a ≤ 1 := by
  first | exact @GlobalTheory.PlaceNorm.norm_le_one_iff_valuation_le_one | exact GlobalTheory.PlaceNorm.norm_le_one_iff_valuation_le_one | (intros; apply GlobalTheory.PlaceNorm.norm_le_one_iff_valuation_le_one <;> assumption)
end _root_.GlobalTheory.T
