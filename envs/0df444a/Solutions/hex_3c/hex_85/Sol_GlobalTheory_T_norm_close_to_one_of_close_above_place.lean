-- Prove2me | solution 1 for GlobalTheory.T.norm_close_to_one_of_close_above_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:47:07.340828+00:00
-- url     : https://prove2.me/submissions/2fea78ab-4ca5-4398-927b-5ae4a314234d

import Mathlib
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlace
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlaceStatement
import Theorems.hex_b6.hex_5e.Thm_GlobalTheory_NormCompat_NormCont_norm_close_to_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] (v : HeightOneSpectrum (𝓞 E)) (M : ℕ), ∃ M' : ℕ, ∀ z : K, (∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.comap (algebraMap (𝓞 E) (𝓞 K)) = v.asIdeal → w.valuation K (z - 1) ≤ WithZero.exp (-(M' : ℤ))) → v.valuation E (Algebra.norm E z - 1) ≤ WithZero.exp (-(M : ℤ)) := by
  first | exact @GlobalTheory.NormCompat.NormCont.norm_close_to_one | exact GlobalTheory.NormCompat.NormCont.norm_close_to_one | (intros; apply GlobalTheory.NormCompat.NormCont.norm_close_to_one <;> assumption)
end _root_.GlobalTheory.T
