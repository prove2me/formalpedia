-- Prove2me | solution 1 for GlobalTheory.T.tempered_of_lpDim_le_one_of_unit_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:39:29.136626+00:00
-- url     : https://prove2.me/submissions/67cdf743-7b47-4b3c-a8e6-b1d5e7a1634f

import Mathlib
import Definitions.hex_bf.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfLpDimLeOneOfUnitEigenvalues
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_ec.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfLpDimLeOneOfUnitEigenvaluesStatement
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_WeilDeligne_WD_tempered_of_lpDim_le_one_of_norm_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a : WD h), a.lpDim ≤ 1 → (∀ φ : Weil h, deg φ = 1 → ∀ α ∈ a.eig φ, ‖α‖ = 1) → a.tempered := by
  first | exact @GlobalTheory.WeilDeligne.WD.tempered_of_lpDim_le_one_of_norm_eig | exact GlobalTheory.WeilDeligne.WD.tempered_of_lpDim_le_one_of_norm_eig | (intros; apply GlobalTheory.WeilDeligne.WD.tempered_of_lpDim_le_one_of_norm_eig <;> assumption)
end _root_.GlobalTheory.T
