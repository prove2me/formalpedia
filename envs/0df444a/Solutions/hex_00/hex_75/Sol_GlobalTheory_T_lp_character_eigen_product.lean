-- Prove2me | solution 1 for GlobalTheory.T.lp_character_eigen_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:07:16.451472+00:00
-- url     : https://prove2.me/submissions/c40bbf4c-f462-4f32-866c-b976f4cbe1a7

import Mathlib
import Definitions.hex_b0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharacterEigenProduct
import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_1c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharacterEigenProductStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_11.hex_28.Thm_GlobalTheory_WeilDeligne_prod_eig_lpChar_lpSp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (x : WD h) (l : ℕ) (σ : Weil h), ((x.lpChar (WD.lpSp h l)).eig σ).prod = ((x.eig σ).prod) ^ l := by
  first | exact @GlobalTheory.WeilDeligne.prod_eig_lpChar_lpSp | exact GlobalTheory.WeilDeligne.prod_eig_lpChar_lpSp | (intros; apply GlobalTheory.WeilDeligne.prod_eig_lpChar_lpSp <;> assumption)
end _root_.GlobalTheory.T
