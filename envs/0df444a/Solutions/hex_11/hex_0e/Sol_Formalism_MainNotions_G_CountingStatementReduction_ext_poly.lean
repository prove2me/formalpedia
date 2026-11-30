-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.ext_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:56.63865+00:00
-- url     : https://prove2.me/submissions/73e0497c-d2a2-40d3-9418-860b0f05e9c7

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_8d.hex_53.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_condition_from_integral_form
import Theorems.hex_54.hex_f5.Thm_Formalism_MainNotions_G_CountingStatementReduction_ext_abs
import Theorems.hex_d2.hex_82.Thm_Formalism_MainNotions_G_CountingStatementReduction_ext_rep
import Theorems.hex_e8.hex_97.Thm_Formalism_MainNotions_G_CountingStatementReduction_ext_fock_nondeg
import Theorems.hex_4a.hex_6e.Thm_Formalism_CountingSumsFrames_ext_rep
import Theorems.hex_fa.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_complete_reducibility_of_semisimple
import Theorems.hex_13.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_form_contravariant
import Theorems.hex_94.hex_8f.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_isGLRep
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) {K : Type} [Field K] [CharZero K] {N r n : ℕ} (Lt : Letters (Fin N))
    (S : Set (Fin N)) (φ : Fin n → Fin r) (hφ : Function.Injective φ) (la : Fin r → ℤ)
    (e' : Module.End K (MvPolynomial (Fin N × Fin r) K)) (he' : IsIsoProjSet (subOps K Lt S φ) {la ∘ φ} e') :
    ∃ P : Module.End K (MvPolynomial (Fin N × Fin r) K), P * P = P ∧
      LinearMap.range P = weightSp (glOps K r Lt S) la ⊓ hwK (subOps K Lt S φ) ∧
      LinearMap.ker P ⊓ weightSp (glOps K r Lt S) la = lowIm (subOps K Lt S φ) ⊓ weightSp (glOps K r Lt S) la ∧
      (∀ F ∈ weightSp (glOps K r Lt S) la, ∀ G ∈ weightSp (glOps K r Lt S) la, fock (P F) G = fock F (P G)) ∧
      ∀ F ∈ weightSp (glOps K r Lt S) la, P F = e' F := by
  have hE : IsGLRep (glOps K r Lt S) := polynomial_isGLRep Lt S
  have hE' : IsGLRep (fun a b => glOps K r Lt S (φ a) (φ b) : GLOps n K _) := ext_rep hE hφ
  exact ext_abs (glOps K r Lt S) φ hE hE' (complete_reducibility_of_semisimple D (Formalism.MainNotions.G.GLWeightTheory.weight_condition_from_integral_form D) K _ n _ hE')
    (fockBilinear K (Fin N × Fin r)) (fun a b x y => fock_form_contravariant Lt S a b x y)
    (fun x hx => ext_fock_nondeg x hx) la e' he'
end Formalism.MainNotions.G.CountingStatementReduction
