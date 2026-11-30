-- Prove2me | solution 1 for GlobalTheory.T.span_basis_image_adicCompletion_eq_top_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:26:50.387045+00:00
-- url     : https://prove2.me/submissions/36c70d66-0943-45a3-b236-4bdd56b1354c

import Mathlib
import Definitions.hex_11.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanBasisImageAdicCompletionEqTop
import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_da.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanBasisImageAdicCompletionEqTopStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_31.hex_99.Thm_GlobalTheory_span_basis_image_adicCompletion_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (v : HeightOneSpectrum (𝓞 K)) (v' : HeightOneSpectrum (𝓞 L)) (f : v.adicCompletion K →+* v'.adicCompletion L), Continuous f → (∀ x : K, f (algebraMap K _ x) = algebraMap L _ (algebraMap K L x)) → letI := f.toAlgebra; ∀ (n : ℕ) (b : Module.Basis (Fin n) K L), Submodule.span (v.adicCompletion K) (Set.range fun i => algebraMap L (v'.adicCompletion L) (b i)) = ⊤ := by
  first | exact @GlobalTheory.span_basis_image_adicCompletion_eq_top | exact GlobalTheory.span_basis_image_adicCompletion_eq_top | (intros; apply GlobalTheory.span_basis_image_adicCompletion_eq_top <;> assumption)
end _root_.GlobalTheory.T
