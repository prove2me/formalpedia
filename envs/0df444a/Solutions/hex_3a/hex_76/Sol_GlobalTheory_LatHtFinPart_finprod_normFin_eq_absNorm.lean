-- Prove2me | solution 1 for GlobalTheory.LatHtFinPart.finprod_normFin_eq_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:21.481477+00:00
-- url     : https://prove2.me/submissions/8447f333-f07a-4541-bd2e-21ff8cece0ab

import Mathlib
import Definitions.hex_01.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealExistsStatement
import Definitions.hex_39.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentIdealLocalValuationBoundStatement
import Definitions.hex_02.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentIdealLocalLatticeValuationStatement
import Definitions.hex_5b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOfValuationProfileStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormProductOverPlacesStatement
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProduct
import Theorems.hex_ce.hex_81.Thm_GlobalTheory_EisMidHtScale_compFin_adVec
import Theorems.hex_76.hex_56.Thm_GlobalTheory_T_content_ideal_local_lattice_valuation
import Theorems.hex_f2.hex_de.Thm_GlobalTheory_T_content_ideal_local_valuation_bound
import Theorems.hex_b3.hex_2e.Thm_GlobalTheory_T_ideal_norm_product_over_places
import Theorems.hex_fb.hex_ba.Thm_GlobalTheory_T_lattice_vector_content_ideal_exists
import Theorems.hex_1d.hex_f7.Thm_GlobalTheory_T_local_norm_of_valuation_profile


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatHtFinPart
namespace GlobalTheory.LatHtFinPart
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), Submodule.IsLattice E L → ∀ u : Fin n → E, u ≠ 0 →
      ∃ I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E, I ≠ 0 ∧ (∀ c : E, c ∈ I ↔ c • u ∈ L) ∧
        ∏ᶠ v, (GlobalTheory.EisMidHt.normFin F L v (fun i => compFin F E v (GlobalTheory.EisMidHt.adVec F u i)) : ℝ) =
          (FractionalIdeal.absNorm I : ℝ) := by
  intro F E _ _ _ _ _ n L hL u hu
  obtain ⟨I, hI0, hI⟩ := GlobalTheory.T.lattice_vector_content_ideal_exists E n L hL u hu
  refine ⟨I, hI0, hI, ?_⟩
  have h : ∀ v : HeightOneSpectrum (𝓞 F),
      (GlobalTheory.EisMidHt.normFin F L v (fun i => compFin F E v (GlobalTheory.EisMidHt.adVec F u i)) : ℝ) =
        ∏ w ∈ Formalism.L2.Host.aboveF (L := E) F v, (Ideal.absNorm w.asIdeal : ℝ) ^ FractionalIdeal.count E w I := by
    intro v
    have e : (fun i => compFin F E v (GlobalTheory.EisMidHt.adVec F u i)) = fun i => (1 : Fv F v) ⊗ₜ[F] u i :=
      funext fun i => GlobalTheory.EisMidHtScale.compFin_adVec v u i
    rw [e]
    exact GlobalTheory.T.local_norm_of_valuation_profile F E n L v _ _ fun c =>
      ⟨GlobalTheory.T.content_ideal_local_lattice_valuation F E n L hL u hu I hI0 hI v c, GlobalTheory.T.content_ideal_local_valuation_bound F E n L hL u hu I hI0 hI v c⟩
  rw [finprod_congr h]
  exact GlobalTheory.T.ideal_norm_product_over_places F E I hI0
end GlobalTheory.LatHtFinPart
