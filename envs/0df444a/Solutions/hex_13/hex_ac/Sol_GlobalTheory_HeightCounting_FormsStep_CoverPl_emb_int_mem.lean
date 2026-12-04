-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FormsStep.CoverPl.emb_int_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:33.808377+00:00
-- url     : https://prove2.me/submissions/c312bac5-eb83-4a2e-ba1d-89c1e28680d7

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep GlobalTheory.HeightCounting.FormsStep.CoverPl
variable {K : Type} [Field K]
namespace GlobalTheory.HeightCounting.FormsStep.CoverPl
theorem _root_.solution [NumberField K] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (e : K →+* FractionRing O) (a : 𝓞 K) : ∃ y : O, algebraMap O (FractionRing O) y = e a := by
  obtain ⟨p, hp, hev⟩ := NumberField.RingOfIntegers.isIntegral_coe a
  have h1 : IsIntegral O (e (a : K)) := by
    refine ⟨p.map (algebraMap ℤ O), hp.map _, ?_⟩
    have hc : (algebraMap O (FractionRing O)).comp (algebraMap ℤ O) = e.comp (algebraMap ℤ K) := RingHom.ext_int _ _
    rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, hev, map_zero]
  exact IsIntegrallyClosed.isIntegral_iff.mp h1
end GlobalTheory.HeightCounting.FormsStep.CoverPl
