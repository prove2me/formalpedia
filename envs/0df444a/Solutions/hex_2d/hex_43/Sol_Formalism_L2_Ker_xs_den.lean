-- Prove2me | solution 1 for Formalism.L2.Ker.xs_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:05:37.989064+00:00
-- url     : https://prove2.me/submissions/2078cfeb-1d31-4e57-aa35-3fd6b3e84079

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Theorems.hex_2d.hex_cc.Thm_Formalism_L2_Ker_xs_intAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : E)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), P.asIdeal.under (𝓞 F) = v.asIdeal → P.valuation E a ≤ 1) :
    ∃ (d : 𝓞 F) (r : 𝓞 E), d ∉ v.asIdeal ∧ algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) d) * a = algebraMap (𝓞 E) E r := by
  let I : Ideal (𝓞 E) :=
    { carrier := {t | ∃ r : 𝓞 E, algebraMap (𝓞 E) E t * a = algebraMap (𝓞 E) E r}
      add_mem' := by
        rintro x y ⟨r, hr⟩ ⟨r', hr'⟩
        exact ⟨r + r', by rw [map_add, add_mul, hr, hr', map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_mul]⟩
      smul_mem' := by
        rintro c x ⟨r, hr⟩
        exact ⟨c * r, by rw [smul_eq_mul, map_mul, mul_assoc, hr, map_mul]⟩ }
  by_contra hcon
  have hle : Ideal.comap (algebraMap (𝓞 F) (𝓞 E)) I ≤ v.asIdeal := by
    intro d hd
    obtain ⟨r, hr⟩ := hd
    by_contra hdv
    exact hcon ⟨d, r, hdv, hr⟩
  have := v.isPrime
  obtain ⟨Q, hQ, hQp, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal I hle
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQv]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))
  obtain ⟨r, s, hs, hrs⟩ := xs_intAt ⟨Q, hQp, hQ0⟩ a (h ⟨Q, hQp, hQ0⟩ hQv)
  exact hs (hQ ⟨r, hrs⟩)
end Formalism.L2.Ker
