-- Prove2me | solution 1 for Formalism.L2.Ker.qu_eps_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:25.332561+00:00
-- url     : https://prove2.me/submissions/bc34115a-e7ee-444f-886f-60fe1123edb0

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_e9.hex_ca.Thm_Formalism_L2_Ker_qu_tow
import Theorems.hex_03.hex_98.Thm_Formalism_L2_Ker_qu_move
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ce.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_val_R


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.UG Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 E)) (a : 𝓞 F) (haI : algebraMap (𝓞 F) (𝓞 E) a ∈ I) (hav : a ∉ v.asIdeal) :
    quE E v ∈ I.map (toRInt F E) := by
  have hval : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) = 1 := by
    rw [AdeleIntA.val_R, intValuation_eq_one_iff_mem_primeCompl]
    exact Ideal.mem_primeCompl_iff.mpr hav
  have ha0 : algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) ≠ 0 := by
    intro h; rw [h, map_zero] at hval; exact zero_ne_one hval
  have hc : (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a))⁻¹ ∈ v.adicCompletionIntegers F := by
    rw [mem_adicCompletionIntegers, map_inv₀, hval, inv_one]
  have e : quE E v = toRInt F E (algebraMap (𝓞 F) (𝓞 E) a) *
      ⟨(1 : E) ⊗ₜ[F] Formalism.L2.G.sgl F v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a))⁻¹, qu_right _ (qu_sgl_int v _ hc)⟩ := by
    apply Subtype.ext
    show (1 : E) ⊗ₜ[F] Formalism.L2.G.sgl F v 1 = ((algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) a)) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) *
      ((1 : E) ⊗ₜ[F] Formalism.L2.G.sgl F v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a))⁻¹)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, qu_tow, qu_move, ← Algebra.smul_def, ← map_smul, Algebra.smul_def,
      mul_inv_cancel₀ ha0]
  rw [e]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ haI)
end Formalism.L2.Ker
