-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_Ex1GL_inv_mem_of_notMem_c116b70a2325
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:25:57.321197+00:00
-- url     : https://prove2.me/submissions/26b38cfd-f56f-41ef-9581-7eb920bc086f

import Mathlib
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Module Matrix NumberField IsDedekindDomain TensorProduct GroundTheory.Automorphic
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Theta.Ex1GL
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] (v : HeightOneSpectrum (𝓞 F))
namespace GroundTheory.Heights₂.Theta.Ex1GL
theorem _root_.solution {c : 𝓞 F} (hc : c ∉ v.asIdeal) :
    (algebraMap F (v.adicCompletion F) (c : F))⁻¹ ∈ v.adicCompletionIntegers F := by
  have hv : Valued.v (algebraMap F (v.adicCompletion F) (c : F)) = v.valuation F (c : F) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (c : F)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv,
    show (c : F) = algebraMap (𝓞 F) F c from rfl, HeightOneSpectrum.valuation_of_algebraMap,
    (HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl v c).2 hc, inv_one]
end GroundTheory.Heights₂.Theta.Ex1GL
