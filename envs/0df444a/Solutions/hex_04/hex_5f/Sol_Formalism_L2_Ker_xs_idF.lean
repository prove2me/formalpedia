-- Prove2me | solution 1 for Formalism.L2.Ker.xs_idF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:06:10.796228+00:00
-- url     : https://prove2.me/submissions/afcb8505-aeb4-43ff-afc0-cf35abd6324a

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_03.hex_98.Thm_Formalism_L2_Ker_qu_move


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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) : locId E v (Units.map (algebraMap F E).toMonoidHom k) ∈ (idF F E).range := by
  have h1 : Formalism.L2.G.sgl F v 1 * Formalism.L2.G.sgl F v 1 = Formalism.L2.G.sgl F v 1 := by rw [← Formalism.L2.G.sgl_mul, one_mul]
  have hk : algebraMap F (FiniteAdeleRing (𝓞 F) F) (k : F) * algebraMap F (FiniteAdeleRing (𝓞 F) F) ((k⁻¹ : Fˣ) : F) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  let y : (FiniteAdeleRing (𝓞 F) F)ˣ :=
    { val := algebraMap F (FiniteAdeleRing (𝓞 F) F) (k : F) * Formalism.L2.G.sgl F v 1 + (1 - Formalism.L2.G.sgl F v 1)
      inv := algebraMap F (FiniteAdeleRing (𝓞 F) F) ((k⁻¹ : Fˣ) : F) * Formalism.L2.G.sgl F v 1 + (1 - Formalism.L2.G.sgl F v 1)
      val_inv := by
        linear_combination (algebraMap F (FiniteAdeleRing (𝓞 F) F) (k : F) * algebraMap F (FiniteAdeleRing (𝓞 F) F) ((k⁻¹ : Fˣ) : F)
          - algebraMap F (FiniteAdeleRing (𝓞 F) F) (k : F) - algebraMap F (FiniteAdeleRing (𝓞 F) F) ((k⁻¹ : Fˣ) : F) + 1) * h1 + Formalism.L2.G.sgl F v 1 * hk
      inv_val := by
        linear_combination (algebraMap F (FiniteAdeleRing (𝓞 F) F) (k : F) * algebraMap F (FiniteAdeleRing (𝓞 F) F) ((k⁻¹ : Fˣ) : F)
          - algebraMap F (FiniteAdeleRing (𝓞 F) F) (k : F) - algebraMap F (FiniteAdeleRing (𝓞 F) F) ((k⁻¹ : Fˣ) : F) + 1) * h1 + Formalism.L2.G.sgl F v 1 * hk }
  refine ⟨y, Units.ext ?_⟩
  show (1 : E) ⊗ₜ[F] (algebraMap F (FiniteAdeleRing (𝓞 F) F) (k : F) * Formalism.L2.G.sgl F v 1 + (1 - Formalism.L2.G.sgl F v 1)) =
    (algebraMap F E (k : F)) ⊗ₜ[F] Formalism.L2.G.sgl F v 1 + (1 : E) ⊗ₜ[F] (1 - Formalism.L2.G.sgl F v 1)
  rw [TensorProduct.tmul_add, qu_move]
end Formalism.L2.Ker
