-- Prove2me | solution 1 for Formalism.L2.Ker.redMQ_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:06:53.132109+00:00
-- url     : https://prove2.me/submissions/6bdd97c4-2c73-4afc-b8a2-3072961ed48c

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_31.hex_ce.Thm_Formalism_L2_Ker_redV_map
import Theorems.hex_a6.hex_1b.Thm_Formalism_L2_Ker_redMQ_of
import Theorems.hex_eb.hex_86.Thm_Formalism_L2_Ker_glint_int
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_a0.hex_1b.Thm_Formalism_L2_Ker_map_stdAt3
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Ker
theorem _root_.solution {a b : ℕ} {f : Sp E a ≃ₗ[E] Sp E a} (hf : f ∈ GLint E a P) (g : Sp E b ≃ₗ[E] Sp E b)
    (A : Matrix (Fin b) (Fin b) (𝓞 E ⧸ P.asIdeal))
    (hA : ∀ v ∈ stdAt E b P, redV P (g v) = A.mulVec (redV P v))
    (y : HomE E a b) (hy : ∀ s l, IntAt P (y (Pi.single s 1) l)) :
    redMQ P (g.toLinearMap ∘ₗ y ∘ₗ f.toLinearMap) = A * redMQ P y * redMQ P f.toLinearMap := by
  refine redMQ_of P _ _ fun v hv => ?_
  have h1 : f v ∈ stdAt E a P := (hf v).2 hv
  have h2 : y (f v) ∈ stdAt E b P := map_stdAt3 P y hy h1
  show redV P (g (y (f v))) = _
  rw [hA _ h2, redV_map P y hy h1]
  have h3 : redV P (f v) = (redMQ P f.toLinearMap).mulVec (redV P v) := redV_map P f.toLinearMap (glint_int P hf) hv
  rw [h3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end Formalism.L2.Ker
