-- Prove2me | solution 1 for GlobalTheory.AdelicU.normFin_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:29:15.678347+00:00
-- url     : https://prove2.me/submissions/e379931c-c71e-4b02-a785-8abd3afcc5f4

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_c7.hex_9d.Thm_GlobalTheory_AdelicU_absFin_mul_le
import Theorems.hex_24.hex_51.Thm_GlobalTheory_AdelicU_absFin_sum_le
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.AdelicU
theorem _root_.solution {m n p : Type} [Fintype m] [Fintype n] [Fintype p] (x : Matrix m n (Fv F v ⊗[F] E))
    (y : Matrix n p (Fv F v ⊗[F] E)) : normFin F v (x * y) ≤ normFin F v x * normFin F v y := (normFin_le_iff F v).2 fun i k => by
  rw [Matrix.mul_apply]
  exact absFin_sum_le F v _ _ fun j _ => (absFin_mul_le F v _ _).trans
    (mul_le_mul' (absFin_le_normFin F v x i j) (absFin_le_normFin F v y j k))
end GlobalTheory.AdelicU
