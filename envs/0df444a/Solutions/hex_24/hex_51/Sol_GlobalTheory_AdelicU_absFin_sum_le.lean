-- Prove2me | solution 1 for GlobalTheory.AdelicU.absFin_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:14:34.786888+00:00
-- url     : https://prove2.me/submissions/12e66578-4ddf-4d57-9987-0ad682eb7cab

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_AdelicU_absFin_add_le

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
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → Fv F v ⊗[F] E) {c : ℝ≥0}
    (h : ∀ i ∈ s, absFin F v (f i) ≤ c) : absFin F v (∑ i ∈ s, f i) ≤ c := Finset.sum_induction f (fun z => absFin F v z ≤ c)
  (fun a b ha hb => (absFin_add_le F v a b).trans (max_le ha hb)) (by rw [absFin_zero]; exact zero_le) h
end GlobalTheory.AdelicU
