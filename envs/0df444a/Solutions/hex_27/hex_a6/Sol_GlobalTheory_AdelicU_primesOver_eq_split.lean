-- Prove2me | solution 1 for GlobalTheory.AdelicU.primesOver_eq_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:28:05.035127+00:00
-- url     : https://prove2.me/submissions/01a8b79c-1114-4898-a11e-ab84e298d64c

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Theorems.hex_99.hex_25.Thm_GlobalTheory_AdelicU_splitPrime_comp_ne
import Theorems.hex_8f.hex_6d.Thm_GlobalTheory_AdelicU_ncard_primesOver_le_two
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.AdelicU
theorem _root_.solution (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) :
    v.asIdeal.primesOver (𝓞 E) = {(splitPrime τ).asIdeal, (splitPrime (τ.comp σ)).asIdeal} := by
  haveI := v.isMaximal
  have h1 := ncard_primesOver_le_two h v
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (IsDedekindDomain.primesOver_finite _ _)).symm
  · rintro _ (rfl | rfl) <;> exact ⟨HeightOneSpectrum.isPrime _, inferInstance⟩
  · rwa [Set.ncard_pair fun e => splitPrime_comp_ne h τ (HeightOneSpectrum.ext e.symm)]
end GlobalTheory.AdelicU
