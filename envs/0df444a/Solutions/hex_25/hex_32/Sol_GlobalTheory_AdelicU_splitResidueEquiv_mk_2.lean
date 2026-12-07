-- Prove2me | solution 2 for GlobalTheory.AdelicU.splitResidueEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:18.865491+00:00
-- url     : https://prove2.me/submissions/8fdf475d-684d-4f1c-bcac-0cc38ffeda21

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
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
theorem solution (τ : E →ₐ[F] Fv F v) (x : 𝓞 E) :
    splitResidueEquiv τ (Ideal.Quotient.mk _ x) = IsLocalRing.residue _ (splitInt τ x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
