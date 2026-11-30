-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.inclR_mem_intLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:58:02.681139+00:00
-- url     : https://prove2.me/submissions/87a87def-da32-4156-b2d4-5680fb9a4939

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {e : E} (h : e ∈ (algebraMap (𝓞 E) E).range) :
    inclR (Fv F v) e ∈ intLoc F E v := by
  obtain ⟨r, rfl⟩ := h
  exact tmul_mem_intLoc (one_mem _) r
end GlobalTheory.AdelicU.SelfDual
