-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HCRep.omegaOp_comm_liB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:09.488134+00:00
-- url     : https://prove2.me/submissions/66fff731-dfb8-4aa0-b550-3b71b4c1d865

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
import Theorems.hex_c5.hex_5d.Thm_GlobalTheory_CompanionTheory_HCRep_smL_injective
import Theorems.hex_ee.hex_37.Thm_GlobalTheory_CompanionTheory_HCRep_smL_liB
import Theorems.hex_22.hex_bb.Thm_GlobalTheory_CompanionTheory_HCRep_smL_omegaOp
import Theorems.hex_c3.hex_b2.Thm_GroundTheory_Automorphic_AutomorphicForm_archTraceForm_lie
import Theorems.hex_0b.hex_63.Thm_GroundTheory_Automorphic_AutomorphicForm_archTraceForm_symm
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_cb.Thm_GroundTheory_Automorphic_casimir_mem_center
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCRep
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.HCRep
theorem _root_.solution {d : ℕ} (b : Module.Basis (Fin d) ℝ (isExpLieAlgebra E a).lieSubalgebra) (ε : Fin d → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (horth : ∀ i j, archTraceForm E a (b i) (b j) = if i = j then ε i else 0)
    (X : (isExpLieAlgebra E a).lieSubalgebra) :
    omegaOp b ε * liB X = liB X * omegaOp b ε := by
  have hε2 : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with e | e <;> rw [e] <;> norm_num
  have hz : casimir b ε ∈ (isExpLieAlgebra E a).centerU :=
    casimir_mem_center hε2 horth archTraceForm_symm archTraceForm_lie
  have hc := Subalgebra.mem_center_iff.1 hz (UniversalEnvelopingAlgebra.ι ℝ X)
  refine LinearMap.ext fun ψ => smL_injective ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, smL_omegaOp, smL_liB, smL_liB, smL_omegaOp,
    ← Module.End.mul_apply, ← map_mul, ← hc, map_mul, Module.End.mul_apply]
end GlobalTheory.CompanionTheory.HCRep
