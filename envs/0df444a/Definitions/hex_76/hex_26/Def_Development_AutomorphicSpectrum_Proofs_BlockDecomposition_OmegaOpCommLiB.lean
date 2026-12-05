-- Prove2me | Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:51:50.752418+00:00
-- url     : https://prove2.me/theorems/762633c9-c89f-5b57-b6c6-5af91fb6d4a7
-- title:
--   Omega Op Comm Li B
-- statement:
--   Definitions and structural lemmas for Omega Op Comm Li B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OmegaOpCommLiB.lean

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Theorems.hex_85.hex_1f.Thm_GlobalTheory_CompanionTheory_ArchSmooth_sm_mem_archSmooth
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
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
namespace GlobalTheory.CompanionTheory.HCRep
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def smL (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) :
    Sm E a →ₗ[ℂ] AutomorphicForm.archSmooth E a where
  toFun φ := ⟨φ.1, sm_mem_archSmooth E a φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def liB (X : (isExpLieAlgebra E a).lieSubalgebra) : Module.End ℂ (Sm E a) :=
  lie E a (mMap E a (X : ArchMatrix E a))
def lapOp {d : ℕ} (b : Fin d → (isExpLieAlgebra E a).lieSubalgebra) : Module.End ℂ (Sm E a) :=
  ∑ i, liB (b i) * liB (b i)
def omegaOp {d : ℕ} (b : Fin d → (isExpLieAlgebra E a).lieSubalgebra) (ε : Fin d → ℝ) :
    Module.End ℂ (Sm E a) :=
  ∑ i, (ε i : ℂ) • (liB (b i) * liB (b i))
end GlobalTheory.CompanionTheory.HCRep
end


