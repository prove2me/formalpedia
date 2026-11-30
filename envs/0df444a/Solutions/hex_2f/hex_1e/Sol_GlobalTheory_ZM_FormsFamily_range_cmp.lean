-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.range_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:29:31.068016+00:00
-- url     : https://prove2.me/submissions/68c43ebe-008c-4cfd-8aa9-b4e9d9150706

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_21.hex_23.Thm_GlobalTheory_ZM_FormsFamily_map_cmp_formsIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution (B : Type) [CommRing B] [Algebra R B] (e : ℕ) :
    LinearMap.range (cmp (R := R) (σ := σ) B e) = homogeneousSubmodule σ B e := by
  have h := map_cmp_formsIn B (⊤ : Ideal (MvPolynomial σ R)) (fun _ _ _ => trivial) e
  rw [Ideal.map_top] at h
  simpa [formsIn] using h
end GlobalTheory.ZM.FormsFamily
