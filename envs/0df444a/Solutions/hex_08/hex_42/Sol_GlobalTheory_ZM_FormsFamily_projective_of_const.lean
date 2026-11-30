-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.projective_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:38:46.030322+00:00
-- url     : https://prove2.me/submissions/038f66cc-88d5-4f23-aeec-6408f74ce2d7

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_bc.hex_82.Thm_GlobalTheory_ZM_FormsFamily_forms_finite
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_ZM_FormsFamily_finrank_quot_add_dimDeg
import Theorems.hex_04.hex_cc.Thm_GlobalTheory_projective_of_finite_of_isLocallyConstant_finrank_fiber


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
theorem _root_.solution [IsReduced R] [Finite σ] (I : Ideal (MvPolynomial σ R))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) (e : ℕ) (ρ : ℚ)
    (h : ∀ (K : Type) [Field K] (x : R →+* K), (dimDeg (I.map (map x)) e : ℚ) = ρ) :
    Module.Projective R (homogeneousSubmodule σ R e ⧸ formsIn I e) := by
  haveI := forms_finite (R := R) (σ := σ) e
  refine projective_of_finite_of_isLocallyConstant_finrank_fiber
    (IsLocallyConstant.of_constant _ fun q q' => ?_)
  have h1 := finrank_quot_add_dimDeg q.asIdeal.ResidueField I hI e
  have h2 := finrank_quot_add_dimDeg q'.asIdeal.ResidueField I hI e
  have h3 := Nat.cast_injective (R := ℚ) ((h _ (algebraMap R q.asIdeal.ResidueField)).trans
    (h _ (algebraMap R q'.asIdeal.ResidueField)).symm)
  omega
end GlobalTheory.ZM.FormsFamily
