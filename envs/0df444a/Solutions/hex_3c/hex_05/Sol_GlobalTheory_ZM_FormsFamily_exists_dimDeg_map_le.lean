-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.exists_dimDeg_map_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:38:41.362702+00:00
-- url     : https://prove2.me/submissions/2871e374-e5c2-41d0-ad01-a33a32750770

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_bc.hex_82.Thm_GlobalTheory_ZM_FormsFamily_forms_finite
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_ZM_FormsFamily_finrank_quot_add_dimDeg
import Theorems.hex_19.hex_92.Thm_GlobalTheory_ZM_FormsFamily_exists_finrank_le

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
theorem _root_.solution [Finite σ] (I : Ideal (MvPolynomial σ R))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) (e : ℕ) (K : Type) [Field K] (x : R →+* K) :
    ∃ f : R, x f ≠ 0 ∧ ∀ (L : Type) [Field L] (y : R →+* L), y f ≠ 0 →
      dimDeg (I.map (map x)) e ≤ dimDeg (I.map (map y)) e := by
  haveI := forms_finite (R := R) (σ := σ) e
  letI := x.toAlgebra
  obtain ⟨f, hf, h⟩ := exists_finrank_le (R := R) (homogeneousSubmodule σ R e ⧸ formsIn I e) K
  refine ⟨f, hf, fun L _ y hy => ?_⟩
  letI := y.toAlgebra
  have h1 := h L hy
  have h2 := finrank_quot_add_dimDeg K I hI e
  have h3 := finrank_quot_add_dimDeg L I hI e
  change _ + dimDeg (I.map (map x)) e = _ at h2
  change _ + dimDeg (I.map (map y)) e = _ at h3
  omega
end GlobalTheory.ZM.FormsFamily
