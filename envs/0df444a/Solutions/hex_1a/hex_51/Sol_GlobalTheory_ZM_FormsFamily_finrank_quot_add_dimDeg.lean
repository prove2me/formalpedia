-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.finrank_quot_add_dimDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:26:01.347448+00:00
-- url     : https://prove2.me/submissions/d507ba31-47cf-4752-a508-f1933c3994a5

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_1e.hex_c9.Thm_GlobalTheory_ZM_FormsFamily_cmp_injective
import Theorems.hex_21.hex_23.Thm_GlobalTheory_ZM_FormsFamily_map_cmp_formsIn
import Theorems.hex_bc.hex_82.Thm_GlobalTheory_ZM_FormsFamily_forms_finite
import Theorems.hex_ae.hex_b1.Thm_GlobalTheory_ZM_FormsFamily_finrank_tensor_forms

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
theorem _root_.solution [Finite σ] (K : Type) [Field K] [Algebra R K] (I : Ideal (MvPolynomial σ R))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) (e : ℕ) :
    finrank K (K ⊗[R] (homogeneousSubmodule σ R e ⧸ formsIn I e)) + dimDeg (I.map (map (algebraMap R K))) e =
      Nat.card {m : σ →₀ ℕ | m.degree = e} := by
  haveI := forms_finite (R := R) (σ := σ) e
  rw [(baseChangeQuotEquiv K _).finrank_eq, dimDeg, ← map_cmp_formsIn K I hI e,
    ← (Submodule.equivMapOfInjective _ (cmp_injective K e) _).finrank_eq, Submodule.finrank_quotient_add_finrank,
    finrank_tensor_forms]
end GlobalTheory.ZM.FormsFamily
