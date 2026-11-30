-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.finrank_range_ev_add_dimDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:51:34.58326+00:00
-- url     : https://prove2.me/submissions/acc56b22-c3fd-4bde-a8e9-c3b26dc96fc9

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_1e.hex_c9.Thm_GlobalTheory_ZM_FormsFamily_cmp_injective
import Theorems.hex_bc.hex_82.Thm_GlobalTheory_ZM_FormsFamily_forms_finite
import Theorems.hex_ae.hex_b1.Thm_GlobalTheory_ZM_FormsFamily_finrank_tensor_forms
import Theorems.hex_c2.hex_a5.Thm_GlobalTheory_ZM_FormsFamily_map_cmp_ker_ev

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
theorem _root_.solution [Finite σ] [Finite Hh] (K : Type) [Field K] [Algebra R K] (d : ℕ)
    (p : Hh → σ → R) :
    finrank K (LinearMap.range ((ev d p).baseChange K)) + dimDeg (vanIdeal d fun h i => algebraMap R K (p h i)) d =
      Nat.card {m : σ →₀ ℕ | m.degree = d} := by
  haveI := forms_finite (R := R) (σ := σ) d
  rw [dimDeg, ← map_cmp_ker_ev K d p,
    ← (Submodule.equivMapOfInjective _ (cmp_injective K d) _).finrank_eq,
    LinearMap.finrank_range_add_finrank_ker, finrank_tensor_forms]
end GlobalTheory.ZM.FormsFamily
