-- Prove2me | Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
-- name    : CVQKD_Security_FiniteKeys
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:42.654868+00:00
-- url     : https://prove2.me/theorems/44875cc1-30f9-58d4-b5dd-1dd500c3dde4
-- title:
--   CVQKD definitions for Security / FiniteKeys
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Security.FiniteKeys` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual finite classical key blocks with arbitrary retained quantum data. The copying operation is only an ideal comparison, never Alice's implementation. The norm is the existing unhalved Hermitian trace norm. Specifically, it provides `bobMarginal`, `copyKey`, `copyKey_distance`, `copyKey_norm`, `copyKey_sub`, `correlatedIdeal`, `correlatedIdeal_apply`, `keyDefect_eq_distance`, `mismatchMass`, `offColumn`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the composable trace-distance security definitions and flagged real/ideal output states layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Security.FiniteKeys` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/FiniteKeys.lean#L15-L154

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

/-! Actual finite classical key blocks with arbitrary retained quantum data.
The copying operation is only an ideal comparison, never Alice's implementation.
The norm is the existing unhalved Hermitian trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {K E : Type*} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Discard Alice's classical key and retain Bob's key and the complete Q block. -/
def bobMarginal (ρ : K × K → HermitianTC E) (b : K) : HermitianTC E :=
  ∑ a, ρ (a,b)

/-- Proof-only copying of Bob's classical key into Alice's register. -/
def copyKey (ω : K → HermitianTC E) (ab : K × K) : HermitianTC E :=
  if ab.1 = ab.2 then ω ab.2 else 0

/-- The actual subnormalised probability mass of unequal final keys. -/
def mismatchMass (ρ : K × K → HermitianTC E) : ℝ :=
  ∑ b, ∑ a, if a = b then 0 else realTrace (ρ (a,b))

/-- A perfectly correlated uniform key pair with the ACTUAL retained marginal. -/
def correlatedIdeal (ρ : K × K → HermitianTC E) : K × K → HermitianTC E :=
  copyKey (uniformKey (bobMarginal ρ))

def offColumn (ρ : K × K → HermitianTC E) (b : K) : HermitianTC E :=
  ∑ a, if a = b then 0 else ρ (a,b)

theorem offColumn_trace (ρ : K × K → HermitianTC E) (b : K) :
    realTrace (offColumn ρ b) = ∑ a, if a = b then 0 else realTrace (ρ (a,b)) := by
  simp only [offColumn, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

omit [Fintype K] [CompleteSpace E] in
theorem copyKey_sub (ω σ : K → HermitianTC E) :
    copyKey (fun b => ω b - σ b) = fun ab => copyKey ω ab - copyKey σ ab := by
  funext ab
  simp only [copyKey]
  split_ifs <;> simp

/-- Copying preserves the exact norm, for arbitrary Hermitian differences. -/
theorem copyKey_norm (ω : K → HermitianTC E) :
    ‖diagonalAssembly (copyKey ω)‖ = ‖diagonalAssembly ω‖ := by
  rw [diagonalAssembly_norm, diagonalAssembly_norm, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [copyKey, apply_ite norm, norm_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem copyKey_distance (ω σ : K → HermitianTC E) :
    ‖diagonalAssembly (copyKey ω) - diagonalAssembly (copyKey σ)‖ =
      ‖diagonalAssembly ω - diagonalAssembly σ‖ := by
  rw [← diagonalAssembly_sub, ← copyKey_sub, copyKey_norm, diagonalAssembly_sub]

omit [DecidableEq K] in
/-- Bob's existing key-defect convention is exactly a half trace distance. -/
theorem keyDefect_eq_distance (ω : K → HermitianTC E) :
    keyDefect ω = (1 / 2 : ℝ) *
      ‖diagonalAssembly ω - diagonalAssembly (uniformKey ω)‖ := by
  rw [← diagonalAssembly_sub, diagonalAssembly_norm]
  rfl

/-- The ideal pair is correlated uniform, and Q is the actual total marginal. -/
theorem correlatedIdeal_apply (ρ : K × K → HermitianTC E) (a b : K) :
    correlatedIdeal ρ (a,b) =
      if a = b then (Fintype.card K : ℝ)⁻¹ • ∑ ab, ρ ab else 0 := by
  simp only [correlatedIdeal, copyKey, uniformKey, bobMarginal, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

section Abort
variable {A J : Type*} [Fintype A] [Fintype J]

/-- The sum register is the explicit abort/accept flag. Abort blocks may
retain arbitrary actual transcript/Eve states and have no key values. -/
def withAbort (abort : A → HermitianTC E) (accepted : J → HermitianTC E) :
    HermitianTC (Blocks (A ⊕ J) E) :=
  diagonalAssembly (Sum.elim abort accepted)

/-- Identical actual abort blocks cancel exactly, without conditioning on pass. -/
theorem withAbort_distance (abort : A → HermitianTC E)
    (accepted ideal : J → HermitianTC E) :
    ‖withAbort abort accepted - withAbort abort ideal‖ =
      ‖diagonalAssembly accepted - diagonalAssembly ideal‖ := by
  simp only [withAbort, ← diagonalAssembly_sub, diagonalAssembly_norm,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_self, norm_zero,
    Finset.sum_const_zero, zero_add]

end Abort
end CVQKD.Security


