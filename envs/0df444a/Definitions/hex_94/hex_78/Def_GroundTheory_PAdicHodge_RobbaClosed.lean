-- Prove2me | Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
-- name    : GroundTheory_PAdicHodge_RobbaClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:02:43.209732+00:00
-- url     : https://prove2.me/theorems/94783e9c-e370-4219-a78b-88e3eb2d5ff7
-- title:
--   Robba Closed
-- statement:
--   Definitions and structural lemmas for Robba Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Theorems.hex_4c.hex_38.Thm_GroundTheory_PAdicHodge_Laurent_cmul_ne_zero
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Laurent
variable {a b : ℤ → K} {ρ : ℝ}
def trunc (a : ℤ → K) (s : Set ℤ) : ℤ → K := s.indicator a
theorem norm_trunc_le (s : Set ℤ) (n : ℤ) : ‖trunc a s n‖ ≤ ‖a n‖ := by
  unfold trunc
  by_cases hn : n ∈ s <;> simp [hn]
theorem ConvergesAt.trunc (hρ : 0 < ρ) (h : ConvergesAt a ρ) (s : Set ℤ) :
    ConvergesAt (Laurent.trunc a s) ρ :=
  squeeze_zero (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (norm_trunc_le s n) (by positivity)) h
end Laurent
namespace Laurent
variable {a b : ℤ → K} {ρ : ℝ}
section Limits
def limSeq (x : ℕ → ℤ → K) : ℤ → K := fun n => limUnder atTop fun k => x k n
def UCauchy (x : ℕ → ℤ → K) (ρ : ℝ) : Prop :=
  ∀ ε > 0, ∃ K₀, ∀ j ≥ K₀, ∀ n, ‖x (j + 1) n - x j n‖ * ρ ^ n ≤ ε
variable {x : ℕ → ℤ → K}
end Limits
section Inverse
def domTail (a : ℤ → K) (N : ℤ) : ℤ → K := fun n => if n = 0 then 0 else a (n + N) / a N
def invDom (a : ℤ → K) (N : ℤ) : ℤ → K :=
  cmul (Pi.single (-N) (a N)⁻¹) (geomInv (domTail a N))
end Inverse
end Laurent
namespace AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
instance : Nontrivial (AnnulusRing K I) :=
  ⟨⟨0, 1, fun h => by simpa using congrFun (congrArg AnnulusRing.coeff h) 0⟩⟩
instance : NoZeroDivisors (AnnulusRing K I) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    by_contra hfg
    push_neg at hfg
    have hf : f.coeff ≠ 0 := fun e => hfg.1 (AnnulusRing.ext e)
    have hg : g.coeff ≠ 0 := fun e => hfg.2 (AnnulusRing.ext e)
    exact cmul_ne_zero radius_pos f.conv g.conv hf hg (congrArg AnnulusRing.coeff h)
instance : IsDomain (AnnulusRing K I) := NoZeroDivisors.to_isDomain _
end AnnulusRing
namespace Robba
instance : NoZeroDivisors (Robba K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    by_contra hfg
    push_neg at hfg
    have hf : f.coeff ≠ 0 := fun e => hfg.1 (Robba.ext e)
    have hg : g.coeff ≠ 0 := fun e => hfg.2 (Robba.ext e)
    obtain ⟨r, hr0, hr1, hc⟩ := exists_common f g
    exact cmul_ne_zero hr0 (hc r le_rfl hr1).1 (hc r le_rfl hr1).2 hf hg
      (congrArg Robba.coeff h)
instance : IsDomain (Robba K) := NoZeroDivisors.to_isDomain _
end Robba
end GroundTheory.PAdicHodge


