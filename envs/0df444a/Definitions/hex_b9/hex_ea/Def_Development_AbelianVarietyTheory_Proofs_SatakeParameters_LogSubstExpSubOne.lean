-- Prove2me | Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:32:20.656794+00:00
-- url     : https://prove2.me/theorems/b9ea9239-aeb1-4f87-bffa-c5b70ba9d139
-- title:
--   Log Subst Exp Sub One
-- statement:
--   Definitions and structural lemmas for Log Subst Exp Sub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
def intS (A : Subring K) (κ : Type) : Subring (MvPowerSeries κ K) where
  carrier := {F | ∀ n, coeff n F ∈ A}
  mul_mem' := by
    classical
    intro a b ha hb n
    rw [coeff_mul]
    exact A.sum_mem fun x _ => A.mul_mem (ha _) (hb _)
  one_mem' := by
    classical
    intro n
    rw [coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  add_mem' := fun ha hb n => by rw [map_add]; exact A.add_mem (ha n) (hb n)
  zero_mem' := fun n => by rw [map_zero]; exact A.zero_mem
  neg_mem' := fun ha n => by rw [map_neg]; exact A.neg_mem (ha n)
variable {A : Subring K}
def frob (p : ℕ) (hp : p ≠ 0) (σ : K →+* K) (κ : Type) : MvPowerSeries κ K →+* MvPowerSeries κ K :=
  (expand p hp : MvPowerSeries κ K →ₐ[K] MvPowerSeries κ K).toRingHom.comp (map σ)
section Frob
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}
end Frob
end GlobalTheory.SubringSeries


