-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.smulS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:29.701879+00:00
-- url     : https://prove2.me/submissions/0c83d16a-ed91-46ed-b9ce-4f0c25e941bc

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_5e.hex_48.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_smulS_eq_sum
import Theorems.hex_11.hex_d2.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_LB_smulS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution {m : ℤ} {f : ℤ → V} (hf : LB m f) (g h : PowerSeries LL) :
    smulS (g * h) f = smulS g (smulS h f) := by
  funext k
  obtain ⟨N, hN⟩ : ∃ N : ℕ, k - m < N := ⟨(k - m).toNat + 1, by omega⟩
  rw [smulS_eq_sum hf _ k N hN, smulS_eq_sum ((LB_smulS hf) h) _ k N hN]
  have h1 : ∀ n : ℕ, PowerSeries.coeff n (g * h) • f (k - n) =
      ∑ a ∈ Finset.Ico 0 (n + 1), (PowerSeries.coeff a g * PowerSeries.coeff (n - a) h) • f (k - n) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_smul,
      Finset.range_eq_Ico]
  simp_rw [h1]
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_Ico_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haN : a < N := (Finset.mem_Ico.mp ha).2
  rw [smulS_eq_sum hf h (k - a) (N - a) (by push_cast [haN.le]; omega),
    Finset.sum_Ico_eq_sum_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul, Nat.add_sub_cancel_left, Nat.cast_add, sub_add_eq_sub_sub]
end Formalism.MainNotions.N.Ln34.CrystallineExponents
