-- Prove2me | solution 1 for Formalism.L2.Col.Wts.lamTrue_new
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:18.731644+00:00
-- url     : https://prove2.me/submissions/b7038f0e-a083-4f4e-9f64-4e11ad39ab59

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_34.hex_f4.Thm_Formalism_L2_Col_Wts_lamN_eq
import Theorems.hex_0f.hex_ed.Thm_Formalism_L2_Col_Wts_lamTrue_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
namespace Formalism.L2.Col.Wts
theorem _root_.solution (u : Word) {j : ℕ} (hj : j < R.m) (τ : X.Tau) (i : Fin (R.N (j + 1))) (h : ¬ i.1 < R.N j) :
    ((W.lamTrue u (j + 1) τ).w i : ℚ) = -sExp R ((W.hc u τ).e ⟨j, hj⟩) (j + 1) := by
  have hk : ¬ i.1 < R.k := by
    have h1 : R.k + j * (R.t + 1) ≤ i.1 := Nat.le_of_not_lt h
    omega
  have hblk : (i.1 - R.k) / (R.t + 1) = j := by
    have h1 : R.k + j * (R.t + 1) ≤ i.1 := Nat.le_of_not_lt h
    have h2 : i.1 < R.k + (j + 1) * (R.t + 1) := i.2
    exact Nat.div_eq_of_lt_le (by omega) (show i.1 - R.k < (j + 1) * (R.t + 1) by omega)
  have hj1 : j + 1 ≤ R.m := by omega
  rw [lamTrue_eq W u (j + 1) τ i, lamN_eq W u hj1 τ i, dif_neg hk]
  have e : (⟨(i.1 - R.k) / (R.t + 1), R.blk_lt hj1 i hk⟩ : Fin R.m) = ⟨j, hj⟩ := Fin.ext hblk
  rw [e, hblk]
  have hN0 : ((R.N (j + 1 - 1) : ℕ) : ℚ) = R.k + j * (R.t + 1) := by
    rw [Nat.add_sub_cancel]; unfold Ranks.N; push_cast; ring
  unfold wG sExp
  rw [hN0]
  push_cast
  ring
end Formalism.L2.Col.Wts
