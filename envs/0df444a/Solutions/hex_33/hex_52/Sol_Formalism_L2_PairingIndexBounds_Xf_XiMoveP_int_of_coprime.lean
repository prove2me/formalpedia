-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.int_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:09.728471+00:00
-- url     : https://prove2.me/submissions/a3428e00-1184-4eb5-945f-42e88cf36441

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {t : ℝ} {s N : ℕ} (hs : Nat.Coprime s p) {k1 k2 : ℤ} (h1 : (s : ℝ) * t = k1)
    (h2 : (p : ℝ) ^ N * t = k2) : ∃ k : ℤ, t = k := by
  have hcop : IsCoprime (s : ℤ) ((p ^ N : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr (hs.pow_right N)
  obtain ⟨u, v, huv⟩ := hcop
  have huvR : (u : ℝ) * s + (v : ℝ) * (p : ℝ) ^ N = 1 := by exact_mod_cast huv
  refine ⟨u * k1 + v * k2, ?_⟩
  calc t = ((u : ℝ) * s + (v : ℝ) * (p : ℝ) ^ N) * t := by rw [huvR, one_mul]
    _ = _ := by push_cast; rw [← h1, ← h2]; ring
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
