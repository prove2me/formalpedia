-- Prove2me | solution 1 for GlobalTheory.Harm.partOf_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:36:53.722096+00:00
-- url     : https://prove2.me/submissions/667343eb-7889-49aa-b72c-b3d9754058ae

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    partOf c i = c i + if h : i.val + 1 < m then partOf c ⟨i.val + 1, h⟩ else 0 := by
  rw [partOf, ← Finset.Ioi_insert, Finset.sum_insert (by simp)]
  congr 1
  split_ifs with h
  · rw [partOf]; congr 1; ext j
    rw [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def]; exact Iff.rfl
  · rw [Finset.sum_eq_zero]; intro j hj
    have := j.isLt; rw [Finset.mem_Ioi, Fin.lt_def] at hj; omega
end GlobalTheory.Harm
