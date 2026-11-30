-- Prove2me | solution 1 for HKOT23.BHH.finite_dyadic_gap_amplification
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:24:08.909723+00:00
-- url     : https://prove2.me/submissions/9d4d6d7d-8902-4eaa-9b89-cdd557597fa9

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Mathlib
import Theorems.hex_60.hex_57.Thm_HKOT23_BHH_dyadic_seed_gap_budget
import Theorems.hex_7b.hex_70.Thm_HKOT23_BHH_finite_uniform_gap_amplification
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I R : Type*} [Fintype I] [Nonempty I]
    [NormedRing R] [NormedAlgebra ℝ R]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (T : I → R) (hT : ∀ i, ‖T i‖ ≤ 1) (P : R)
    (hTP : ∀ i, T i*P=P) (hPT : ∀ i, P*T i=P) (hPP : P*P=P)
    (gap : ℝ) (hgap : 0 < gap) (hmodel : ‖(∑ i, w i • T i)-P‖ ≤ 1-gap) :
    let s := ⌈Real.log (4*(Fintype.card I:ℝ)/gap)/Real.log 2⌉₊
    ∃ sample : QAlgorithms.Qubits s → I,
      let F := (1/((2^s:ℕ):ℝ)) • ∑ r : QAlgorithms.Qubits s, T (sample r)
      ‖F-P‖ ≤ 1-gap/2 ∧
      ∀ eps : ℝ, 0 < eps → ∀ n : ℕ,
        Real.log (1/eps) ≤ ((n+1:ℕ):ℝ)*(gap/2) → ‖F^(n+1)-P‖ ≤ eps := by
  classical
  let s := ⌈Real.log (4*(Fintype.card I:ℝ)/gap)/Real.log 2⌉₊
  have hb : 4*(Fintype.card I:ℝ) ≤ ((2^s:ℕ):ℝ)*gap :=
    HKOT23.BHH.dyadic_seed_gap_budget (Fintype.card I) Fintype.card_pos gap hgap
  obtain ⟨sample,hs⟩ := HKOT23.BHH.finite_uniform_gap_amplification w hw hsum T hT P hTP hPT hPP
    gap hgap hmodel (2^s) (by positivity) hb
  have he : (∑ r : QAlgorithms.Qubits s, T (sample (QAlgorithms.bitsEquivFin s r))) =
      ∑ r : Fin (2^s), T (sample r) :=
    (QAlgorithms.bitsEquivFin s).sum_comp (fun r => T (sample r))
  refine ⟨fun r => sample (QAlgorithms.bitsEquivFin s r),?_⟩
  dsimp only [s] at he hs ⊢
  simpa only [he] using hs
