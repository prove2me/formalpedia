-- Prove2me | solution 1 for GlobalTheory.TorFin.RightTr.lineOf_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:30:24.671918+00:00
-- url     : https://prove2.me/submissions/7c2030ba-dc9f-40be-98c3-bdc55305309f

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
theorem solution (hs : IsMulOn J s) (Z : Matrix (Fin n) (Fin n) ℂ) : lineOf s Z 0 = 1 := by
  have h1 : IsUni J 1 := by simp [IsUni]
  have := hs 1 1 h1 h1
  rw [mul_one] at this
  rw [lineOf, zero_smul, NormedSpace.exp_zero]
  exact left_eq_mul.1 this
