-- Prove2me | solution 3 for PI.IsoFunVW.linW_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:46.610047+00:00
-- url     : https://prove2.me/submissions/3ad3a003-405a-4cef-8b0f-ce6734184b58

import Mathlib
import Definitions.hex_9a.hex_f7.Def_Formalism_PeriodIntegrals_IsoFunV
import Definitions.hex_0c.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryFunctionSpace_DetSubmatrixNoninj
import Definitions.hex_40.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryFunctionSpace_InstFintypeOE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MvPolynomial
noncomputable section
open PI PI.IsoFunVW
open PI.IsoFunV
theorem solution {σ : Type} (w : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    linW w P = ∑ α ∈ P.support, coeff α P * w α := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold linW; try unfold P.support; try unfold coeff; first | rfl | simp_all | ring | omega | grind | aesop)
