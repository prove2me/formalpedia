-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.coeff_killV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:12.502699+00:00
-- url     : https://prove2.me/submissions/7aa93b28-32f5-4487-bed1-404cdf59d7dc

import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_df.hex_df.Def_Formalism_FrobeniusBaseCase_BaseCaseFalseGeneral
import Definitions.hex_ea.hex_fe.Def_Formalism_LocalToGlobal_CharacterGerms_LemmaMLin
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
open Classical
open MvPowerSeries
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.BaseCaseIdentities (OrdGE NoConst)
variable {C : Type*} [Field C] {σ τ : Type*}
theorem solution (P : σ → Prop) (F : MvPowerSeries σ C) (μ : σ →₀ ℕ) :
    coeff μ (killV P F) = if ∀ w ∈ μ.support, P w then coeff μ F else 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold killV; try unfold support; first | rfl | omega | ring | norm_num | simp_all | grind)
