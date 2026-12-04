-- Prove2me | solution 1 for GlobalTheory.HubX.Check.window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:26.47058+00:00
-- url     : https://prove2.me/submissions/0e2c7374-de04-4b92-993c-06ed0645d9b5

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
import Theorems.hex_34.hex_24.Thm_GlobalTheory_HubX_Check_one_le_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}
variable {L : SizeData₂ D} {HW : HWOf D.loc} {R : KillingConditions.RowK} {X : KillingConditions.HubData D}
namespace GlobalTheory.HubX.Check
theorem _root_.solution (L : SizeData₂ D) (hJ : AdmissibleParameterJ.JumpAbsoluteBound L) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (ρ : D.what₂.Tau) (up : Bool)
    (a : ℤ) (ha : (a : ℚ) ∈ AdmissibleParameterJ.JJ D up j ρ) :
    (-(⌊2 * L.sc.b⌋₊ : ℤ) ≤ a ∧ a + 1 ≤ (⌊2 * L.sc.b⌋₊ : ℤ)) ∧ D.R.t ≤ ⌊2 * L.sc.b⌋₊ := by
  obtain ⟨k1, -, -, k4⟩ := hJ
  have k := abs_le.1 (k1 j h1 h2 ρ up _ ha)
  have ht : (3 : ℝ) ≤ D.R.t := by
    have := D.R.three_m_lt_t
    have := D.R.two_le_m
    exact_mod_cast (by omega : 3 ≤ D.R.t)
  have hb := one_le_b L
  have hS := L.Sc_pos
  have he := L.etaSz_pos
  unfold AdmissibleParameterJ.hJ at k4
  unfold AdmissibleParameterJ.c0 at k
  push_cast at k
  have hc : ((⌊2 * L.sc.b⌋₊ : ℕ) : ℤ) = ⌊2 * L.sc.b⌋ := Int.natCast_floor_eq_floor (by linarith)
  refine ⟨⟨?_, ?_⟩, Nat.le_floor (by linarith)⟩
  · rw [hc, neg_le, Int.le_floor]; push_cast; linarith [k.1]
  · rw [hc, Int.le_floor]; push_cast; linarith [k.2]
end GlobalTheory.HubX.Check
