-- Prove2me | Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:13:13.567946+00:00
-- url     : https://prove2.me/theorems/c2b1a103-c0e3-4b41-9b66-2fb5e59577f4
-- title:
--   Exists Formal Group Add
-- statement:
--   Definitions and structural lemmas for Exists Formal Group Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MomOne.ChordLaw
section Algebra
variable {A B : Type} [CommRing A] [CommRing B]
def eqn (W : WeierstrassCurve A) (u w : A) : A :=
  u ^ 3 + W.a₁ * u * w + W.a₂ * u ^ 2 * w + W.a₃ * w ^ 2 + W.a₄ * u * w ^ 2 + W.a₆ * w ^ 3 - w
def fu (W : WeierstrassCurve A) (u w : A) : A :=
  1 - W.a₁ * u - W.a₂ * u ^ 2 - 2 * W.a₃ * w - 2 * W.a₄ * u * w - 3 * W.a₆ * w ^ 2
def fw (W : WeierstrassCurve A) (u w : A) : A :=
  3 * u ^ 2 + W.a₁ * w + 2 * W.a₂ * u * w + W.a₄ * w ^ 2
def k3 (W : WeierstrassCurve A) (l : A) : A := 1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3
def k2 (W : WeierstrassCurve A) (l n : A) : A :=
  W.a₁ * l + W.a₂ * n + W.a₃ * l ^ 2 + 2 * W.a₄ * l * n + 3 * W.a₆ * l ^ 2 * n
variable {R : Type} [CommRing R] [Algebra R A]
def Const (D : Derivation R A A) (W : WeierstrassCurve A) : Prop :=
  D W.a₁ = 0 ∧ D W.a₂ = 0 ∧ D W.a₃ = 0 ∧ D W.a₄ = 0 ∧ D W.a₆ = 0
end Algebra
section Series
open MvPowerSeries
variable {R : Type} [CommRing R] {σ : Type}
abbrev up (σ : Type) (W : WeierstrassCurve R) : WeierstrassCurve (MvPowerSeries σ R) :=
  W.map (C : R →+* MvPowerSeries σ R)
end Series
section Log
open MvPowerSeries
variable {k : Type} [CommRing k] {σ τ : Type}
end Log
section Main
open MvPowerSeries
end Main
section Model
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
def anRing : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha
def anConst : ℂ →+* anRing where
  toFun c := ⟨fun _ => c, analyticAt_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
variable {q : ℕ} [Fact q.Prime]
def tayHom (ι : ℂ ≃+* ℂ_[q]) : anRing →+* ℂ_[q]⟦X⟧ where
  toFun f := hat ι X f
  map_one' := by
    exact ((TaylorRead.hat_laws q ι X constantCoeff_X).2.1 1).trans (by simp)
  map_mul' a b := ((TaylorRead.hat_laws q ι X constantCoeff_X).1 a b a.2 b.2).2.1
  map_zero' := by
    exact ((TaylorRead.hat_laws q ι X constantCoeff_X).2.1 0).trans (by simp)
  map_add' a b := ((TaylorRead.hat_laws q ι X constantCoeff_X).1 a b a.2 b.2).1
end Model
end GlobalTheory.MomOne.ChordLaw


