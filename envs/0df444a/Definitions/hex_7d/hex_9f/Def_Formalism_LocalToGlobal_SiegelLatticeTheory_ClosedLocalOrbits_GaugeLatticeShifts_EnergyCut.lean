-- Prove2me | Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:13:24.242197+00:00
-- url     : https://prove2.me/theorems/7d9f7d04-db5d-5e2e-bf40-4f5f2663daed
-- title:
--   Energy Cut
-- statement:
--   Definitions and structural lemmas for Energy Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyCut.lean

import Mathlib
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
namespace Formalism.L2.SG.RealObj.EnergyCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
def GoodV (u u' : D.what₂.Word) : Set (Fin (D.R.rS + 1) → ℂ) :=
  {cv | (∀ l, cv l ≠ 0) ∧ 0 < Gv (Tw (D := D) u) (Tw (D := D) u') (Matrix.diagonal cv)}
def wtV (u u' : D.what₂.Word) (cv : Fin (D.R.rS + 1) → ℂ) : ℝ :=
  Gv (Tw (D := D) u) (Tw (D := D) u') (Matrix.diagonal cv) ^ (D.R.k - 1) * JacV (Matrix.diagonal cv)
def dcV : Measure (Fin (D.R.rS + 1) → ℂ) := Measure.pi fun _ => (2 : ℝ≥0∞) • (volume : Measure ℂ)
def JvX (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F) (g : Formalism.REAL.UJ (X.B.I.ε v)) :
    X.Vloc u' v →L[ℂ] X.Vloc u v :=
  haveI := FiniteDimensional.complete ℂ (X.Vloc u v)
  Jv (Formalism.REAL.muG (X.B.I.ε v)) (X.Wloc u v) (X.Wloc u' v) g
def LocEnergy (u u' : D.what₂.Word) (sc : ℝ) : Prop :=
  ∃ (Cv a a' : InfinitePlace X.B.I.F → ℝ) (L : InfinitePlace X.B.I.F → (Fin (D.R.rS + 1) → ℂ) → ℝ),
    (∀ v, 0 ≤ Cv v ∧ 0 ≤ a v ∧ 0 ≤ a' v ∧ Measurable (L v) ∧ ∀ cv, 0 ≤ L v cv) ∧
    DisintegrationConstant X u u' sc = ∏ v, Cv v ∧ (∏ v, a v * a' v) ≤ 1 ∧
    (∀ c ∈ Good X u u', ∀ v, hs2 (JvX X u u' v ((hOf X u u' sc c) v)) = L v (c v)) ∧
    ∀ v, ∫⁻ cv in GoodV u u', ENNReal.ofReal (Cv v * wtV u u' cv * L v cv) ∂(dcV (D := D)) ≤
      ENNReal.ofReal (a v * a' v / X.dv v)
def StepLocEnergy : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (sc : ℝ), 0 < sc →
    DisintegrationConstantPositive X u u' sc → CoordOK X u u' sc → (∀ v, 0 < X.dv v) ∧ LocEnergy X u u' sc
end Formalism.L2.SG.RealObj.EnergyCut


