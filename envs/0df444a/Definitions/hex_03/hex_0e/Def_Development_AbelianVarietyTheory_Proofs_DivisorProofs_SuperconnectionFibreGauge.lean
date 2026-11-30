-- Prove2me | Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:59.231306+00:00
-- url     : https://prove2.me/theorems/030e2c9b-4602-4acb-8ac5-ab3345ee1d1b
-- title:
--   Superconnection Fibre Gauge
-- statement:
--   Definitions and structural lemmas for Superconnection Fibre Gauge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionFibreGauge.lean

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
namespace GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
section Abstract
variable {V K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype K] {m : ℕ}
def foOp (c : K → V → ℂ) (ε : K → Ext m →L[ℂ] Ext m) (v : K → V → V) (Z : V → Ext m →L[ℂ] Ext m)
    (t : V → Ext m) (P : V) : Ext m :=
  ∑ k, c k P • ε k (fderiv ℝ t P (v k P)) + Z P (t P)
def foComm (c : K → V → ℂ) (ε : K → Ext m →L[ℂ] Ext m) (v : K → V → V) (ρ : V → ℂ) (P : V)
    (w : Ext m) : Ext m :=
  ∑ k, (c k P * fderiv ℝ ρ P (v k P)) • ε k w
end Abstract
abbrev Idx (n g : ℕ) : Type := (Fin n × Bool × Bool) ⊕ ((Fin g × Bool) ⊕ (Fin g × Fin g × Bool))
def half (d r : Bool) : ℂ := if r then (if d then Complex.I / 2 else -(Complex.I / 2)) else 1 / 2
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
def scC (n : ℕ) (τ : E → Matrix (Fin g) (Fin g) ℂ) (u : ℝ) : Idx n g → Pt E g → ℂ
  | .inl (_, d, r) => fun _ => half d r
  | .inr (.inl (_, r)) => fun _ => (Real.sqrt u : ℂ) * half true r
  | .inr (.inr (a, c, r)) => fun P => -((Real.sqrt u : ℂ) * (2 * imPart τ P.1 a c)) * half false r
def scE (n g : ℕ) : Idx n g → Ext (n + n + g) →L[ℂ] Ext (n + n + g)
  | .inl (i, d, _) => wedgeL (if d then dtb g i else dt g i)
  | .inr (.inl (a, _)) => wedgeL (dzb n a)
  | .inr (.inr (_, c, _)) => contrL (dzb n c)
def scV (τ : E → Matrix (Fin g) (Fin g) ℂ) (β : Fin n → E) : Idx n g → Pt E g → Pt E g
  | .inl (i, _, r) => fun P => if r then Complex.I • hor τ P (β i) else hor τ P (β i)
  | .inr (.inl (a, r)) => fun _ => if r then Complex.I • vert E a else vert E a
  | .inr (.inr (a, _, r)) => fun _ => if r then Complex.I • vert E a else vert E a
def connFormL (τ : E → Matrix (Fin g) (Fin g) ℂ) (b v : E) :
    Ext (n + n + g) →L[ℂ] Ext (n + n + g) :=
  ∑ a, ∑ c, ((Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b v) * (imPart τ b)⁻¹) a c •
    (wedgeL (dzb n c)).comp (contrL (dzb n a))
def scZ (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (P : Pt E g) :
    Ext (n + n + g) →L[ℂ] Ext (n + n + g) :=
  ∑ i, (d10 (fun Q => (Real.log (h Q) : ℂ)) P (hor τ P (β i)) • wedgeL (dt g i) +
      (wedgeL (dtb g i)).comp (connFormL τ P.1 (β i))) -
    (Real.sqrt u : ℂ) • ∑ a, ∑ c, (2 * imPart τ P.1 a c *
      d10 (fun Q => (Real.log (h Q) : ℂ)) P (vert E a)) • contrL (dzb n c)
variable [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
end GlobalTheory.TorsionForm.FibreSq


