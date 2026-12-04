-- Prove2me | Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFinVecOfDual
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFinVecOfDual
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:41:24.404697+00:00
-- url     : https://prove2.me/theorems/1e106367-60ce-5029-b90f-c39d5df484fc
-- title:
--   Is Fin Vec Of Dual
-- statement:
--   Definitions and structural lemmas for Is Fin Vec Of Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsFinVecOfDual.lean

import Mathlib
import Definitions.hex_84.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OppositeColumnLifts
import Definitions.hex_66.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_MatchingAdjoints
import Definitions.hex_f2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsAreGridArrows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.IwahoriMembership
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FlipPath
variable {D : D7}
section Local
variable (e : AE D) (I : Ideal (𝓞 D.host.E)) (ν : (AE D)ˣ →* Circle)
def IsPlaces : Prop := I ≠ ⊥ ∧ ∃ P : Finset (Pl D.host.E), IsIdemSum e P ∧ ∀ w ∈ P, I ≤ w.asIdeal
def TrivMod : Prop := ∀ z : (AE D)ˣ, e * ((z : AE D) - 1) = (z : AE D) - 1 → InI I (toEAf D ((z : AE D) - 1)) → ν z = 1
def OwnDepth {p q : ℕ} (φ : Matrix (Fin p) (Fin q) (Datum.EAf D) → ℂ) : Prop :=
  ∀ y, InHalf e y → (φ y ≠ 0 → IsIntM y) ∧ ∀ u, InHalf e u → (∀ i j, InI I (u i j)) → φ (y + u) = φ y
def DualDepth {p q : ℕ} (φ : Matrix (Fin p) (Fin q) (Datum.EAf D) → ℂ) : Prop :=
  ∀ y, InHalf e y → (φ y ≠ 0 → ∀ i j, InIinv I (y i j)) ∧ ∀ u, InHalf e u → IsIntM u → φ (y + u) = φ y
def ColDepth {a d₁ d₂ : ℕ} (Φ : Matrix (Fin d₁) (Fin a) (Datum.EAf D) → Matrix (Fin d₂) (Fin a) (Datum.EAf D) → ℂ) : Prop :=
  ∀ x₁ x₂, InHalf e x₁ → InHalf e x₂ →
    (Φ x₁ x₂ ≠ 0 → IsIntM x₁ ∧ ∀ i j, InIinv I (x₂ i j)) ∧
    ∀ u₁ u₂, InHalf e u₁ → InHalf e u₂ → (∀ i j, InI I (u₁ i j)) → IsIntM u₂ → Φ (x₁ + u₁) (x₂ + u₂) = Φ x₁ x₂
def IsCosetReps {n : ℕ} (Rp : Set (GL (Fin n) (AE D))) : Prop :=
  (∀ r ∈ Rp, AtE e r) ∧ ∀ g, AtE e g → ∃! r, r ∈ Rp ∧ InK e I (g * r⁻¹)
variable {e I}
end Local
section Fin
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : Node D} {e : AE D} {P : Finset (Pl D.host.E)} {f₀ f : WO S.V T.V → ℂ}
end Fin
variable {G₀ : Type} [Group G₀] [Fintype G₀] {Pl0 T : Type} {A : FamIn D.what₂.LL G₀ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (G : GridDat R)
def GoodX (t : T) (e : AE D) (i j : ℕ) (f : DX G i j) : Prop :=
  ∃ φ, OwnDepth e (depth G t) φ ∧ IsDatOwn R.ψ true (G.V (i + 1) j) (G.V i j) e (G.X i j).vac φ f
def GoodT (t : T) (e : AE D) (i j : ℕ) (f : DT G i j) : Prop :=
  ∃ φ, DualDepth e (depth G t) φ ∧ IsDatDual R.ψ (G.V i j) (G.V i (j + 1)) e (G.th t i j).vac φ f
end GlobalTheory.FlipPath
end


