-- Prove2me | Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
-- name    : Dirichlet_Average_NewtonTaylor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T04:41:11.059658+00:00
-- url     : https://prove2.me/theorems/bac1cf3e-6072-428b-89b6-62e551d9515d
-- title:
--   Newton Taylor
-- statement:
--   Definitions and structural lemmas for Newton Taylor, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonNewtonTaylor
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonUnweightedAverage (z : ι → ℂ) (f : ℂ → ℂ) : ℂ :=
  realCarlsonDirichletAverage (fun _ ↦ 1) z f
def prependNewtonNode (x : ℂ) (z : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons x z
def prependTwoNewtonNodes (x y : ℂ) (z : Fin n → ℂ) : Fin (n + 2) → ℂ :=
  Fin.cons x (Fin.cons y z)
def carlsonDividedDifference (n : ℕ) (f : ℂ → ℂ) (z : Fin (n + 1) → ℂ) : ℂ :=
  carlsonUnweightedAverage z (iteratedDeriv n f) / (n.factorial : ℂ)
def newtonBasis (z : Fin n → ℂ) (x : ℂ) : ℂ :=
  ∏ i, (x - z i)
def newtonPrecedingNodes {p : ℕ} (z : Fin p → ℂ) (n : Fin p) : Fin n → ℂ :=
  fun i => z ⟨i, lt_trans i.isLt n.isLt⟩
def newtonPrefix {p : ℕ} (z : Fin p → ℂ) (n : Fin p) : Fin (n + 1) → ℂ :=
  fun i => z ⟨i, lt_of_lt_of_le i.isLt (Nat.succ_le_iff.mpr n.isLt)⟩
def carlsonSegmentIntegral (a x : ℂ) (f : ℂ → ℂ) : ℂ :=
  (x - a) * ∫ t in (0 : ℝ)..1, f (a + (t : ℂ) * (x - a))
def carlsonRepeatedIntegral : ℕ → ℂ → (ℂ → ℂ) → ℂ → ℂ
  | 0, _, f, x => f x
  | n + 1, a, f, x => carlsonSegmentIntegral a x (carlsonRepeatedIntegral n a f)
def coalescedSimplexIntegral (n : ℕ) (a x : ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ v in posSimplexFin n 1, f (a + ((1 - ∑ k, v k : ℝ) : ℂ) * (x - a))
end DirichletTransform
end CarlsonNewtonTaylor


