-- Prove2me | Definitions.hex_22.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermPairSelf
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermPairSelf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:20.483466+00:00
-- url     : https://prove2.me/theorems/22fc1ca3-dbb0-5693-81ae-155d221b9925
-- title:
--   Is Herm Pair Self
-- statement:
--   Definitions and structural lemmas for Is Herm Pair Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsHermPairSelf.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
namespace GlobalTheory.ColumnForm
section Sets
variable (k : Type) [Field k]
def colSet (N m : ℕ) : Set (GL (Fin N) k) :=
  {u | ∀ i j : Fin N, (j ≤ i ∨ (j : ℕ) < m) → u.val i j = (1 : Matrix (Fin N) (Fin N) k) i j}
def cornerSet (N m : ℕ) : Set (GL (Fin N) k) :=
  {g | ∀ i j : Fin N, (m ≤ (i : ℕ) + 1 ∨ m ≤ (j : ℕ)) → g.val i j = (1 : Matrix (Fin N) (Fin N) k) i j}
variable {k}
def colSum {N : ℕ} (l : ℕ) (u : GL (Fin N) k) : k :=
  ∑ p : Fin N × Fin N with (p.2 : ℕ) = p.1 + 1 ∧ l ≤ (p.2 : ℕ), u.val p.1 p.2
def headScalar (a b : ℕ) (t : kˣ) : GL (Fin (a + b)) k :=
  emb₂ k (stdSum (rfl : a + b = a + b)) (Matrix.GeneralLinearGroup.scalar (Fin a) t, 1)
end Sets
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
def colKer (π : Representation ℂ (GL (Fin N) k) V) (ψ : AddChar k Circle) (m l : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {w | ∃ u ∈ colSet k N m, ∃ v, w = π u v - (ψ (colSum l u) : ℂ) • v}
def IsPosForm (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧ ∀ v, 0 ≤ (B v v).re
def IsHermPair {G : Type} [Group G] (π : Representation ℂ G V) (σ : Representation ℂ G W) : Prop :=
  ∃ C : V →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ, (∀ g v w, C (π g v) (σ g w) = C v w) ∧ (∀ v, (∀ w, C v w = 0) → v = 0) ∧
    ∀ w, (∀ v, C v w = 0) → w = 0
def IsAvg {X : Type} [AddCommGroup X] (u : Representation ℂ (Multiplicative X) V) (L : AddSubgroup X) (χ : L → ℂ)
    (E : Module.End ℂ V) : Prop :=
  (∀ (x : L) v, u (Multiplicative.ofAdd (x : X)) (E v) = χ x • E v) ∧
    (∀ (x : L) v, E (u (Multiplicative.ofAdd (x : X)) v) = χ x • E v) ∧
    ∀ v, v - E v ∈ Submodule.span ℂ {w | ∃ (x : L) (y : V), w = u (Multiplicative.ofAdd (x : X)) y - χ x • y}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def HasColumnForm (π : Representation ℂ (GL (Fin N) k) V) (ψ : AddChar k Circle) (m : ℕ) : Prop :=
  ∃ B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, IsPosForm B ∧ (∀ v, B v v = 0 ↔ v ∈ colKer π ψ m m) ∧
    ∀ g ∈ cornerSet k N m, ∀ v w, B (π g v) (π g w) =
      ((GlobalTheory.SplitWeil.nabs k (Matrix.GeneralLinearGroup.det g) ^ (N - m) : ℝ) : ℂ) * B v w
end GlobalTheory.ColumnForm
end


