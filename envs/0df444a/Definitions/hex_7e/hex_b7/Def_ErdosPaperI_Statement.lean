-- Prove2me | Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
-- name    : ErdosPaperI_Statement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:42:45.76805+00:00
-- url     : https://prove2.me/theorems/7eb7d8ac-07e6-46d2-85db-37f8c222ab4f
-- title:
--   Statement
-- statement:
--   Definitions and structural lemmas for Statement, from Juan Pablo Traverso Gianini (jtraverso/erdos81-fractional-split-profiles; see pinned Apache-2.0 LICENSE and source headers)'s pinned Fractional triangle packings in split graphs (Erdos Problem 81, Paper I) and finite LP duality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace PaperI
open scoped BigOperators
open Classical Finset
def Rq (p q : ℚ) : ℚ := (2*p^2 - 2*p*q - q^2)/12
structure Split where
  p : ℕ
  ι : Type
  fι : Fintype ι
  N : ι → Finset (Fin p)
attribute [instance] Split.fι
namespace Split
variable (G : Split)
def n : ℕ := G.p + Fintype.card G.ι
def q  : ℕ := (Finset.univ.filter (fun v => 2 ≤ (G.N v).card)).card
def b1 : ℕ := (Finset.univ.filter (fun v => (G.N v).card = 1)).card
def edgeCount : ℕ := Nat.choose G.p 2 + ∑ v : G.ι, (G.N v).card
abbrev Edge (G : Split) : Type :=
  {e : Fin G.p × Fin G.p // e.1 < e.2} ⊕ {e : G.ι × Fin G.p // e.2 ∈ G.N e.1}
abbrev Triangle (G : Split) : Type :=
  {t : Fin G.p × Fin G.p × Fin G.p // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ⊕
  {t : G.ι × Fin G.p × Fin G.p // t.2.1 < t.2.2 ∧ t.2.1 ∈ G.N t.1 ∧ t.2.2 ∈ G.N t.1}
def edgeMem : Edge G → Triangle G → Prop
  | Sum.inl ⟨(i, j), _⟩, Sum.inl ⟨(a, b, c), _⟩ =>
      (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)
  | Sum.inl ⟨(i, j), _⟩, Sum.inr ⟨(_, x, y), _⟩ => i = x ∧ j = y
  | Sum.inr _,           Sum.inl _            => False
  | Sum.inr ⟨(v, x), _⟩, Sum.inr ⟨(w, y, z), _⟩ => v = w ∧ (x = y ∨ x = z)
def FeasiblePacking (w : Triangle G → ℝ) : Prop :=
  (∀ T, 0 ≤ w T) ∧
    ∀ e : Edge G, ∑ T ∈ Finset.univ.filter (fun T => edgeMem G e T), w T ≤ 1
def packingValues : Set ℝ := {s | ∃ w, FeasiblePacking G w ∧ s = ∑ T, w T}
noncomputable def nu3star : ℝ := sSup (packingValues G)
noncomputable def Phi : ℝ := (G.edgeCount : ℝ) - 2 * nu3star G
abbrev CliqueEdge (G : Split) : Type := {e : Fin G.p × Fin G.p // e.1 < e.2}
noncomputable def kappa (e : CliqueEdge G) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => e.val.1 ∈ G.N v ∧ e.val.2 ∈ G.N v),
    (1 : ℝ) / (((G.N v).card : ℝ) - 1)
def bge2 : ℕ := ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ (G.N v).card), (G.N v).card
noncomputable def lambdaE (e : CliqueEdge G) : ℝ :=
  if kappa G e = 0 then 1 else min 1 (kappa G e)⁻¹
noncomputable def w1 : Triangle G → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨(v, x, y), hxy, _, _⟩ => lambdaE G ⟨(x, y), hxy⟩ / (((G.N v).card : ℝ) - 1)
noncomputable def residual (e : CliqueEdge G) : ℝ := max (1 - kappa G e) 0
abbrev CliqueTri (G : Split) : Type :=
  {t : Fin G.p × Fin G.p × Fin G.p // t.1 < t.2.1 ∧ t.2.1 < t.2.2}
def ResidualCover (z : CliqueEdge G → ℝ) : Prop :=
  (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧
    ∀ t : CliqueTri G,
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), z e
noncomputable def McovObj (c : CliqueEdge G → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ z : CliqueEdge G → ℝ, ResidualCover G z ∧ v = ∑ e, c e * z e}
noncomputable def Mcov : ℝ := McovObj G (fun e => 1 - kappa G e)
noncomputable def aS (S : Finset (Fin G.p)) (e : CliqueEdge G) : ℝ :=
  (if e.val.1 ∈ S ∧ e.val.2 ∈ S then (1 : ℝ) else 0) / ((S.card : ℝ) - 1)
def nS (S : Finset (Fin G.p)) : ℕ :=
  (Finset.univ.filter (fun v => 2 ≤ (G.N v).card ∧ G.N v = S)).card
noncomputable def kappaS (S : Finset (Fin G.p)) (e : CliqueEdge G) : ℝ :=
  (G.q : ℝ) * aS G S e
def Profiles (G : Split) : Finset (Finset (Fin G.p)) :=
  (Finset.univ : Finset (Fin G.p)).powerset.filter (fun S => 2 ≤ S.card)
noncomputable def Hi (G : Split) : Finset (CliqueEdge G) :=
  Finset.univ.filter (fun e => 1 ≤ kappa G e)
noncomputable def Mr : ℝ :=
  sInf {v : ℝ | ∃ x : CliqueEdge G → ℝ, (∀ e, 0 ≤ x e) ∧
    (∀ t : CliqueTri G,
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), x e) ∧
    v = ∑ e, residual G e * x e}
def ResidualPacking (w : CliqueTri G → ℝ) : Prop :=
  (∀ t, 0 ≤ w t) ∧ ∀ e : CliqueEdge G,
    (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), w t)
      ≤ residual G e
noncomputable def wcom (w2 : CliqueTri G → ℝ) : Triangle G → ℝ :=
  fun T => match T with
    | Sum.inl t => w2 t
    | Sum.inr _ => w1 G T
end Split
end PaperI


