-- Prove2me | Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
-- name    : SumDifference_LinearFormsEntropy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:23:10.724666+00:00
-- url     : https://prove2.me/theorems/fb2a535a-fcb8-45db-b78c-24641e62cb76
-- title:
--   Linear Forms Entropy
-- statement:
--   Definitions and structural lemmas for Linear Forms Entropy, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Pointwise
namespace SumsDifferences
namespace CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
abbrev V4 := ℤ × ℤ × ℤ × ℤ
def form (c : V4) (q : (G × G) × (G × G)) : G :=
  c.1 • q.1.1 + c.2.1 • q.1.2 + c.2.2.1 • q.2.1 + c.2.2.2 • q.2.2
def lc (m : List ℤ) (l : List V4) : V4 := (List.zipWith (fun a c => a • c) m l).sum
def lcv (m : List ℤ) (x : List G) : G := (List.zipWith (fun a y => a • y) m x).sum
noncomputable def pw (Γ : Finset (G × G)) : (G × G) × (G × G) → ℝ :=
  productLaw (fun _ => (#Γ : ℝ)⁻¹) (fun _ => (#Γ : ℝ)⁻¹)
noncomputable def HL (Γ : Finset (G × G)) (l : List V4) : ℝ :=
  pushEntropy (Γ ×ˢ Γ) (pw Γ) (fun q => l.map fun c => form c q)
def Det (Γ : Finset (G × G)) (l : List V4) (f : V4) : Prop :=
  ∃ φ : List G → G, ∀ q ∈ Γ ×ˢ Γ, φ (l.map fun c => form c q) = form f q
noncomputable def rep (Γ : Finset (G × G)) (d : G) : G × G :=
  if h : ∃ p ∈ Γ, p.1 - p.2 = d then h.choose else 0
def sw4 (c : V4) : V4 := (c.2.2.1, c.2.2.2, c.1, c.2.1)
end CoupledForms
end SumsDifferences


