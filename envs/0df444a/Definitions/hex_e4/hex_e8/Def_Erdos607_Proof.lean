-- Prove2me | Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
-- name    : Erdos607_Proof
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:12:42.387191+00:00
-- url     : https://prove2.me/theorems/e4e8e7cb-a8f5-5f62-91de-50321e4b0908
-- title:
--   Proof
-- statement:
--   Definitions and structural lemmas for Proof, from raphaeldelors-code (raphaeldelors-code/palomar-erdos607; see pinned Apache-2.0 LICENSE and README.md)'s pinned Conditional upper bound on Erdős problem 607 via pairwise balanced designs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/raphaeldelors-code/palomar-erdos607/blob/45ef2462f0a9f139734ac590238456229bca068b/Erdos607/Proof.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
namespace Erdos607
public def collinear (p q r : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)
public noncomputable def collinearSet (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  P.filter (fun z => collinear p q z)
public noncomputable def blocks (P : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) :=
  (Finset.biUnion P (fun p => Finset.image (fun q => collinearSet P p q) (P.erase p))).filter (fun B => 2 ≤ B.card)
public def isPBD (n : ℕ) (B : Finset (Finset (Fin n))) : Prop :=
  (∀ b ∈ B, 2 ≤ b.card) ∧
  (∀ x y : Fin n, x ≠ y → (∃! b, b ∈ B ∧ x ∈ b ∧ y ∈ b))
public noncomputable def pbdProfileSets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (fun B => isPBD n B) |>.image (fun B => B.image Finset.card)
public noncomputable def A (P : Finset (ℝ × ℝ)) : Finset ℕ :=
  (blocks P).image Finset.card
noncomputable def achievable (n : ℕ) : Set (Finset ℕ) :=
  { S | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ S = A P }
end Erdos607


