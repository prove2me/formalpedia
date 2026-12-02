-- Prove2me | Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
-- name    : Besicovitch_SixPoint_FourChildren
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:54:22.550469+00:00
-- url     : https://prove2.me/theorems/429e57ba-239a-5e1c-997e-f41e0851b98f
-- title:
--   Four Children
-- statement:
--   Definitions and structural lemmas for Four Children, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
def fourChildrenPacking (configuration : SixPointConfiguration E) {L M x y : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1) :
    SixPointPacking configuration where
  support := {(.red, .left), (.red, .right), (.blue, .left), (.blue, .right)}
  meets_color color := by
    cases color
    · exact ⟨.left, by simp⟩
    · exact ⟨.left, by simp⟩
  radius i := by
    rcases i with ⟨⟨color, label⟩, hlabel⟩
    cases color <;> cases label
    · simp at hlabel
    · exact ⟨x, by nlinarith, hx_upper⟩
    · exact ⟨L - x, by nlinarith, by nlinarith⟩
    · simp at hlabel
    · exact ⟨y, by nlinarith, hy_upper⟩
    · exact ⟨M - y, by nlinarith, by nlinarith⟩
  same_color_disjoint i j hij hcolor := by
    rcases i with ⟨⟨ci, li⟩, hi⟩
    rcases j with ⟨⟨cj, lj⟩, hj⟩
    simp only at hcolor
    subst cj
    cases ci
    · cases li
      · simp at hi
      · cases lj
        · simp at hj
        · exact (hij (Subtype.ext rfl)).elim
        · dsimp
          nlinarith
      · cases lj
        · simp at hj
        · dsimp
          rw [dist_comm, hLdist]
          nlinarith
        · exact (hij (Subtype.ext rfl)).elim
    · cases li
      · simp at hi
      · cases lj
        · simp at hj
        · exact (hij (Subtype.ext rfl)).elim
        · dsimp
          nlinarith
      · cases lj
        · simp at hj
        · dsimp
          rw [dist_comm, hMdist]
          nlinarith
        · exact (hij (Subtype.ext rfl)).elim
def fourChildrenCrossMaximum (L M x y B11 B12 B21 B22 : ℝ) : ℝ :=
  max (B11 + x + y) <| max (B12 + x + (M - y)) <|
    max (B21 + (L - x) + y) (B22 + (L - x) + (M - y))
def fourChildrenSplitDiameter (L M x y B11 B12 B21 B22 : ℝ) : ℝ :=
  max (2 * L) (max (2 * M) (fourChildrenCrossMaximum L M x y B11 B12 B21 B22))
end Besicovitch


