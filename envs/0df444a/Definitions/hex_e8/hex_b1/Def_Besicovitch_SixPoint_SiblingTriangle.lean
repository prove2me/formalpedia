-- Prove2me | Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
-- name    : Besicovitch_SixPoint_SiblingTriangle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:57:39.395704+00:00
-- url     : https://prove2.me/theorems/e8b19e7b-42fb-526d-b9d2-eb965c95d5fa
-- title:
--   Sibling Triangle
-- statement:
--   Definitions and structural lemmas for Sibling Triangle, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Theorems.hex_52.hex_f6.Thm_Besicovitch_canonicalTriangleRadius_le_one
public import Theorems.hex_e0.hex_59.Thm_Besicovitch_canonicalTriangleRadius_left_add_right
public import Theorems.hex_ee.hex_b4.Thm_Besicovitch_canonicalTriangleRadius_nonneg
public import Theorems.hex_8c.hex_b3.Thm_Besicovitch_canonicalTriangleRadius_root_add_left
public import Theorems.hex_5d.hex_58.Thm_Besicovitch_canonicalTriangleRadius_root_add_right

set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
def redSiblingBlueTrianglePacking (configuration : SixPointConfiguration E) {L x : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    SixPointPacking configuration where
  support := {(.red, .left), (.red, .right), (.blue, .root), (.blue, .left),
    (.blue, .right)}
  meets_color color := by
    cases color
    · exact ⟨.left, by simp⟩
    · exact ⟨.root, by simp⟩
  radius i := by
    rcases i with ⟨⟨color, label⟩, hlabel⟩
    cases color <;> cases label
    · simp at hlabel
    · exact ⟨x, by nlinarith, hx_upper⟩
    · exact ⟨L - x, by nlinarith, by nlinarith⟩
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .root,
        canonicalTriangleRadius_le_one _ _ _ hblueLeft hblueRight .root⟩
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .left,
        canonicalTriangleRadius_le_one _ _ _ hblueLeft hblueRight .left⟩
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .right,
        canonicalTriangleRadius_le_one _ _ _ hblueLeft hblueRight .right⟩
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
    · cases li <;> cases lj
      · exact (hij (Subtype.ext rfl)).elim
      · exact (canonicalTriangleRadius_root_add_left _ _ _).le
      · exact (canonicalTriangleRadius_root_add_right _ _ _).le
      · rw [add_comm, dist_comm]
        exact (canonicalTriangleRadius_root_add_left _ _ _).le
      · exact (hij (Subtype.ext rfl)).elim
      · exact (canonicalTriangleRadius_left_add_right _ _ _).le
      · rw [add_comm, dist_comm]
        exact (canonicalTriangleRadius_root_add_right _ _ _).le
      · rw [add_comm, dist_comm]
        exact (canonicalTriangleRadius_left_add_right _ _ _).le
      · exact (hij (Subtype.ext rfl)).elim
@[simp] theorem redSiblingBlueTrianglePacking_radius_left
    (configuration : SixPointConfiguration E) {L x : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1)
    (hmem : (.red, .left) ∈ (redSiblingBlueTrianglePacking configuration hLdist hL
      hx_lower hx_upper hblueLeft hblueRight).support) :
    ((redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper hblueLeft
      hblueRight).radius ⟨(.red, .left), hmem⟩ : ℝ) = x := by
  rfl
@[simp] theorem redSiblingBlueTrianglePacking_radius_right
    (configuration : SixPointConfiguration E) {L x : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1)
    (hmem : (.red, .right) ∈ (redSiblingBlueTrianglePacking configuration hLdist hL
      hx_lower hx_upper hblueLeft hblueRight).support) :
    ((redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper hblueLeft
      hblueRight).radius ⟨(.red, .right), hmem⟩ : ℝ) = L - x := by
  rfl
@[simp] theorem redSiblingBlueTrianglePacking_radius_blue
    (configuration : SixPointConfiguration E) {L x : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1)
    (label : SixPointLabel)
    (hmem : (.blue, label) ∈ (redSiblingBlueTrianglePacking configuration hLdist hL
      hx_lower hx_upper hblueLeft hblueRight).support) :
    ((redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper hblueLeft
      hblueRight).radius ⟨(.blue, label), hmem⟩ : ℝ) =
      canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
        (configuration .blue .right) label := by
  cases label <;> rfl
def blueSiblingRedTrianglePacking (configuration : SixPointConfiguration E) {M y : ℝ}
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    SixPointPacking configuration where
  support := {(.red, .root), (.red, .left), (.red, .right), (.blue, .left),
    (.blue, .right)}
  meets_color color := by
    cases color
    · exact ⟨.root, by simp⟩
    · exact ⟨.left, by simp⟩
  radius i := by
    rcases i with ⟨⟨color, label⟩, hlabel⟩
    cases color <;> cases label
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .root,
        canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .root⟩
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .left,
        canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .left⟩
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .right,
        canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .right⟩
    · simp at hlabel
    · exact ⟨y, by nlinarith, hy_upper⟩
    · exact ⟨M - y, by nlinarith, by nlinarith⟩
  same_color_disjoint i j hij hcolor := by
    rcases i with ⟨⟨ci, li⟩, hi⟩
    rcases j with ⟨⟨cj, lj⟩, hj⟩
    simp only at hcolor
    subst cj
    cases ci
    · cases li <;> cases lj
      · exact (hij (Subtype.ext rfl)).elim
      · exact (canonicalTriangleRadius_root_add_left _ _ _).le
      · exact (canonicalTriangleRadius_root_add_right _ _ _).le
      · rw [add_comm, dist_comm]
        exact (canonicalTriangleRadius_root_add_left _ _ _).le
      · exact (hij (Subtype.ext rfl)).elim
      · exact (canonicalTriangleRadius_left_add_right _ _ _).le
      · rw [add_comm, dist_comm]
        exact (canonicalTriangleRadius_root_add_right _ _ _).le
      · rw [add_comm, dist_comm]
        exact (canonicalTriangleRadius_left_add_right _ _ _).le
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
def redSiblingBlueTriangleReach (configuration : SixPointConfiguration E)
    (redLabel blueLabel : SixPointLabel) : ℝ :=
  dist (configuration .red redLabel) (configuration .blue blueLabel) +
    canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
      (configuration .blue .right) blueLabel
def blueSiblingRedTriangleReach (configuration : SixPointConfiguration E)
    (blueLabel redLabel : SixPointLabel) : ℝ :=
  dist (configuration .blue blueLabel) (configuration .red redLabel) +
    canonicalTriangleRadius (configuration .red .root) (configuration .red .left)
      (configuration .red .right) redLabel
def triangleMaximum (value : SixPointLabel → ℝ) : ℝ :=
  max (value .root) (max (value .left) (value .right))
def siblingTriangleSplitDiameter (L M x : ℝ)
    (leftReach rightReach : SixPointLabel → ℝ) : ℝ :=
  max (2 * L) <| max (2 * M) <|
    max (x + triangleMaximum leftReach) (L - x + triangleMaximum rightReach)
end Besicovitch


