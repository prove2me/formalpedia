-- Prove2me | Definitions.hex_f8.hex_4f.Def_Besicovitch_SixPoint_RowColumnRescue
-- name    : Besicovitch_SixPoint_RowColumnRescue
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:58:05.657686+00:00
-- url     : https://prove2.me/theorems/f84f998e-15f9-55b1-83ec-658552b4bccb
-- title:
--   Row Column Rescue
-- statement:
--   Definitions and structural lemmas for Row Column Rescue, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Theorems.hex_52.hex_f6.Thm_Besicovitch_canonicalTriangleRadius_le_one
public import Theorems.hex_e0.hex_59.Thm_Besicovitch_canonicalTriangleRadius_left_add_right
public import Theorems.hex_ee.hex_b4.Thm_Besicovitch_canonicalTriangleRadius_nonneg
public import Theorems.hex_8c.hex_b3.Thm_Besicovitch_canonicalTriangleRadius_root_add_left
public import Theorems.hex_5d.hex_58.Thm_Besicovitch_canonicalTriangleRadius_root_add_right
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates


set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
def rowRho1 : ℝ := 361 / 125
def rowRho2 : ℝ := 64 / 25
def rowRho3 : ℝ := 1937 / 1000
def rowSigma : ℝ := 601 / 100
def rowEta : ℝ := 567 / 100
def rowK1 : ℝ := 5 / rowRho1
def rowK2 : ℝ := 5 / rowRho2
def rowK3 : ℝ := (9 / 2) / rowRho3
def rowK : ℝ := rowK1 + rowK2
def rowA1 : ℝ := rowK1 + rowK3 + rowK * rowK1 / rowSigma
def rowA2 : ℝ := rowK2 + rowK * rowK2 / rowSigma
def rowPositiveConstant (c : ℝ) : ℝ :=
  rowK1 * (2 + rowRho1 ^ 2) + rowK2 * (2 + rowRho2 ^ 2) +
    rowK3 * (1 + rowRho3 ^ 2) + rowSigma +
    (rowK ^ 2 - rowK1 * rowK2 * c ^ 2) / rowSigma
def rowConstant (c : ℝ) : ℝ :=
  -10 * (4 * c ^ 2 - 3 * c + 2) - 9 * (c - 1) - (9 / 2) * c * (c - 1) +
    rowPositiveConstant c
def rowQuadratic1 : ℝ :=
  rowA1 + (rowA1 + rowA2) * rowA1 / rowEta
def rowQuadratic2 : ℝ :=
  rowA2 + (rowA1 + rowA2) * rowA2 / rowEta
def rowBase (c : ℝ) : ℝ :=
  rowConstant c + rowEta - rowA1 * rowA2 * c ^ 2 / rowEta
def rowUpper (c t₁ t₂ : ℝ) : ℝ :=
  rowConstant c + rowA1 * t₁ ^ 2 + rowA2 * t₂ ^ 2 + rowEta +
    ((rowA1 + rowA2) * (rowA1 * t₁ ^ 2 + rowA2 * t₂ ^ 2) -
      rowA1 * rowA2 * c ^ 2) / rowEta -
    (9 / 2) * (c - 1) * t₁ - (9 / 2) * (c + 1) * t₂
def redRootBlueTrianglePacking (configuration : SixPointConfiguration E)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    SixPointPacking configuration where
  support := {(.red, .root), (.blue, .root), (.blue, .left), (.blue, .right)}
  meets_color color := by
    cases color
    · exact ⟨.root, by simp⟩
    · exact ⟨.root, by simp⟩
  radius i := by
    rcases i with ⟨⟨color, label⟩, hlabel⟩
    cases color <;> cases label
    · exact ⟨1, by norm_num, by norm_num⟩
    · simp at hlabel
    · simp at hlabel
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
      · cases lj
        · exact (hij (Subtype.ext rfl)).elim
        · simp at hj
        · simp at hj
      · simp at hi
      · simp at hi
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
def blueRootRedTrianglePacking (configuration : SixPointConfiguration E)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    SixPointPacking configuration where
  support := {(.blue, .root), (.red, .root), (.red, .left), (.red, .right)}
  meets_color color := by
    cases color
    · exact ⟨.root, by simp⟩
    · exact ⟨.root, by simp⟩
  radius i := by
    rcases i with ⟨⟨color, label⟩, hlabel⟩
    cases color <;> cases label
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .root,
        canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .root⟩
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .left,
        canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .left⟩
    · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .right,
        canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .right⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · simp at hlabel
    · simp at hlabel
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
      · cases lj
        · exact (hij (Subtype.ext rfl)).elim
        · simp at hj
        · simp at hj
      · simp at hi
      · simp at hi
def trianglePoint {X : Type*} (root left right : X) : SixPointLabel → X
  | .root => root
  | .left => left
  | .right => right
end Besicovitch


