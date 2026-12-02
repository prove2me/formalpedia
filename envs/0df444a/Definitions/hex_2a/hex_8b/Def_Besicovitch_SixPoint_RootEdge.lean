-- Prove2me | Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
-- name    : Besicovitch_SixPoint_RootEdge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:07:19.964773+00:00
-- url     : https://prove2.me/theorems/2a8b111d-af3d-5aa2-adf6-b134bae0bc02
-- title:
--   Root Edge
-- statement:
--   Definitions and structural lemmas for Root Edge, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean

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
def rootEdgeCrossMaximum (R x : ℝ) (rootReach childReach : SixPointLabel → ℝ) : ℝ :=
  max (x + triangleMaximum rootReach) (R - x + triangleMaximum childReach)
def rootEdgeSplitDiameter (R M x : ℝ)
    (rootReach childReach : SixPointLabel → ℝ) : ℝ :=
  max (2 * M) (rootEdgeCrossMaximum R x rootReach childReach)
def redRootEdgeBlueTrianglePacking (configuration : SixPointConfiguration E)
    (redLabel : SixPointLabel) (hredLabel : redLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .red .root) (configuration .red redLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    SixPointPacking configuration where
  support := {(.red, .root), (.red, redLabel), (.blue, .root), (.blue, .left),
    (.blue, .right)}
  meets_color color := by
    cases color
    · exact ⟨.root, by simp⟩
    · exact ⟨.root, by simp⟩
  radius i := by
    rcases i with ⟨⟨color, label⟩, hlabel⟩
    cases color
    · by_cases hroot : label = .root
      · exact ⟨x, hx_zero, hx_R.trans hR_one⟩
      · exact ⟨R - x, sub_nonneg.mpr hx_R, by linarith⟩
    · cases label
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
    · have hi' : li = .root ∨ li = redLabel := by simpa using hi
      have hj' : lj = .root ∨ lj = redLabel := by simpa using hj
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact (hij (Subtype.ext rfl)).elim
      · dsimp
        rw [hRdist]
        simp [hredLabel]
      · dsimp
        rw [dist_comm, hRdist]
        simp [hredLabel]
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
@[simp] theorem redRootEdgeBlueTrianglePacking_radius_root
    (configuration : SixPointConfiguration E) (redLabel : SixPointLabel)
    (hredLabel : redLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .red .root) (configuration .red redLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1)
    (hmem : (.red, .root) ∈ (redRootEdgeBlueTrianglePacking configuration redLabel
      hredLabel hRdist hR_one hx_zero hx_R hblueLeft hblueRight).support) :
    ((redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist hR_one hx_zero hx_R
      hblueLeft hblueRight).radius ⟨(.red, .root), hmem⟩ : ℝ) = x := by
  rfl
@[simp] theorem redRootEdgeBlueTrianglePacking_radius_child
    (configuration : SixPointConfiguration E) (redLabel : SixPointLabel)
    (hredLabel : redLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .red .root) (configuration .red redLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1)
    (hmem : (.red, redLabel) ∈ (redRootEdgeBlueTrianglePacking configuration redLabel
      hredLabel hRdist hR_one hx_zero hx_R hblueLeft hblueRight).support) :
    ((redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist hR_one hx_zero hx_R
      hblueLeft hblueRight).radius ⟨(.red, redLabel), hmem⟩ : ℝ) = R - x := by
  simp [redRootEdgeBlueTrianglePacking, hredLabel]
@[simp] theorem redRootEdgeBlueTrianglePacking_radius_blue
    (configuration : SixPointConfiguration E) (redLabel : SixPointLabel)
    (hredLabel : redLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .red .root) (configuration .red redLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1)
    (label : SixPointLabel)
    (hmem : (.blue, label) ∈ (redRootEdgeBlueTrianglePacking configuration redLabel
      hredLabel hRdist hR_one hx_zero hx_R hblueLeft hblueRight).support) :
    ((redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist hR_one hx_zero hx_R
      hblueLeft hblueRight).radius ⟨(.blue, label), hmem⟩ : ℝ) =
      canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
        (configuration .blue .right) label := by
  cases label <;> rfl
def redRootBlueTriangleReach (configuration : SixPointConfiguration E)
    (label : SixPointLabel) : ℝ :=
  dist (configuration .red .root) (configuration .blue label) +
    canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
      (configuration .blue .right) label
def redChildBlueTriangleReach (configuration : SixPointConfiguration E)
    (redLabel blueLabel : SixPointLabel) : ℝ :=
  dist (configuration .red redLabel) (configuration .blue blueLabel) +
    canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
      (configuration .blue .right) blueLabel
def blueRootEdgeRedTrianglePacking (configuration : SixPointConfiguration E)
    (blueLabel : SixPointLabel) (hblueLabel : blueLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .blue .root) (configuration .blue blueLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    SixPointPacking configuration where
  support := {(.blue, .root), (.blue, blueLabel), (.red, .root), (.red, .left),
    (.red, .right)}
  meets_color color := by
    cases color
    · exact ⟨.root, by simp⟩
    · exact ⟨.root, by simp⟩
  radius i := by
    rcases i with ⟨⟨color, label⟩, hlabel⟩
    cases color
    · cases label
      · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .root,
          canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .root⟩
      · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .left,
          canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .left⟩
      · exact ⟨_, canonicalTriangleRadius_nonneg _ _ _ .right,
          canonicalTriangleRadius_le_one _ _ _ hredLeft hredRight .right⟩
    · by_cases hroot : label = .root
      · exact ⟨x, hx_zero, hx_R.trans hR_one⟩
      · exact ⟨R - x, sub_nonneg.mpr hx_R, by linarith⟩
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
    · have hi' : li = .root ∨ li = blueLabel := by simpa using hi
      have hj' : lj = .root ∨ lj = blueLabel := by simpa using hj
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact (hij (Subtype.ext rfl)).elim
      · dsimp
        rw [hRdist]
        simp [hblueLabel]
      · dsimp
        rw [dist_comm, hRdist]
        simp [hblueLabel]
      · exact (hij (Subtype.ext rfl)).elim
def blueRootRedTriangleReach (configuration : SixPointConfiguration E)
    (label : SixPointLabel) : ℝ :=
  dist (configuration .blue .root) (configuration .red label) +
    canonicalTriangleRadius (configuration .red .root) (configuration .red .left)
      (configuration .red .right) label
def blueChildRedTriangleReach (configuration : SixPointConfiguration E)
    (blueLabel redLabel : SixPointLabel) : ℝ :=
  dist (configuration .blue blueLabel) (configuration .red redLabel) +
    canonicalTriangleRadius (configuration .red .root) (configuration .red .left)
      (configuration .red .right) redLabel
def twoPointGain (A rho : ℝ) : ℝ := A / rho
def twoPointUpper (c A₁ A₂ rho₁ rho₂ sigma d₁ d₂ t₁ t₂ : ℝ) : ℝ :=
  A₁ / (2 * rho₁) * (1 + rho₁ ^ 2 + 4 * t₁ ^ 2) +
    A₂ / (2 * rho₂) * (1 + rho₂ ^ 2 + 4 * t₂ ^ 2) + sigma +
    (((twoPointGain A₁ rho₁ + twoPointGain A₂ rho₂) *
        (twoPointGain A₁ rho₁ * t₁ ^ 2 + twoPointGain A₂ rho₂ * t₂ ^ 2) -
      twoPointGain A₁ rho₁ * twoPointGain A₂ rho₂ * c ^ 2) / sigma) -
    d₁ * t₁ - d₂ * t₂
def twoPointQuadratic1 (A₁ A₂ rho₁ rho₂ sigma : ℝ) : ℝ :=
  2 * A₁ / rho₁ +
    (twoPointGain A₁ rho₁ + twoPointGain A₂ rho₂) * twoPointGain A₁ rho₁ / sigma
def twoPointQuadratic2 (A₁ A₂ rho₁ rho₂ sigma : ℝ) : ℝ :=
  2 * A₂ / rho₂ +
    (twoPointGain A₁ rho₁ + twoPointGain A₂ rho₂) * twoPointGain A₂ rho₂ / sigma
def twoPointBase (c A₁ A₂ rho₁ rho₂ sigma : ℝ) : ℝ :=
  A₁ / (2 * rho₁) * (1 + rho₁ ^ 2) + A₂ / (2 * rho₂) * (1 + rho₂ ^ 2) +
    sigma - twoPointGain A₁ rho₁ * twoPointGain A₂ rho₂ * c ^ 2 / sigma
def redPointUpper (c t₁ t₂ : ℝ) : ℝ :=
  twoPointUpper c (25 / 2) (19 / 2) (14 / 5) (7 / 4) (407 / 100) 0 (24 * c) t₁ t₂
def bluePointUpper (c t₁ t₂ : ℝ) : ℝ :=
  twoPointUpper c (25 / 2) (19 / 2) (113 / 40) (213 / 100) (24 / 5)
    (15 * c - 3) (15 * c + 3) t₁ t₂
def redPointVertex0 (c : ℝ) : ℝ :=
  627494429 / 7977200 - 24 * c - 118750 / 19943 * c ^ 2
def redPointVertex1 (c : ℝ) : ℝ :=
  627494429 / 7977200 - 480716 / 19943 * c - 117708 / 19943 * c ^ 2
def redPointVertex2 (c : ℝ) : ℝ :=
  627494429 / 7977200 - 2535139 / 39886 * c + 1102875 / 79772 * c ^ 2
def bluePointVertex0 (c : ℝ) : ℝ :=
  99038091574697 / 1390360226400 - 30 * c - 296875 / 72207 * c ^ 2
def bluePointVertex1 (c : ℝ) : ℝ :=
  107380252933097 / 1390360226400 - 574473748 / 15380091 * c -
    526885 / 272214 * c ^ 2
def bluePointVertex2 (c : ℝ) : ℝ :=
  90695930216297 / 1390360226400 - 253592077 / 8159391 * c -
    79355 / 38307 * c ^ 2
def matchingFailureSlack (c L M B₁₁ B₂₂ : ℝ) : ℝ :=
  B₁₁ + B₂₂ - (2 * c - 1) * (L + M)
def redEndpointFailureSlack (c L M b₁ b₂ B₁₁ : ℝ) : ℝ :=
  L - 1 + B₁₁ + (b₁ + M - b₂) / 2 - c * (L + (b₁ + b₂ + M) / 2)
def redRootEdgeInternalSlack (c M r₂ b₁ b₂ : ℝ) : ℝ :=
  2 * M - c * (r₂ + (b₁ + b₂ + M) / 2)
def blueEndpointFailureSlack (c L M r₁ r₂ B₁₁ : ℝ) : ℝ :=
  M - 1 + B₁₁ + (r₁ + L - r₂) / 2 - c * (M + (r₁ + r₂ + L) / 2)
def blueRootEdgeInternalSlack (c L b₂ r₁ r₂ : ℝ) : ℝ :=
  2 * L - c * (b₂ + (r₁ + r₂ + L) / 2)
end Besicovitch


