-- Prove2me | Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
-- name    : PlanksLean_Overlap_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:03:05.166166+00:00
-- url     : https://prove2.me/theorems/622ea7ae-6ca6-5126-adc6-81840e932d5f
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
def kRho : ℝ := 1 / 12
def kTau : ℝ := 1e-4
def kDelta : ℝ := 1e-4
def kA : ℝ := 1e13
def kGamma : ℝ := 1e-9
lemma inner_eq_coord (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
lemma norm_sq_eq_coord (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
lemma norm_eq_coord (x : Plane) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [← norm_sq_eq_coord, Real.sqrt_sq (norm_nonneg _)]
def J (x : Plane) : Plane := WithLp.toLp 2 ![-x 1, x 0]
@[simp] lemma J_apply_zero (x : Plane) : J x 0 = -x 1 := by simp [J]
@[simp] lemma J_apply_one (x : Plane) : J x 1 = x 0 := by simp [J]
lemma ext_coord {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> simp [h0, h1]
lemma inner_J_self (x : Plane) : inner ℝ (J x) x = 0 := by
  rw [inner_eq_coord]; simp; ring
lemma inner_self_J (x : Plane) : inner ℝ x (J x) = 0 := by
  rw [real_inner_comm, inner_J_self]
lemma inner_J_J (x y : Plane) : inner ℝ (J x) (J y) = inner ℝ x y := by
  rw [inner_eq_coord, inner_eq_coord]; simp; ring
lemma norm_J (x : Plane) : ‖J x‖ = ‖x‖ := by
  rw [norm_eq_coord, norm_eq_coord]; simp [add_comm]
lemma decomp_frame {e : Plane} (he : ‖e‖ = 1) (x : Plane) :
    x = inner ℝ x e • e + inner ℝ x (J e) • J e := by
  have h := norm_sq_eq_coord e
  rw [he] at h
  apply ext_coord
  · simp [inner_eq_coord]; linear_combination (x 0) * h
  · simp [inner_eq_coord]; linear_combination (x 1) * h
def frame (c e : Plane) (p : ℝ × ℝ) : Plane := c + p.1 • e + p.2 • J e
def frameInv (c e : Plane) (x : Plane) : ℝ × ℝ := (inner ℝ (x - c) e, inner ℝ (x - c) (J e))
lemma frameInv_frame {c e : Plane} (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    frameInv c e (frame c e p) = p := by
  have h1 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have h2 : inner ℝ (J e) (J e) = 1 := by rw [inner_J_J, h1]
  simp only [frameInv, frame]
  rw [show c + p.1 • e + p.2 • J e - c = p.1 • e + p.2 • J e by abel]
  ext <;> simp [inner_add_left, inner_smul_left, inner_J_self, inner_self_J, he, norm_J]
lemma frame_frameInv {c e : Plane} (he : ‖e‖ = 1) (x : Plane) :
    frame c e (frameInv c e x) = x := by
  simp only [frame, frameInv]
  rw [add_assoc, ← decomp_frame he (x - c)]
  abel
def frameEquiv (c e : Plane) (he : ‖e‖ = 1) : ℝ × ℝ ≃ᵐ Plane where
  toFun := frame c e
  invFun := frameInv c e
  left_inv := frameInv_frame he
  right_inv := frame_frameInv he
  measurable_toFun := by
    change Measurable (fun p : ℝ × ℝ => c + p.1 • e + p.2 • J e); fun_prop
  measurable_invFun := by
    unfold frameInv
    exact (Continuous.prodMk ((continuous_id.sub continuous_const).inner continuous_const)
      ((continuous_id.sub continuous_const).inner continuous_const)).measurable
@[simp] lemma frameEquiv_apply (c e : Plane) (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    frameEquiv c e he p = frame c e p := rfl
def rotLin (e : Plane) : Plane →ₗ[ℝ] Plane where
  toFun x := x 0 • e + x 1 • J e
  map_add' x y := by simp [add_smul]; abel
  map_smul' a x := by simp [smul_add, smul_smul]
namespace Plank
def mid (P : Plank) : ℝ := (P.a + P.b) / 2
def centerLine (P : Plank) : Set Plane := {x | inner ℝ x P.n = P.mid}
def ang (P Q : Plank) : ℝ := Real.arccos |inner ℝ P.n Q.n|
end Plank
section Families
variable {ι : Type*} [Fintype ι]
open Classical in
/-- The counting function `M_𝒫(x) = #{i : x ∈ P_i}` of an indexed family. -/
def countF (P : ι → Plank) (x : Plane) : ℕ :=
  (Finset.univ.filter fun i => x ∈ (P i).carrier).card
def excessF (P : ι → Plank) : ℝ≥0∞ := ∫⁻ x in unitDisk, ((countF P x : ℝ≥0∞) - 1)
def holeF (P : ι → Plank) : Set Plane := unitDisk \ ⋃ i, (P i).carrier
end Families
end Annulus
end


