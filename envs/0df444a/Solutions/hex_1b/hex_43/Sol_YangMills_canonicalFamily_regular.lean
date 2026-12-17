-- Prove2me | solution 1 for YangMills.canonicalFamily_regular
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T06:18:00.604834+00:00
-- url     : https://prove2.me/submissions/d3863840-f8b0-429e-8429-f284e2bab483

import Mathlib
import Definitions.hex_80.hex_76.Def_YM_canonicalFamily

open Filter

namespace YMRegAux
open YangMills

/-- Conjugation does not change the trace of the underlying matrix. -/
theorem trace_conj {g : GaugeGroup} (a b : g.image) :
    (a * b * a⁻¹).val.val.trace = b.val.val.trace := by
  have h : (a * b * a⁻¹).val.val = a.val.val * b.val.val * (a⁻¹).val.val := rfl
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 : (a⁻¹).val.val * a.val.val = 1 := by
    have : ((a⁻¹ * a : g.image)).val.val = (a⁻¹).val.val * a.val.val := rfl
    rw [← this, inv_mul_cancel]; rfl
  rw [h2, Matrix.one_mul]

/-- Gauge covariance of the plaquette. -/
theorem plaquette_gauge {g : GaugeGroup} {l : ℕ+} (U : Configuration g l)
    (t : Site l → g.image) (x : Site l) (i j : Axis) :
    plaquette (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) x i j =
      t x * plaquette U x i j * (t x)⁻¹ := by
  simp only [plaquette]
  rw [add_right_comm x (Pi.single j 1) (Pi.single i 1)]
  group

theorem continuous_plaquette {g : GaugeGroup} {l : ℕ+} (x : Site l) (i j : Axis) :
    Continuous fun U : Configuration g l => plaquette U x i j := by
  unfold plaquette
  fun_prop

/-- Integer offsets cast into the lattice. -/
def castOff (l : ℕ+) (z : Axis → ℤ) : Site l := fun k => (z k : ZMod l.val)

theorem castOff_add (l : ℕ+) (z w : Axis → ℤ) :
    castOff l (z + w) = castOff l z + castOff l w := by
  funext k; simp [castOff]

theorem castOff_zero (l : ℕ+) : castOff l 0 = 0 := by
  funext k; simp [castOff]

theorem castOff_single (l : ℕ+) (i : Axis) :
    castOff l (Pi.single i 1) = Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst h; simp [castOff]
  · simp [castOff, h]

def stencil : Finset (Axis → ℤ) := Fintype.piFinset fun _ => ({0, 1, 2} : Finset ℤ)

theorem mem_stencil_sum (i j : Axis) (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (Pi.single i a + Pi.single j b : Axis → ℤ) ∈ stencil := by
  simp only [stencil, Fintype.mem_piFinset]
  intro k
  simp only [Pi.add_apply, Pi.single_apply]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> split_ifs <;> simp

end YMRegAux

open YangMills YMRegAux in
theorem solution (g : GaugeGroup) : WilsonRegularity (canonicalFamily g) := by
  have hins : ∀ N p (v : (canonicalFamily g).Token)
      (x : Site ((canonicalFamily g).period p * (canonicalFamily g).denominator N)) U,
      (canonicalFamily g).insertion N p v x U =
        (List.map (fun ij : Axis × Axis => (plaquette U x ij.1 ij.2).val.val.trace) v).prod :=
    fun _ _ _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- running coupling: beta / log (mesh⁻¹) = 1 for N ≥ 1
    refine ⟨1, one_pos, fun ε hε => ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN p
    have hpos : 0 < Real.log ((N : ℝ) + 1) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hm : (canonicalFamily g).mesh N = ((N : ℝ) + 1)⁻¹ := by
      simp [WilsonFamily.mesh, canonicalFamily]
    have hb : (canonicalFamily g).beta N p = Real.log ((N : ℝ) + 1) := rfl
    rw [hm, inv_inv, hb, div_self hpos.ne', sub_self, abs_zero]
    exact hε
  · intro N p v x
    rw [show (canonicalFamily g).insertion N p v x = fun U =>
      (List.map (fun ij : Axis × Axis => (plaquette U x ij.1 ij.2).val.val.trace) v).prod from
        funext (hins N p v x)]
    apply continuous_list_prod
    intro ij _
    have := continuous_plaquette (g := g) (l := (canonicalFamily g).period p *
      (canonicalFamily g).denominator N) x ij.1 ij.2
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp this)).matrix_trace
  · intro N p v x t U
    rw [hins, hins]
    congr 1
    apply List.map_congr_left
    intro ij _
    rw [plaquette_gauge, trace_conj]
  · intro v
    refine ⟨stencil, fun N p x => ?_⟩
    intro sites U V hUV
    rw [hins, hins]
    congr 1
    apply List.map_congr_left
    rintro ⟨i, j⟩ _
    have mem : ∀ z ∈ stencil, castOff _ z + x ∈ sites :=
      fun z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩
    have s0 : x ∈ sites := by
      have := mem (Pi.single i 0 + Pi.single j 0) (mem_stencil_sum i j 0 0 (by simp) (by simp))
      convert this using 1
      funext k
      simp only [castOff, Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_add] <;> ring
    have s1 : ∀ a : Axis, x + Pi.single a 1 ∈
sites := by
      intro a
      have := mem (Pi.single a 1 + Pi.single a 0) (mem_stencil_sum a a 1 0 (by simp) (by simp))
      convert this using 1
      funext k
      simp only [castOff, Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_add] <;> ring
    have s2 : ∀ a b : Axis, x + Pi.single a 1 + Pi.single b 1 ∈
sites := by
      intro a b
      have := mem (Pi.single a 1 + Pi.single b 1) (mem_stencil_sum a b 1 1 (by simp) (by simp))
      convert this using 1
      funext k
      simp only [castOff, Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_add] <;> ring
    have e1 : U (x, i) = V (x, i) := hUV (x, i) s0 (s1 i)
    have e2 : U (x + Pi.single i 1, j) = V (x + Pi.single i 1, j) :=
      hUV (x + Pi.single i 1, j) (s1 i) (s2 i j)
    have e3 : U (x + Pi.single j 1, i) = V (x + Pi.single j 1, i) :=
      hUV (x + Pi.single j 1, i) (s1 j) (s2 j i)
    have e4 : U (x, j) = V (x, j) := hUV (x, j) s0 (s1 j)
    unfold plaquette
    rw [e1, e2, e3, e4]
