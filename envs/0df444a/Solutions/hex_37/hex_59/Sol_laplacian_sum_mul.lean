-- Prove2me | solution 1 for laplacian_sum_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:14.736906+00:00
-- url     : https://prove2.me/submissions/167b6b54-e75d-4242-a90c-adaa9ede5b69

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℂ → ℝ) {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) :
    Laplacian.laplacian (fun x => ∑ i ∈ s, c i * f i x) z =
      ∑ i ∈ s, c i * Laplacian.laplacian (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  | insert a s ha ih =>
    have hfa : ContDiffAt ℝ 2 (f a) z := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 : ContDiffAt ℝ 2 (fun x => c a * f a x) z := contDiffAt_const.mul hfa
    have h2 : ContDiffAt ℝ 2 (fun x => ∑ i ∈ s, c i * f i x) z :=
      ContDiffAt.sum fun i hi => contDiffAt_const.mul (hs i hi)
    have hsplit : (fun x => ∑ i ∈ insert a s, c i * f i x) =
        (fun x => c a * f a x) + (fun x => ∑ i ∈ s, c i * f i x) := by
      funext x; simp [Finset.sum_insert ha]
    rw [hsplit, h1.laplacian_add h2, Finset.sum_insert ha, ih hs]
    have : (fun x => c a * f a x) = c a • f a := by funext x; simp
    rw [this, InnerProductSpace.laplacian_smul _ hfa]
    simp
