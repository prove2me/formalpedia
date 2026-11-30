-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.pushEntropy_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:09:18.764084+00:00
-- url     : https://prove2.me/submissions/d27b5765-ac70-4139-a915-d1365131478d

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {ι ι' α : Type*}
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution [DecidableEq ι'] [DecidableEq α] {Ω : Finset ι} {p : ι → ℝ}
    {p' : ι' → ℝ} (e : ι → ι') (he : Set.InjOn e Ω) (hp : ∀ i ∈ Ω, p' (e i) = p i)
    (φ : ι' → α) :
    pushEntropy Ω p (fun i => φ (e i)) = pushEntropy (Ω.image e) p' φ := by
  have hw : ∀ a, pushWeight Ω p (fun i => φ (e i)) a = pushWeight (Ω.image e) p' φ a := by
    intro a
    simp only [pushWeight]
    rw [Finset.filter_image, Finset.sum_image (fun x hx y hy hxy =>
      he (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)]
    exact Finset.sum_congr rfl fun i hi => (hp i (Finset.mem_filter.mp hi).1).symm
  have himg : Ω.image (fun i => φ (e i)) = (Ω.image e).image φ := by
    rw [Finset.image_image]; rfl
  simp only [pushEntropy, himg]
  exact Finset.sum_congr rfl fun a _ => by rw [hw a]
end SumsDifferences.CoupledEntropy
