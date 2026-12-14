-- Prove2me | solution 1 for PerishableInventory.packing_reversal
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:46.204072+00:00
-- url     : https://prove2.me/submissions/0e1022cb-faf4-447c-99b8-a10c3bef8869

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Prove2Me item `PerishableInventory.packing_reversal`.
Reversing the demands maps the window starting at `i` to the window starting at `n - m - i`,
with the same demands, so the surpluses agree; this map is an involution of the collections of
disjoint complete windows, so the two packings are suprema of the same set. The expiry part
then follows from `fifo_expiry_eq_packing`. -/

/-- The window starting at `i` of the reversed demands has the surplus of the window starting
at `n - m - i` of the original demands. -/
lemma rb_ws_rev (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (i : ℕ) (hi : i + m ≤ n) :
    windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i =
      windowSurplus m d (fun _ => s) (n - m - i) := by
  unfold windowSurplus
  congr 1
  rw [← Finset.sum_range_reflect (fun j => d (n - m - i + j)) m]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  show d (n - 1 - (i + j)) = d (n - m - i + (m - 1 - j))
  congr 1
  omega

/-- The reflection `i ↦ n - m - i` maps window collections to window collections. -/
lemma rb_wc_image (m n : ℕ) (J : Finset ℕ) (hJ : J ∈ windowCollections m n) :
    J.image (fun i => n - m - i) ∈ windowCollections m n := by
  obtain ⟨h1, h2⟩ := hJ
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [Finset.mem_image] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    have := h1 a ha
    omega
  · rw [Finset.mem_image] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl⟩ := hj
    have ha' := h1 a ha
    have hb' := h1 b hb
    have hba : b < a := by omega
    have := h2 b hb a ha hba
    omega

lemma rb_inj (m n : ℕ) (J : Finset ℕ) (hJ : J ∈ windowCollections m n) :
    Set.InjOn (fun i => n - m - i) (J : Set ℕ) := by
  intro a ha b hb hab
  have ha' := hJ.1 a ha
  have hb' := hJ.1 b hb
  simp only at hab
  omega

/-- Sum over the reflected collection. -/
lemma rb_sum_image (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (J : Finset ℕ)
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m d (fun _ => s) i := by
  rw [Finset.sum_image (rb_inj m n J hJ)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := hJ.1 i hi
  rw [rb_ws_rev m n d s (n - m - i) (by omega)]
  congr 1
  omega

lemma rb_sum_image' (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (J : Finset ℕ)
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m d (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i := by
  rw [Finset.sum_image (rb_inj m n J hJ)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := hJ.1 i hi
  rw [rb_ws_rev m n d s i hi']

lemma rb_packing_rev (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    packing m n d (fun _ => s) = packing m n (fun k => d (n - 1 - k)) (fun _ => s) := by
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J.image (fun i => n - m - i), rb_wc_image m n J hJ,
      (rb_sum_image m n d s J hJ).symm⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J.image (fun i => n - m - i), rb_wc_image m n J hJ,
      (rb_sum_image' m n d s J hJ).symm⟩

theorem solution (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    packing m n d (fun _ => s) = packing m n (fun k => d (n - 1 - k)) (fun _ => s) ∧
      ((∀ k, 0 ≤ d k) → 0 ≤ s →
        ∑ t ∈ Finset.range n, expiry m d (fun _ => s) t =
          ∑ t ∈ Finset.range n, expiry m (fun k => d (n - 1 - k)) (fun _ => s) t) := by
  refine ⟨rb_packing_rev m n d s, fun hd hs => ?_⟩
  rw [fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) n,
    fifo_expiry_eq_packing m hm (fun k => d (n - 1 - k)) (fun _ => s) (fun k => hd _)
      (fun _ => hs) n]
  exact rb_packing_rev m n d s
