-- Prove2me | solution 1 for UnitaryProducts.Gauge.exists_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:07.969059+00:00
-- url     : https://prove2.me/submissions/bb85e9d3-17d0-4f6e-861d-7f28464bfc78

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
namespace Gauge
theorem _root_.solution {H : ℝ → 𝕄} {φ : ℝ → ℝ} {a b : ℝ}
    (hg : Gauge H φ a b) {l : Filter ℝ} [NeBot l] {v : ℝ}
    (hs : ∀ᶠ x in l, x ∈ Icc a b) (hv : Tendsto φ l (𝓝 v)) :
    ∃ M, Tendsto H l (𝓝 M) := by
  -- Matrices form a complete space, so it suffices that `H` is Cauchy along `l`: eventually
  -- φ is within ε/2 of v, and ‖H x - H y‖ ≤ |φ x - φ y| < ε there.
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  let S := {x | x ∈ Icc a b ∧ dist (φ x) v < ε / 2}
  have hS : S ∈ l := hs.and (hv.eventually (Metric.ball_mem_nhds v (half_pos hε)))
  refine ⟨H '' S, Filter.mem_map.mpr (Filter.mem_of_superset hS (fun x hx ↦ ⟨x, hx, rfl⟩)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hxy : dist (H x) (H y) ≤ dist (φ x) (φ y) := by
    rcases le_total x y with h | h
    · rw [dist_comm (H x), dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hg.1 hx.1
      hy.1 h)), neg_sub]
      exact hg.2 x hx.1 y hy.1 h
    · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg.1 hy.1 hx.1 h))]
      exact hg.2 y hy.1 x hx.1 h
  exact (hxy.trans (dist_triangle_right _ _ _)).trans_lt
    ((add_lt_add hx.2 hy.2).trans_eq (add_halves ε))
end Gauge
end UnitaryProducts
