-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.orthonormal_card_bound_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:46.788041+00:00
-- url     : https://prove2.me/submissions/8b41d59b-be33-4522-a310-54ac4350d194

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.SpectralDiscrete
theorem _root_.solution {K : Set H} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ {j : ℕ} {e : Fin j → H}, Orthonormal ℝ e →
      (∀ i, e i ∈ K) → j ≤ N := by
  classical
  obtain ⟨t, _, ht, hcover⟩ := hK.finite_cover_balls (by norm_num : (0 : ℝ) < 1 / 2)
  letI : Fintype t := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  intro j e he heK
  have hcenter : ∀ i : Fin j, ∃ y : t, dist (e i) (y : H) < 1 / 2 := by
    intro i
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp (hcover (heK i))
    exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hball⟩
  choose g hg using hcenter
  have hgInjective : Function.Injective g := by
    intro i l hil
    by_contra hne
    have hleft : dist (e i) (g i : H) < 1 / 2 := hg i
    have hright : dist (g i : H) (e l) < 1 / 2 := by
      rw [hil, dist_comm]
      exact hg l
    have hdist : dist (e i) (e l) < 1 := by
      have htriangle := dist_triangle (e i) (g i : H) (e l)
      linarith
    have hsquared : dist (e i) (e l) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, he.norm_eq_one i,
        he.norm_eq_one l, he.inner_eq_zero hne]
      norm_num
    have hnonneg : 0 ≤ dist (e i) (e l) := dist_nonneg
    nlinarith
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hgInjective
end PolyaBridge.SpectralDiscrete
