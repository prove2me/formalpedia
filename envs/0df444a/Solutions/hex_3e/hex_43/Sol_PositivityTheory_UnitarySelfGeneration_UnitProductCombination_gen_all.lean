-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.UnitProductCombination.gen_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:49:58.40077+00:00
-- url     : https://prove2.me/submissions/d43d014f-c252-44c2-9da2-6a86f98cb078

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
import Theorems.hex_98.hex_39.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_exists_genTriv
import Theorems.hex_fe.hex_20.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_hasDiv
import Theorems.hex_6c.hex_00.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_nonzero_of_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination
namespace PositivityTheory.UnitarySelfGeneration.UnitProductCombination
theorem _root_.solution {K V Ω : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [Field Ω] [Algebra K Ω] (M : RatModel (𝓞 K) Ω) (H : LB M.Z) (hH : H.IsLB)
    (ev : V →ₗ[K] Ω) (W : Submodule (𝓞 K) V) (s : W → H.Sec)
    (hr : ∀ (w w' : W) i, (H.U i : Set M.Z).Nonempty →
      ev w * valF M.pt (H.U i) ((s w').f i) = ev w' * valF M.pt (H.U i) ((s w).f i))
    (hb : ⨆ w, nonzeroLocus (s w) = ⊤) (hev : ev ≠ 0) (hW : Submodule.span K (W : Set V) = ⊤)
    {n : ℕ} (gw : Fin n → W) (hg : Submodule.span (𝓞 K) (Set.range fun k => (gw k : V)) = W) :
    ∃ e : H.ι → Ω, M.GenTriv H e ∧ (∀ w : W, M.HasVal e (s w) (ev w)) ∧ ⨆ k, nonzeroLocus (s (gw k)) = ⊤ ∧
      M.HasDiv fun k => ev (gw k) := by
  have ht : ∃ w : W, ev w ≠ 0 := by
    by_contra h
    refine hev (LinearMap.ext_on hW fun v hv => ?_)
    by_contra h'
    exact h ⟨⟨v, hv⟩, h'⟩
  obtain ⟨e, he, hv⟩ := exists_genTriv s (fun w : W => ev w) hr hb ht
  have hs := nonzero_of_comb hv hb gw fun w => by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 K)).1 (hg.ge w.2)
    refine ⟨a, ?_⟩
    rw [← ha, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← algebraMap_smul K (a k), map_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  exact ⟨e, he, hv, hs, hasDiv hH he (fun k => hv (gw k)) hs⟩
end PositivityTheory.UnitarySelfGeneration.UnitProductCombination
