-- Prove2me | solution 1 for GlobalTheory.ExpUnique.eventually_eq_of_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:52:31.084055+00:00
-- url     : https://prove2.me/submissions/f8a79d72-8bb2-4d2a-b167-aaca7aa77367

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueRealLinearOfEventuallyAddModDiscrete
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking
import Theorems.hex_22.hex_b2.Thm_GlobalTheory_ExpUnique_point_ext
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.ExpUnique
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.ExpUnique
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {X : Scheme.{0}}
    {e e' : V → (Sp ℂ ⟶ X)} (he : IsHolTo Set.univ e) (he' : IsHolTo Set.univ e') (h0 : e' 0 = e 0) :
    ∀ᶠ p : V × V in 𝓝 0, p ∈ closure {p : V × V | e' p.1 = e p.2} → e' p.1 = e p.2 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (e 0 (default : PrimeSpectrum ℂ))) isOpen_univ
  have hx0 : ⊤ ≤ e 0 ⁻¹ᵁ U := (top_le_preimage_iff_mem _ _).2 hx
  have h1 : ∀ᶠ p : V × V in 𝓝 0, p.1 ∈ {b ∈ Set.univ | ⊤ ≤ e' b ⁻¹ᵁ U} :=
    (continuous_fst.tendsto (0 : V × V)).eventually ((he' U 0).1.mem_nhds ⟨trivial, by
      show ⊤ ≤ e' 0 ⁻¹ᵁ U
      rw [h0]; exact hx0⟩)
  have h2 : ∀ᶠ p : V × V in 𝓝 0, p.2 ∈ {b ∈ Set.univ | ⊤ ≤ e b ⁻¹ᵁ U} :=
    (continuous_snd.tendsto (0 : V × V)).eventually ((he U 0).1.mem_nhds ⟨trivial, hx0⟩)
  filter_upwards [h1, h2] with p hp1 hp2 hp
  refine point_ext hU hp1.2 hp2.2 fun f => ?_
  have c1 := ((he' U f).2.differentiableAt ((he' U f).1.mem_nhds hp1)).continuousAt
  have c2 := ((he U f).2.differentiableAt ((he U f).1.mem_nhds hp2)).continuousAt
  refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝 p) (c1.tendsto.comp (continuous_fst.tendsto p))
    (c2.tendsto.comp (continuous_snd.tendsto p)) ((mem_closure_iff_frequently.1 hp).mono fun r (hr : _ = _) => ?_)
  show valAt' (e' r.1) U f = valAt' (e r.2) U f
  rw [hr]
end GlobalTheory.ExpUnique
