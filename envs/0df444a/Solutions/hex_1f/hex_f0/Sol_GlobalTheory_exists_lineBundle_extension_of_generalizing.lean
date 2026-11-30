-- Prove2me | solution 1 for GlobalTheory.exists_lineBundle_extension_of_generalizing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:09:21.642836+00:00
-- url     : https://prove2.me/submissions/18fe88e6-bf37-4afa-8f7f-c90cf0ace16d

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_7d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRigidifiedExtensionOfGenericFibre
import Theorems.hex_7b.hex_10.Thm_GlobalTheory_GenericFibreExtend_exists_specializes_of_mem_closure
import Theorems.hex_0e.hex_ae.Thm_P2M_GlobalTheory_GenericFibreExtend_exists_equations__30cadeef183e
import Theorems.hex_a6.hex_fe.Thm_P2M_GlobalTheory_GenericFibreExtend_isGen_of_equations__95bde6d1770b
import Theorems.hex_df.hex_59.Thm_GlobalTheory_GenericFibreExtend_unitMap_mem_iff
import Theorems.hex_ca.hex_c9.Thm_GlobalTheory_GenericFibreExtend_unitMap_surjective
import Theorems.hex_3d.hex_28.Thm_GlobalTheory_GenericFibreExtend_unitVal_pull
import Theorems.hex_70.hex_04.Thm_GlobalTheory_GenericFibreExtend_isOpen_localUnits
import Theorems.hex_17.hex_1b.Thm_GlobalTheory_ExtendLineBundle_exists_compatible_cover
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_60.hex_9e.Thm_GlobalTheory_ExtendLineBundle_unitVal_mem
import Theorems.hex_c6.hex_34.Thm_GlobalTheory_ExtendLineBundle_unitVal_res
import Theorems.hex_ae.hex_a3.Thm_GlobalTheory_ExtendLineBundle_unit_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ExtendLineBundle
noncomputable section
open GlobalTheory
open GenericFibreExtend
namespace GlobalTheory
theorem _root_.solution (X Y : Scheme.{0}) [IsIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian X] [CompactSpace X] (j : Y ⟶ X) [IsPreimmersion j]
    (hj : GeneralizingMap j)
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) (L : LB Y) (hL : L.IsLB) :
    ∃ L' : LB X, L'.IsLB ∧ LBIso (L'.pull j) L := by
  have : IsNoetherian X := {}
  have hη : j (genericPoint Y) ⤳ genericPoint X := by
    obtain ⟨y, -, hy⟩ := hj (genericPoint_specializes (j (genericPoint Y)))
    rw [← hy]
    exact (genericPoint_specializes y).map j.continuous
  have : NoetherianSpace Y := j.isEmbedding.isInducing.noetherianSpace
  obtain ⟨f', hf'⟩ := exists_equations' L hL
  choose f hf using fun i => unitMap_surjective j hη (f' i)
  have hfu : ∀ i k y, y ∈ L.U i → y ∈ L.U k → f i / f k ∈ localUnits (j y) := fun i k y hi hk => by
    rw [← unitMap_mem_iff j hη, map_div, hf, hf,
      ← hf' i k (genericPoint_mem hi) (genericPoint_mem hk)]
    exact unitVal_mem (U := L.U i ⊓ L.U k) ⟨hi, hk⟩ _
  choose V hVo hV using fun i => j.isEmbedding.isInducing.isOpen_iff.1 (L.U i).isOpen
  have hV' : ∀ i y, j y ∈ V i ↔ y ∈ L.U i := fun i y => Set.ext_iff.1 (hV i) y
  obtain ⟨ι, hι⟩ := (NoetherianSpace.isCompact (Set.univ : Set Y)).elim_finite_subcover
    (fun i => (L.U i : Set Y)) (fun i => (L.U i).isOpen) (fun y _ => by
      have : y ∈ ⨆ i, L.U i := hL.cover ▸ trivial
      exact Set.mem_iUnion.2 (Opens.mem_iSup.1 this))
  let Z : ι × ι → Set X := fun p => (V p.1 ∩ V p.2) ∩ {x : X | f p.1 / f p.2 ∈ localUnits x}ᶜ
  let W : Set X := ⋂ p, (closure (Z p))ᶜ
  have hWo : IsOpen W := isOpen_iInter_of_finite fun p => isClosed_closure.isOpen_compl
  have hW : ∀ y, j y ∈ W := fun y => Set.mem_iInter.2 fun p hp => by
    obtain ⟨z, hz, hzy⟩ := exists_specializes_of_mem_closure ((hVo _).inter (hVo _))
      (isOpen_localUnits _).isClosed_compl hp
    obtain ⟨y', -, rfl⟩ := hj hzy
    exact hz.2 (hfu _ _ y' ((hV' _ _).1 hz.1.1) ((hV' _ _).1 hz.1.2))
  obtain ⟨T, h₀, hT, hc⟩ := exists_compatible_cover hX
    (T₀ := Set.range fun i : ι => ((⟨V i ∩ W, (hVo i).inter hWo⟩ : X.Opens), f i)) (by
      rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ x hi hk
      by_contra h
      exact Set.mem_iInter.1 hi.2 (i, k) (subset_closure ⟨⟨hi.1, hk.1⟩, h⟩))
  choose g hg using fun p q : T => exists_unit (U := p.1.1 ⊓ q.1.1) (t := p.1.2 / q.1.2)
    fun y hy => hT _ p.2 _ q.2 y hy.1 hy.2
  let L' : LB X := ⟨T, fun p => p.1.1, g⟩
  choose s hs using fun p : L.ι × (PUnit → T) => exists_unit
    (U := L.U p.1 ⊓ LB.wchart L' (fun _ => j) p.2)
    (t := f' p.1 / unitMap j hη (p.2 ⟨⟩).1.2) fun y hy => by
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (hι (Set.mem_univ y))
      rw [← hf, ← map_div, unitMap_mem_iff]
      have := mul_mem (hfu p.1 i y hy.1 hyi) (hT _ (h₀ ⟨⟨i, hi⟩, rfl⟩) _ (p.2 ⟨⟩).2 (j y)
        ⟨(hV' _ _).2 hyi, hW y⟩ (LB.wchart_le L' (fun _ => j) p.2 ⟨⟩ hy.2))
      rwa [div_mul_div_cancel] at this
  refine ⟨L', ⟨?_, fun p => ExtendLineBundle.unit_ext fun h => ?_,
    fun p q r => ExtendLineBundle.unit_ext fun h => ?_⟩,
    ⟨s⟩, isGen_of_equations' L (L'.pull j) f' (fun p => unitMap j hη (p ⟨⟩).1.2) hf'
      (fun p q hp hq => ?_) s hs⟩
  · refine top_unique fun x _ => ?_
    obtain ⟨p, hp, hx⟩ := hc x
    exact Opens.mem_iSup.2 ⟨⟨p, hp⟩, hx⟩
  · rw [unitVal_res _ h, map_one]
    exact (hg p p ⟨h, h⟩).trans (div_self' _)
  · rw [map_mul, unitVal_res _ h, unitVal_res _ h, unitVal_res _ h]
    exact (congrArg₂ (· * ·) (hg p q h.1) (hg q r ⟨h.1.2, h.2⟩)).trans
      ((div_mul_div_cancel _ _ _).trans (hg p r ⟨h.1.1, h.2⟩).symm)
  · refine (unitVal_pull j hη L' p q ⟨hp, hq⟩).trans ?_
    rw [← map_div]
    refine congrArg _ (hg (p ⟨⟩) (q ⟨⟩) (genericPoint_mem (x := j (genericPoint Y)) ?_))
    exact ⟨LB.wchart_le L' (fun _ => j) p ⟨⟩ hp, LB.wchart_le L' (fun _ => j) q ⟨⟩ hq⟩
end GlobalTheory
