-- Prove2me | solution 1 for GlobalTheory.DegActCompare.psiW0_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:07:06.657805+00:00
-- url     : https://prove2.me/submissions/caf086af-77e9-437c-a70e-f4523e919a0f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Theorems.hex_e7.hex_6b.Thm_GlobalTheory_DegActCompare_through_conditions
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_DegActCompare_prod_graph
import Theorems.hex_3d.hex_74.Thm_GlobalTheory_DegActCompare_prod_four
import Theorems.hex_cb.hex_a9.Thm_GlobalTheory_DegActCompare_prod_rigB
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DegActCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R]
variable {O : Type} [CommRing O] [StarRing O] {D : DegPre R} [Module O D.X]
namespace GlobalTheory.DegActCompare
theorem _root_.solution (oa : D.OAct O) (w : O) : TraceFormTwistIso D oa w ↔ TorusGraphMaps.PsiThrough oa w := by
  have hr : (rigB D).IsGen := DVR.pullGen_isGen _ _ _ _ D.rig_gen _
  constructor
  · rintro ⟨u, hu, n, hψ⟩
    obtain ⟨v, hv, e⟩ := exists_gen D.P.isLB (φ' := TorusGraphMaps.graphφ D.P.A (oa.onB.act w)) (ε' := TorusGraphMaps.graphε)
      (fun U _ h => by
        refine (DVR.prod_sum₂ (K := Fin 4) (K' := PUnit) (U := U) _ (prod_four _ h)
          (DVR.prod_neg _ _ (prod_rigB h))).trans ?_
        rw [prod_graph]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
        module)
      (LB.mulGen D.P.L _ _ _ _ u (LB.invGen D.P.L _ _ (rigB D)))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ hu (DVR.invGen_isGen _ _ _ _ hr))
    have k := through_conditions oa w u v fun Z r z J hJ => by
      rw [e Z r z J hJ, val_mul hJ, val_inv, val_pull hJ, inv_mul_cancel_right]
    exact ⟨v, ⟨hv, k.1.1 n⟩, fun y => (k.2 y).1 (hψ y)⟩
  · rintro ⟨v, ⟨hv, n⟩, hψ⟩
    obtain ⟨u, hu, e⟩ := exists_gen D.P.isLB (K' := Fin 4)
      (φ' := ![(padd D.P.A (𝟙 _) (oa.onB.act w)).left, 𝟙 D.P.A.left, (oa.onB.act w).left,
        (toUnit D.P.A ≫ η[D.P.A]).left]) (ε' := ![1, -2, -1, 2])
      (fun U _ h => by
        refine (DVR.prod_sum₂ (K := Fin 5) (K' := PUnit) (U := U) _ (prod_graph _ h) (prod_rigB h)).trans ?_
        rw [prod_four]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
        module)
      (LB.mulGen D.P.L _ _ _ _ v (rigB D)) (DVR.mulGen_isGen _ _ _ _ _ _ _ hv hr)
    have k := through_conditions oa w u v fun Z r z J hJ => by
      rw [e Z r z J hJ, val_mul hJ, val_pull hJ]
    exact ⟨u, hu, k.1.2 n, fun y => (k.2 y).2 (hψ y)⟩
end GlobalTheory.DegActCompare
