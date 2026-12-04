-- Prove2me | Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOne
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:54.285078+00:00
-- url     : https://prove2.me/theorems/9c58390b-3d6f-5689-b7d9-36460ed589d4
-- title:
--   Finrank Principal Polarisation Section Module Le One
-- statement:
--   Definitions and structural lemmas for Finrank Principal Polarisation Section Module Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FinrankPrincipalPolarisationSectionModuleLeOne.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_42.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyZeroEquivSections
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_68.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProdStatement
import Definitions.hex_74.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechCohomologyFinrankStatement
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
namespace GlobalTheory.PrincipalSections
noncomputable def chartTwInv {X Y : Scheme.{0}} (L : LB X) (a b : Y ⟶ X) :
    ChartPull (tw (L.pull a) ((pw L (-1)).pull b) 1)
      (LB.LinComb L (K := Fin 2) ![a, b] ![1, -1]) (𝟙 Y) :=
  have le : ∀ p : (PUnit → L.ι) × (PUnit → L.ι), (tw (L.pull a) ((pw L (-1)).pull b) 1).U p ≤
      LB.wchart L ![a, b] ![p.1 PUnit.unit, p.2 PUnit.unit] := fun p y hy =>
    Set.mem_iInter.2 (Fin.forall_fin_two.2
      ⟨Set.mem_iInter.1 hy.1 PUnit.unit, Set.mem_iInter.1 hy.2 PUnit.unit⟩)
  { idx := fun p => ![p.1 PUnit.unit, p.2 PUnit.unit]
    le := le
    g := fun y p q hp hq => by
      refine Eq.trans ?_ (gm_linComb L _ _ (𝟙 Y) y _ _ (le p hp) (le q hq)).symm
      have e₁ := gm_pull_g L a (𝟙 Y) y p.1 q.1 hp.1 hq.1
      have e₂ := (gm_pull_g (pw L (-1)) b (𝟙 Y) y p.2 q.2 hp.2 hq.2).trans (map_zpow _ _ (-1 : ℤ))
      have e₃ : gm (𝟙 Y) y _ ((pw ((pw L (-1)).pull b) (-1)).g p.2 q.2) =
          (gm (𝟙 Y) y _ (((pw L (-1)).pull b).g p.2 q.2)) ^ (-1 : ℤ) := map_zpow _ _ _
      refine ((gm_div (pw ((pw L (-1)).pull b) (-1)) (L.pull a) (𝟙 Y) y p q ⟨hp, hq⟩).trans
        (congrArg₂ (fun u v => u * v⁻¹) e₁ (e₃.trans (congrArg (· ^ (-1 : ℤ)) e₂)))).trans ?_
      rw [Fin.prod_univ_two]
      refine congrArg₂ (· * ·) (zpow_one _).symm ?_
      rw [zpow_neg_one, inv_inv]
      rfl }
noncomputable def chartPullOne {X Y : Scheme.{0}} (L : LB X) (a : Y ⟶ X) :
    ChartPull (L.pull a) (LB.LinComb L (K := Fin 1) (fun _ => a) (fun _ => 1)) (𝟙 Y) :=
  have le : ∀ p : PUnit → L.ι, (L.pull a).U p ≤
      LB.wchart L (fun _ : Fin 1 => a) (fun _ => p PUnit.unit) := fun _ _ hy =>
    Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy PUnit.unit
  { idx := fun p _ => p PUnit.unit
    le := le
    g := fun y p q hp hq => by
      refine (gm_pull_g L a (𝟙 Y) y p q hp hq).trans
        (Eq.trans ?_ (gm_linComb L _ _ (𝟙 Y) y _ _ (le p hp) (le q hq)).symm)
      rw [Fin.prod_univ_one, zpow_one] }
end GlobalTheory.PrincipalSections


