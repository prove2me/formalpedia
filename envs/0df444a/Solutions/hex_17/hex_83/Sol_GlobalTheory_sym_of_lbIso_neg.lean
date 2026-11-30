-- Prove2me | solution 1 for GlobalTheory.sym_of_lbIso_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:25.747038+00:00
-- url     : https://prove2.me/submissions/b79db3be-2da3-4361-9166-750c59a87449

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
    (h : LBIso L (L.pull (GrpObj.inv : A ⟶ A).left)) : Out.Sym A L := by
  obtain ⟨w, hw⟩ := h
  intro s
  refine ⟨⊤, trivial, ?_⟩
  have le : ∀ j : Fin 2 → L.ι, LB.wchart L (![(A.hom ⁻¹ᵁ ⊤).ι ≫ (GrpObj.inv : A ⟶ A).left, (A.hom ⁻¹ᵁ ⊤).ι] : Fin 2 → _) j ≤
      (A.hom ⁻¹ᵁ ⊤).ι ⁻¹ᵁ ((L.pull (GrpObj.inv : A ⟶ A).left).U (fun _ => j 0) ⊓ L.U (j 1)) := fun j y hy =>
    ⟨mem_pull.2 (Set.mem_iInter.1 hy 0), Set.mem_iInter.1 hy 1⟩
  refine gen_chartPull (h := (A.hom ⁻¹ᵁ ⊤).ι) (A := LB.div (L.pull (GrpObj.inv : A ⟶ A).left) L)
    ⟨fun j => (fun _ => j 0, j 1), le, fun y j j' hj hj' => ?_⟩ w hw
  refine (gm_linComb L _ _ (𝟙 _) y j j' hj hj').trans (Eq.trans ?_
    (gm_div L (L.pull (GrpObj.inv : A ⟶ A).left) (A.hom ⁻¹ᵁ ⊤).ι y (fun _ => j 0, j 1) (fun _ => j' 0, j' 1)
      ⟨le j hj, le j' hj'⟩).symm)
  refine (Fin.prod_univ_two _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine Eq.trans ?_ (gm_pull_g L _ _ y (fun _ => j 0) (fun _ => j' 0) (le j hj).1 (le j' hj').1).symm
    rw [Category.id_comp]
    exact zpow_one _
  · rw [Category.id_comp]
    exact zpow_neg_one _
end GlobalTheory
