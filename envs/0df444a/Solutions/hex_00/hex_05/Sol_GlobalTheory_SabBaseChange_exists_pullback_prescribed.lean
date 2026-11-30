-- Prove2me | solution 1 for GlobalTheory.SabBaseChange.exists_pullback_prescribed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:08:54.89808+00:00
-- url     : https://prove2.me/submissions/1415d001-98dc-4cd9-9cdf-e498de4d6e29

import Mathlib
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_59.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRigidifiedIso
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSymmetricIffExistsGen
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_e6.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsPullbackPrescribed
import Theorems.hex_85.hex_cf.Thm_GlobalTheory_SabBaseChange_lbIso_cube
import Theorems.hex_1c.hex_9b.Thm_GlobalTheory_SabBaseChange_cube_isLB
import Theorems.hex_60.hex_b8.Thm_GlobalTheory_Unif_RigidifyIso_exists_rigidified_iso
import Theorems.hex_e5.hex_67.Thm_GlobalTheory_cubical_symmetry_transport
import Theorems.hex_fa.hex_db.Thm_GlobalTheory_isSymmetric_iff_exists_gen
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SabBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.SabBaseChange
theorem _root_.solution {S S' : Scheme.{0}} (f : S' ⟶ S) (t : SAB H S)
    (PP' : RigLB ((Over.pullback f).obj t.G))
    (hw : ∃ w : LB.Iso PP'.L (t.PP.L.pull (pullback.fst t.G.hom f)), w.IsGen) :
    ∃ (cub : CubicalStr _ PP') (sym : PP'.IsSymmetric) (adj : _) (prim : _)
      (m : SABMap ⟨(Over.pullback f).obj t.G, IsSemiAbelian.pullback f t.G t.semi, OAct.pullback f t.G t.act, PP', cub,
        sym, adj, prim⟩ t f), m.φ = pullback.fst t.G.hom f := by
  have h := isGrpPullback_pullback t.G f
  obtain ⟨P₀, c₀, s₀, adj₀, prim₀, m₀, hm₀⟩ := sabPull Out.CubePf.cubePull f t
  have hP : (t.PP.L.pull (pullback.fst t.G.hom f)).IsLB := DVR.linComb_isLB _ t.PP.isLB _ _
  have i₀ : LBIso P₀.L (t.PP.L.pull (pullback.fst t.G.hom f)) := by
    obtain ⟨w, hw, -⟩ := m₀.lin
    rw [← hm₀]; exact ⟨w, hw⟩
  have i : LBIso PP'.L P₀.L := LBIso.trans PP'.isLB hP P₀.isLB hw i₀.symm
  obtain ⟨w, hg, hr⟩ := GlobalTheory.Unif.RigidifyIso.exists_rigidified_iso S S' f t.G _ _ (cubeMapOf h).e_comm t.PP PP' hw
  obtain ⟨s, hs, hs'⟩ := (GlobalTheory.isSymmetric_iff_exists_gen S t.G t.PP).1 t.sym
  obtain ⟨c', s', h₁, h₂, h₃, -⟩ :=
    GlobalTheory.cubical_symmetry_transport S S' f t.G _ _ h t.PP PP' w (cubeMapOf h).e_comm hg hr t.cub s hs hs'
  refine ⟨c', (GlobalTheory.isSymmetric_iff_exists_gen S' _ PP').2 ⟨s', h₁, h₂⟩, fun a => ?_, ?_,
    ⟨cubeMapOf h, h, rfl, fun a => pullback.lift_fst _ _ _, w, hg, hr, ?_⟩, rfl⟩
  · exact LBIso.trans (cube_isLB _ PP'.isLB) (cube_isLB _ P₀.isLB) (cube_isLB _ PP'.isLB)
      (LBIso.trans (cube_isLB _ PP'.isLB) (cube_isLB _ P₀.isLB) (cube_isLB _ P₀.isLB) (lbIso_cube _ i) (adj₀ a))
      (lbIso_cube _ i.symm)
  · exact LBIso.trans PP'.isLB (cube_isLB _ P₀.isLB) (cube_isLB _ PP'.isLB)
      (LBIso.trans PP'.isLB P₀.isLB (cube_isLB _ P₀.isLB) i prim₀) (lbIso_cube _ i.symm)
  · exact (maps_iff w _ (thφ t.G (x3 t.G)) _ c'.t t.cub.t (cubeMapOf h).F3 _ ((cubeMapOf h).theta_le t.PP.L)
      (fun _ => rfl)).2 h₃
end GlobalTheory.SabBaseChange
