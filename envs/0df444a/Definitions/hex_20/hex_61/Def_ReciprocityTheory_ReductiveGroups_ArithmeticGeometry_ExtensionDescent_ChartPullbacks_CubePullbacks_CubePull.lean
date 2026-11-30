-- Prove2me | Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:49:23.18882+00:00
-- url     : https://prove2.me/theorems/206194cb-2bb2-43e8-9b86-781c3f1405d3
-- title:
--   Cube Pull
-- statement:
--   Definitions and structural lemmas for Cube Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/CubePullbacks/CubePull.lean

import Definitions.hex_ab.hex_9b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_Transfer
import Definitions.hex_2b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubeFaceMiddleProjProd
import Definitions.hex_e5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_SubAddEqZeroOfEqAdd
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Theorems.hex_ae.hex_67.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_CubePf_c4p__comm_aa47ceadadb7
import Theorems.hex_06.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cocycle_sameSum
import Theorems.hex_eb.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_corr_pullAlong_sameSum
import Theorems.hex_c3.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cube_face_comm
import Theorems.hex_c2.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cube_sum_face_comm
import Theorems.hex_a1.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_face_comm
import Theorems.hex_3b.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_face_sameSum
import Theorems.hex_56.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_swap_first_two_comm
import Theorems.hex_e1.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_swap_first_two_same_sum
import Theorems.hex_4a.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_swap_last_two_comm
import Theorems.hex_f2.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_swap_last_two_same_sum
import Theorems.hex_f2.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_corr_of_eq
import Theorems.hex_9d.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_isGen_pullAlong
import Theorems.hex_b7.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_mulGen_pullAlong
import Theorems.hex_0f.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_oneGen_pullAlong
import Theorems.hex_12.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_pullGen_pullAlong
import Theorems.hex_12.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_res
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_da.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_mulGen
import Theorems.hex_a3.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_oneGen
import Theorems.hex_1b.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_pullGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.Out.CubePf
open Semi
section IdIso
open ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison (gU unit_ext gU_res)
variable {X : Scheme.{0}}
def idIsoL (L : LB X) : LB.Iso L L := ⟨fun p => L.g p.1 p.2⟩
end IdIso
variable {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [IsCommMonObj G'] [GrpObj G]
  [IsCommMonObj G] (m : CubeMap G' G)
theorem hψ2_of {Z W : Scheme.{0}} {a : Z ⟶ (G3 G').left} {h2 : Z ⟶ W} {b : W ⟶ (G3 G).left}
    (hab : a ≫ m.F3 = h2 ≫ b) (k : thK) :
    (a ≫ thφ G' (x3 G') k) ≫ m.F = h2 ≫ (b ≫ thφ G (x3 G) k) := by
  have hp := m.psum_comm k.down
  simp only [thφ] at hp ⊢
  rw [Category.assoc, hp, ← Category.assoc, hab, Category.assoc]
abbrev tP (L : RigLB G) (c : CubicalStr G L) : LB.Gen (LB.LinComb (L.L.pull m.F) (thφ G' (x3 G')) thε) :=
  GeneratorPullback.pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε (thφ G' (x3 G')) (fun I => m.psum_comm I.down) c.t
set_option maxHeartbeats 800000 in

def cubical (L : RigLB G) (c : CubicalStr G L) (hL : (L.L.pull m.F).IsLB)
    (hr : (m.rigPull L.L L.rig).IsGen) : CubicalStr G' (m.rigLB L hL hr) where
  t := tP m L c
  isGen := LBxP.isGen_pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε (thφ G' (x3 G'))
    (fun I => m.psum_comm I.down) c.t c.isGen
  face := fun i => by
    refine LBxP.corr_of_eq (LBxP.pullGen_pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε (thφ G' (x3 G'))
      (fun I => m.psum_comm I.down) c.t (faceMap G' i).left (pullbackMapSquare m) (faceMap G i).left
      (face_comm m i) (fun k => hψ2_of m (face_comm m i) k))
      (LBxP.oneGen_pullAlong L.L m.F (pullbackMapSquare m) (fun k => k.elim)).symm ?_
    exact corr_pullAlong_sameSum L.L L.isLB m.F (pullbackMapSquare m) _ _ _ _ _ _ _ _ _ _
      (LB.isGen_pullGen (L := L.L) _ _ _ c.isGen _) (LB.isGen_oneGen (L := L.L)) (c.face i)
      (face_sameSum G' i)
  cubeSymmetric_swap_first := by
    show LB.Gen.Corr (L.L.pull m.F) (thφ G' (x3 G')) thε
      (fun k => (lift (x3 G' 1) (lift (x3 G' 0) (x3 G' 2))).left ≫ thφ G' (x3 G') k) thε (tP m L c)
      (LB.pullGen (L.L.pull m.F) (thφ G' (x3 G')) thε (tP m L c) (lift (x3 G' 1) (lift (x3 G' 0) (x3 G' 2))).left)
    refine LBxP.corr_of_eq rfl (LBxP.pullGen_pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε
      (thφ G' (x3 G')) (fun I => m.psum_comm I.down) c.t (lift (x3 G' 1) (lift (x3 G' 0) (x3 G' 2))).left m.F3 (lift (x3 G 1) (lift (x3 G 0) (x3 G 2))).left (swap_first_two_comm m)
      (fun k => hψ2_of m (swap_first_two_comm m) k)) ?_
    exact corr_pullAlong_sameSum L.L L.isLB m.F m.F3 (thφ G (x3 G)) thε
      (fun k => (lift (x3 G 1) (lift (x3 G 0) (x3 G 2))).left ≫ thφ G (x3 G) k) thε (thφ G' (x3 G'))
      (fun k => (lift (x3 G' 1) (lift (x3 G' 0) (x3 G' 2))).left ≫ thφ G' (x3 G') k) (fun I => m.psum_comm I.down)
      (fun k => hψ2_of m (swap_first_two_comm m) k) c.t
      (LB.pullGen L.L (thφ G (x3 G)) thε c.t (lift (x3 G 1) (lift (x3 G 0) (x3 G 2))).left) c.isGen
      (LB.isGen_pullGen (L := L.L) _ _ _ c.isGen _) c.cubeSymmetric_swap_first (swap_first_two_same_sum G')
  cubeSymmetric_swap_last := by
    show LB.Gen.Corr (L.L.pull m.F) (thφ G' (x3 G')) thε
      (fun k => (lift (x3 G' 0) (lift (x3 G' 2) (x3 G' 1))).left ≫ thφ G' (x3 G') k) thε (tP m L c)
      (LB.pullGen (L.L.pull m.F) (thφ G' (x3 G')) thε (tP m L c) (lift (x3 G' 0) (lift (x3 G' 2) (x3 G' 1))).left)
    refine LBxP.corr_of_eq rfl (LBxP.pullGen_pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε
      (thφ G' (x3 G')) (fun I => m.psum_comm I.down) c.t (lift (x3 G' 0) (lift (x3 G' 2) (x3 G' 1))).left m.F3 (lift (x3 G 0) (lift (x3 G 2) (x3 G 1))).left (swap_last_two_comm m)
      (fun k => hψ2_of m (swap_last_two_comm m) k)) ?_
    exact corr_pullAlong_sameSum L.L L.isLB m.F m.F3 (thφ G (x3 G)) thε
      (fun k => (lift (x3 G 0) (lift (x3 G 2) (x3 G 1))).left ≫ thφ G (x3 G) k) thε (thφ G' (x3 G'))
      (fun k => (lift (x3 G' 0) (lift (x3 G' 2) (x3 G' 1))).left ≫ thφ G' (x3 G') k) (fun I => m.psum_comm I.down)
      (fun k => hψ2_of m (swap_last_two_comm m) k) c.t
      (LB.pullGen L.L (thφ G (x3 G)) thε c.t (lift (x3 G 0) (lift (x3 G 2) (x3 G 1))).left) c.isGen
      (LB.isGen_pullGen (L := L.L) _ _ _ c.isGen _) c.cubeSymmetric_swap_last (swap_last_two_same_sum G')
  cocycle := by
    have e1 := LBxP.pullGen_pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε (thφ G' (x3 G'))
      (fun I => m.psum_comm I.down) c.t
      (lift (padd G' (x4 G' 0) (x4 G' 1)) (lift (x4 G' 2) (x4 G' 3))).left (pullbackMapFourth m)
      (lift (padd G (x4 G 0) (x4 G 1)) (lift (x4 G 2) (x4 G 3))).left (cube_sum_face_comm m 0 1 2 3)
      (fun k => hψ2_of m (cube_sum_face_comm m 0 1 2 3) k)
    have e2 := LBxP.pullGen_pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε (thφ G' (x3 G'))
      (fun I => m.psum_comm I.down) c.t
      (lift (x4 G' 0) (lift (x4 G' 1) (x4 G' 3))).left (pullbackMapFourth m)
      (lift (x4 G 0) (lift (x4 G 1) (x4 G 3))).left (cube_face_comm m 0 1 3)
      (fun k => hψ2_of m (cube_face_comm m 0 1 3) k)
    have e3 := LBxP.pullGen_pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε (thφ G' (x3 G'))
      (fun I => m.psum_comm I.down) c.t
      (lift (x4 G' 0) (lift (padd G' (x4 G' 1) (x4 G' 2)) (x4 G' 3))).left (pullbackMapFourth m)
      (lift (x4 G 0) (lift (padd G (x4 G 1) (x4 G 2)) (x4 G 3))).left (c4p'_comm m 0 1 2 3)
      (fun k => hψ2_of m (c4p'_comm m 0 1 2 3) k)
    have e4 := LBxP.pullGen_pullAlong L.L m.F m.F3 (thφ G (x3 G)) thε (thφ G' (x3 G'))
      (fun I => m.psum_comm I.down) c.t
      (lift (x4 G' 1) (lift (x4 G' 2) (x4 G' 3))).left (pullbackMapFourth m)
      (lift (x4 G 1) (lift (x4 G 2) (x4 G 3))).left (cube_face_comm m 1 2 3)
      (fun k => hψ2_of m (cube_face_comm m 1 2 3) k)
    have hS1 : ∀ k, Sum.elim
        (fun k => (lift (padd G' (x4 G' 0) (x4 G' 1)) (lift (x4 G' 2) (x4 G' 3))).left ≫
          thφ G' (x3 G') k)
        (fun k => (lift (x4 G' 0) (lift (x4 G' 1) (x4 G' 3))).left ≫ thφ G' (x3 G') k) k ≫ m.F =
        pullbackMapFourth m ≫ Sum.elim
        (fun k => (lift (padd G (x4 G 0) (x4 G 1)) (lift (x4 G 2) (x4 G 3))).left ≫
          thφ G (x3 G) k)
        (fun k => (lift (x4 G 0) (lift (x4 G 1) (x4 G 3))).left ≫ thφ G (x3 G) k) k := by
      rintro (k | k)
      · exact hψ2_of m (cube_sum_face_comm m 0 1 2 3) k
      · exact hψ2_of m (cube_face_comm m 0 1 3) k
    have hS2 : ∀ k, Sum.elim
        (fun k => (lift (x4 G' 0) (lift (padd G' (x4 G' 1) (x4 G' 2)) (x4 G' 3))).left ≫
          thφ G' (x3 G') k)
        (fun k => (lift (x4 G' 1) (lift (x4 G' 2) (x4 G' 3))).left ≫ thφ G' (x3 G') k) k ≫ m.F =
        pullbackMapFourth m ≫ Sum.elim
        (fun k => (lift (x4 G 0) (lift (padd G (x4 G 1) (x4 G 2)) (x4 G 3))).left ≫
          thφ G (x3 G) k)
        (fun k => (lift (x4 G 1) (lift (x4 G 2) (x4 G 3))).left ≫ thφ G (x3 G) k) k := by
      rintro (k | k)
      · exact hψ2_of m (c4p'_comm m 0 1 2 3) k
      · exact hψ2_of m (cube_face_comm m 1 2 3) k
    refine LBxP.corr_of_eq
      ((congrArg₂ (LB.mulGen (L.L.pull m.F) _ _ _ _) e1 e2).trans
        (LBxP.mulGen_pullAlong L.L m.F (pullbackMapFourth m) _ _ _ _ _ _ _ _ hS1 _ _).symm)
      ((congrArg₂ (LB.mulGen (L.L.pull m.F) _ _ _ _) e3 e4).trans
        (LBxP.mulGen_pullAlong L.L m.F (pullbackMapFourth m) _ _ _ _ _ _ _ _ hS2 _ _).symm) ?_
    exact corr_pullAlong_sameSum L.L L.isLB m.F (pullbackMapFourth m) _ _ _ _ _ _ hS1 hS2 _ _
      (LB.isGen_mulGen (L := L.L) _ _ _ _ _ _ (LB.isGen_pullGen (L := L.L) _ _ _ c.isGen _)
        (LB.isGen_pullGen (L := L.L) _ _ _ c.isGen _))
      (LB.isGen_mulGen (L := L.L) _ _ _ _ _ _ (LB.isGen_pullGen (L := L.L) _ _ _ c.isGen _)
        (LB.isGen_pullGen (L := L.L) _ _ _ c.isGen _))
      c.cocycle (cocycle_sameSum G')
end ReciprocityTheory.ChartRestriction.G.Out.CubePf
namespace ReciprocityTheory.ChartRestriction.G.Out.CubePf
open Semi
end ReciprocityTheory.ChartRestriction.G.Out.CubePf


