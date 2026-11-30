-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.congr_secMulOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:07:16.945084+00:00
-- url     : https://prove2.me/submissions/56be5726-c714-480f-847b-dd6e061821aa

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Theorems.hex_af.hex_08.Thm_GlobalTheory_AbLaw_SecOnR_chart_apply
import Theorems.hex_1a.hex_53.Thm_GlobalTheory_AbLaw_SecOnR_ext_of_cover
import Theorems.hex_c3.hex_f2.Thm_GlobalTheory_AbLaw_SecOn_chart_apply
import Theorems.hex_9a.hex_08.Thm_GlobalTheory_AbLaw_SecOn_coord_congr
import Theorems.hex_6a.hex_3e.Thm_GlobalTheory_AbLaw_SecOn_coord_pullLE
import Theorems.hex_e2.hex_4e.Thm_GlobalTheory_AbLaw_SecOn_ext_of_cover
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_36.hex_e4.Thm_GlobalTheory_CompanionTheory_FormalAlg_pullPow_isGen
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
private theorem rs_rs' {X : Scheme.{0}} {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (z : ↑(X.presheaf.obj (Opposite.op U))) : rs X h₂ (rs X h₁ z) = rs X (h₂.trans h₁) z := by
  simp only [rs]
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl
end GlobalTheory.CompanionTheory.FormalAlg.Lift
end
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {X X' : Scheme.{0}} {π : X ⟶ X'} {N : LB X} {N' : LB X'}
    (v : LB.Iso N (N'.pull π)) (hN : N.IsLB) (hN' : N'.IsLB) (hv : v.IsGen) {a b c : ℤ}
    (h : a + b = c) {V : X.Opens} {V' : X'.Opens} (e : V ≤ π ⁻¹ᵁ V')
    (x : SecOn (pw N' a) V') (y : SecOn (pw N' b) V') (s : SecOn (pw N a) V)
    (t : SecOn (pw N b) V)
    (hs : SecOn.congr (isLB_pw hN a) (LB.isLB_pull (isLB_pw hN' a) π) (pullPow v a)
      (pullPow_isGen v a hv) V s = SecOn.pullLE (pw N' a) π V' V e x)
    (ht : SecOn.congr (isLB_pw hN b) (LB.isLB_pull (isLB_pw hN' b) π) (pullPow v b)
      (pullPow_isGen v b hv) V t = SecOn.pullLE (pw N' b) π V' V e y) :
    SecOn.congr (isLB_pw hN c) (LB.isLB_pull (isLB_pw hN' c) π) (pullPow v c)
      (pullPow_isGen v c hv) V (secMulOn h s t) =
      SecOn.pullLE (pw N' c) π V' V e (secMulOn h x y) := by
  subst h
  classical
  have hMc : ((pw N' (a + b)).pull π).IsLB := LB.isLB_pull (isLB_pw hN' (a + b)) π
  have key : ∀ (p : ((pw N' (a + b)).pull π).ι) (q : N.ι) {O : X.Opens}
      (hp : O ≤ V ⊓ ((pw N' (a + b)).pull π).U p)
      (hq : O ≤ V ⊓ (pw N (a + b)).U q) (hpq : O ≤ ((pw N' (a + b)).pull π).U p ⊓ (pw N (a + b)).U q),
      rs X hp (GlobalTheory.LB.coord (SecOn.congr (isLB_pw hN (a + b)) (LB.isLB_pull (isLB_pw hN' (a + b)) π)
        (pullPow v (a + b)) (pullPow_isGen v (a + b) hv) V (secMulOn rfl s t)) p) =
      rs X hp (GlobalTheory.LB.coord (SecOn.pullLE (pw N' (a + b)) π V' V e (secMulOn rfl x y)) p) := by
    intro p q O hp hq hpq
    have ha := SecOn.coord_congr (isLB_pw hN a) (LB.isLB_pull (isLB_pw hN' a) π) (pullPow v a)
      (pullPow_isGen v a hv) s p q hp hq hpq
    have hb := SecOn.coord_congr (isLB_pw hN b) (LB.isLB_pull (isLB_pw hN' b) π) (pullPow v b)
      (pullPow_isGen v b hv) t p q hp hq hpq
    rw [hs, SecOn.coord_pullLE π e x p] at ha
    rw [ht, SecOn.coord_pullLE π e y p] at hb
    rw [SecOn.coord_congr (isLB_pw hN (a + b)) (LB.isLB_pull (isLB_pw hN' (a + b)) π) (pullPow v (a + b))
      (pullPow_isGen v (a + b) hv) _ p q hp hq hpq, SecOn.coord_pullLE π e (secMulOn rfl x y) p,
      coord_secMulOn, coord_secMulOn rfl x y (p PUnit.unit)]
    erw [map_mul, map_mul, map_mul, ha, hb]
    dsimp only [pullPow]
    erw [zpow_add, Units.val_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  have hcov : V ≤ ⨆ a' : ((pw N' (a + b)).pull π).ι × N.ι, V ⊓ ((pw N' (a + b)).pull π).U a'.1 ⊓ N.U a'.2 := by
    intro z hz
    have h1 : z ∈ (⨆ i, ((pw N' (a + b)).pull π).U i) := by rw [hMc.cover]; trivial
    have h2 : z ∈ (⨆ i, N.U i) := by rw [hN.cover]; trivial
    rw [TopologicalSpace.Opens.mem_iSup] at h1 h2 ⊢
    obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    exact ⟨(p, q), ⟨⟨hz, hp⟩, hq⟩⟩
  refine SecOn.ext_of_cover
    (fun a' : ((pw N' (a + b)).pull π).ι × N.ι => V ⊓ ((pw N' (a + b)).pull π).U a'.1 ⊓ N.U a'.2)
    (fun a' => inf_le_left.trans inf_le_left) hcov ?_
  intro a'
  apply (SecOn.chart hMc a'.1 (inf_le_left.trans inf_le_right)).injective
  rw [SecOn.chart_apply, SecOn.chart_apply, SecOn.coord_restrict, SecOn.coord_restrict, rs_rs', rs_rs']
  exact key a'.1 a'.2 _ (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
end GlobalTheory.CompanionTheory.FormalAlg.Lift
