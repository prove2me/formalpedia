-- Prove2me | solution 1 for GlobalTheory.FrameMove.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:03.246575+00:00
-- url     : https://prove2.me/submissions/efe720a6-829b-4672-9e61-08bb2911810f

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_FrameMove_exists_prodMap
import Theorems.hex_72.hex_98.Thm_GlobalTheory_FrameMove_sval_valueAt
import Theorems.hex_fa.hex_05.Thm_GlobalTheory_FrameMove_isTorsFrame_move
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.UT
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
open GlobalTheory.ConstFam
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {P : PolAV S} {P' : PolAV S'} {φ : P'.A.left ⟶ P.A.left}
  {w : LB.Iso P'.L (P.L.pull φ)} {T : Over S} {T' : Over S'} {h : T'.left ⟶ T.left}
namespace GlobalTheory.FrameMove
theorem _root_.solution (gp : IsGrpPullback P'.A P.A f φ) (lb : LBIso P'.L (P.L.pull φ)) (hh : h ≫ T.hom = T'.hom ≫ f)
    {rig : LB.Gen (P.L.pull (eSec P.A))} (hrig : rig.IsGen) {I : Type} {x : I → (T ⟶ P.A)} {x' : I → (T' ⟶ P'.A)}
    (hx : ∀ i, (x' i).left ≫ φ = h ≫ (x i).left) {n : ℕ}
    {τ : ∀ i, LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => (x i).left) (fun _ => 1))}
    (H : ∀ i, IsTorsFrame P rig n (x i) (τ i)) :
    ∃ (rig' : LB.Gen (P'.L.pull (eSec P'.A)))
      (τ' : ∀ i, LB.Gen (LB.LinComb P'.L (Y := T'.left) (K := Fin 1) (fun _ => (x' i).left) (fun _ => 1))),
      rig'.IsGen ∧ (∀ i, IsTorsFrame P' rig' n (x' i) (τ' i)) ∧ ∀ (k : ℤ) (σ : LB.Sec (LPow P.A P.L k T)),
        ∃ t : LB.Sec (LPow P'.A P'.L k T'), ∀ (i : I) (c : Γ(T.left, ⊤)),
          IsValueAt P.A P.L k σ (x i) (powFrame P.A P.L (x i) (τ i) k) c → ∀ z J, Good P'.L z J →
            sval (L := P'.L) (φ := fun _ : Fin 1 => (snd T' P'.A).left) (ε := fun _ => k) t
                (ptSecT P'.A (x' i)).left z J =
              gs h z ⊤ c * (val (powFrame P'.A P'.L (x' i) (τ' i) k) (𝟙 _) z J).val := by
  obtain ⟨w, hw⟩ := lb
  obtain ⟨rig', hrig', Hr⟩ := exists_gen_through (K := PUnit) (φ' := fun _ => eSec P'.A) (φ := fun _ => eSec P.A)
    (ε := fun _ => 1) (h := f) hw P.isLB P'.isLB (fun _ => PolBaseChange.eSec_comm gp) rig hrig
  choose τ' hτ' Hτ using fun i => exists_gen_through (φ' := fun _ : Fin 1 => (x' i).left) (h := h) hw P.isLB P'.isLB
    (fun _ => hx i) (τ i) (H i).2.1
  have ht : ∀ i (z : T'.left) J J', Good P.L z J → Good P'.L z J' →
      val (τ i) h z J = wVal w z J J' (x' i).left * val (τ' i) (𝟙 _) z J' := fun i z J J' hJ hJ' => by
    have := Hτ i _ (𝟙 _) z J J' hJ hJ'
    rwa [Fin.prod_univ_one, zpow_one, Category.id_comp, Category.id_comp] at this
  have hr : ∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over S')).left) (z : Z) J J', Good P.L z J → Good P'.L z J' →
      rval rig (r ≫ f) z J = wVal w z J J' (r ≫ eSec P'.A) * rval rig' r z J' := fun Z r z J J' hJ hJ' =>
    (Hr Z r z J J' hJ hJ').trans (congrArg (· * _) ((Fintype.prod_unique _).trans (zpow_one _)))
  refine ⟨rig', τ', hrig', fun i => isTorsFrame_move gp hw hr (hx i) (H i) (hτ' i) (ht i),
    fun k σ => ?_⟩
  · obtain ⟨Φ, hΦ, hp⟩ := exists_prodMap gp hh
    obtain ⟨t, Ht⟩ := exists_secThrough (φ' := fun _ : Fin 1 => (snd T' P'.A).left)
      (φ := fun _ : Fin 1 => (snd T P.A).left) (ε := fun _ => k) (h := Φ) hw P.isLB P'.isLB (fun _ => hΦ) σ
    refine ⟨t, fun i c hc z J' hJ' => ?_⟩
    obtain ⟨J, hJ⟩ := exists_good' P.isLB z
    have a := Ht.sval (fun _ => hΦ) (ptSecT P'.A (x' i)).left hJ hJ'
    have b := sval_valueAt hc h hJ
    have p₁ : val (powFrame P.A P.L (x i) (τ i) k) h z J = val (τ i) h z J ^ k := map_zpow _ _ _
    have p₂ : val (powFrame P'.A P'.L (x' i) (τ' i) k) (𝟙 _) z J' = val (τ' i) (𝟙 _) z J' ^ k := map_zpow _ _ _
    rw [hp _ _ (hx i), b, Fin.prod_univ_one, ← Over.comp_left, ptSecT, lift_snd, p₁, ht i z J J' hJ hJ', mul_zpow,
      Units.val_mul, mul_left_comm, Units.mul_right_inj] at a
    rw [p₂]
    exact a.symm
end GlobalTheory.FrameMove
