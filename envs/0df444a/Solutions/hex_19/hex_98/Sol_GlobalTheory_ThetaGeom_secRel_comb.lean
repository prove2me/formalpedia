-- Prove2me | solution 1 for GlobalTheory.ThetaGeom.secRel_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:00:20.552632+00:00
-- url     : https://prove2.me/submissions/b4e01363-958a-4389-bf26-ad18b06fd2c3

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelLabelledTorsionPoints
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeilPairingLabelledTorsionUniformTestStatement
import Definitions.hex_03.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIsoStatement
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Theorems.hex_eb.hex_f2.Thm_GlobalTheory_ThetaGeom_sv_sum
import Theorems.hex_70.hex_7e.Thm_P2M_GlobalTheory_ThetaPtMove_psi_fst__593f73f6caa4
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaGeom
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left} {w : LB.Iso L₁ (L₀.pull φ)}
namespace GlobalTheory.ThetaGeom
theorem _root_.solution {k : ℤ} {I : Type} [Fintype I] (c : I → Γ(T₀.left, ⊤)) {t : I → LB.Sec (LPow A L₁ k T)}
    {t₀ : I → LB.Sec (LPow G L₀ k T₀)} (h : ∀ l, SecRel hp τ hτ w (t l) (t₀ l)) {σ σ₀}
    (e : SecM.ofSec A σ = ∑ l, τ.appTop.hom (c l) • SecM.ofSec A (t l))
    (e₀ : SecM.ofSec G σ₀ = ∑ l, c l • SecM.ofSec G (t₀ l)) : SecRel hp τ hτ w σ σ₀ := fun Z r z J J' hJ hJ' => by
  have a := (congrArg (fun q => ThetaAct.sv q r z J') e).trans (sv_sum _ _ r z hJ')
  have a₀ := (congrArg (fun q => ThetaAct.sv q (r ≫ psi hp τ hτ) z J) e₀).trans (sv_sum _ _ _ z hJ)
  refine a₀.trans (Eq.trans ?_ (congrArg (_ * ·) a).symm)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, Category.assoc, psi_fst', ← Category.assoc]
  exact congrArg₂ (· * ·) (gs_pull _ τ z ⊤ trivial _).symm (h l Z r z J J' hJ hJ')
end GlobalTheory.ThetaGeom
