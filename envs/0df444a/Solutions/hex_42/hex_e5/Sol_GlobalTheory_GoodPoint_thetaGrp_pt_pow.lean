-- Prove2me | solution 1 for GlobalTheory.GoodPoint.thetaGrp_pt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:50:38.997242+00:00
-- url     : https://prove2.me/submissions/7b028baa-41bf-4802-a00d-b11e12076b67

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_08.hex_d3.Thm_GlobalTheory_GoodPoint_exists_gen_descend
import Theorems.hex_bd.hex_fb.Thm_GlobalTheory_GoodPoint_exists_invariant_gen
import Theorems.hex_5b.hex_86.Thm_GlobalTheory_GoodPoint_transl_one
import Theorems.hex_46.hex_6d.Thm_GlobalTheory_GoodPoint_snd_transl
import Theorems.hex_07.hex_9e.Thm_GlobalTheory_GoodPoint_transl_comp
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_GoodPoint_transl_mulA
import Theorems.hex_b9.hex_24.Thm_GlobalTheory_GoodPoint_surjective_appTop
import Theorems.hex_60.hex_bf.Thm_GlobalTheory_existsUnique_descend_of_torsion_invariant
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {K : Type} [Field K]
variable [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ) [Etale (mulA P.A n).left]
  [Surjective (mulA P.A n).left]
namespace GlobalTheory.GoodPoint
theorem _root_.solution [QuasiCompact (mulA P.A n).left]
    (α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, (mulA P.A n).left] ![(n : ℤ) ^ 2, -1])) (hα : α.IsGen)
    {k : ℤ} (hk : k = (n : ℤ) ^ 2) (θ : ThetaGrp P.A P.L k (baseOver (Spec (CommRingCat.of K)))) :
    (θ.pt ^ n) ^ n = 1 := by
  subst hk
  let t : (baseOver (Spec (CommRingCat.of K)) ⟶ P.A) → (P.A.left ⟶ P.A.left) := fun x => (transl P.A x).left
  have tM : ∀ a, t a ≫ (mulA P.A n).left = (mulA P.A n).left ≫ t (a ^ n) := fun a =>
    congrArg (fun q => q.left) (transl_mulA P.A a n)
  have e₀ : (unitInv P.A).left ≫ (snd _ P.A).left = 𝟙 P.A.left := congrArg (fun q => q.left) (unitInv_snd P.A)
  have e₁ : (unitInv P.A).left ≫ (translPt P.A θ.pt).left = t θ.pt := by
    rw [← snd_transl, Over.comp_left, ← Category.assoc, e₀, Category.id_comp]
  obtain ⟨u, hu, -⟩ := exists_gen P.isLB (φ' := fun k => (mulA P.A n).left ≫ ![t (θ.pt ^ n), 𝟙 _] k)
    (ε' := ![1, -1]) (fun U _ h => by
      apply Additive.ofMul.injective
      simp [Fin.prod_univ_succ, Fintype.prod_sum_type, e₀, e₁, tM, -Over.snd_left]
      abel)
    (LB.mulGen P.L _ _ _ _ α (LB.invGen P.L _ _ (LB.mulGen P.L _ _ _ _ (LB.pullGen P.L _ _ α (t θ.pt))
      (LB.pullGen P.L _ _ θ.φ (unitInv P.A).left))))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hα (DVR.invGen_isGen _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _
      (DVR.pullGen_isGen _ _ _ _ hα _) (DVR.pullGen_isGen _ _ _ _ θ.isGen _))))
  obtain ⟨U, hU, hinv⟩ := exists_invariant_gen P.isLB t (congrArg (fun q => q.left) (transl_one P.A))
    (fun a b => congrArg (fun q => q.left) (transl_comp P.A a b)) P.A.hom (fun a => Over.w _)
    (surjective_appTop P) _ n tM θ.pt u hu
  obtain ⟨c, hc⟩ := exists_gen_descend P.isLB (mulA P.A n).left
    (I := {w : baseOver (Spec (CommRingCat.of K)) ⟶ P.A // w ^ n = 1}) (fun w => t w.1)
    (fun w => by
      rw [tM, w.2]
      exact (congrArg (fun q => _ ≫ q.left) (transl_one P.A)).trans (Category.comp_id _))
    (fun V f hf => (existsUnique_descend_of_torsion_invariant P.A n V f fun y hy e => hf ⟨y, hy⟩ e).exists)
    _ _ U hU (fun w => hinv w.1 w.2)
  refine P.ktriv K (𝟙 _) _ fun p => ⟨⊤, trivial, ?_⟩
  refine gen_chartPull (chartPullOut P.L _ _ _ _ fun k => ?_) _
    (DVR.pullGen_isGen _ _ _ c hc (Scheme.Opens.ι _ ≫ (snd _ P.A).left))
  rw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  fin_cases k
  · exact congrArg (fun q => q.left) (snd_transl P.A _)
  · exact Category.comp_id _
end GlobalTheory.GoodPoint
