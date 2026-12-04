-- Prove2me | solution 1 for GlobalTheory.UU.Transl.phiRaw_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:17.239559+00:00
-- url     : https://prove2.me/submissions/44be4bc5-b165-4d93-8bf8-e08d144532e5

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenOfIso
import Definitions.hex_9d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLevelPoint
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjective
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansions
import Theorems.hex_b4.hex_33.Thm_GlobalTheory_UU_Transl_gs_scal_unit
import Theorems.hex_52.hex_16.Thm_GlobalTheory_UU_Transl_gs_scal_of
import Theorems.hex_08.hex_8f.Thm_GlobalTheory_UU_Transl_val_phi
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Transl
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
  {T : Over (Spec (CommRingCat.of R))} {F : Type} [Field F] [Algebra (FractionRing R) F]
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.UU.Transl
theorem _root_.solution (hG : GlobalFnsSt) {φ : TF (R := R) F ⟶ T} {g' : GtPt D T} {g : GtPtF D F}
    (hp : GtPt.IsPullF F φ.left g' g) {N : ℕ} (hb : g'.b ^ N = 1) {w} {c₀ : Γ(Spec (CommRingCat.of F), ⊤)ˣ}
    {w' : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F g.b) (DegPre.lineε N))} (hw' : w'.IsGen)
    (vw : ∀ (Z : Scheme.{0}) (r : Z ⟶ (TF (R := R) F).left) (z : Z) (J), Good D.P.L z J →
      val w' r z J = gm (X := Spec (CommRingCat.of F)) r z ⊤ c₀ * val w (r ≫ φ.left) z J)
    {s s' : Raw D F N} {n : ℕ} {c : Fin n → F} {f : Fin n → ∀ α, SecBT D (𝟙_ _) N α}
    (hE : ∀ (α : D.X) (Z : Scheme.{0}) (rF : Z ⟶ (DegPre.BF D F).left) (rB : Z ⟶ (𝟙_ _ ⊗ D.P.A).left),
      rB ≫ (snd _ D.P.A).left = rF ≫ (DegPre.prB D F).left → ∀ (z : Z) (J), Good D.P.L z J →
        sval (s α) rF z J = ∑ i, gs rF z ⊤ (scal (fst (TF (R := R) F) D.P.A).left (c i)) * sval (f i α) rB z J)
    {f' : Fin n → ∀ α, SecBT D T N α}
    (hf' : ∀ i α (T' : Over (Spec (CommRingCat.of R))) (τ : T' ⟶ T) (y : T' ⟶ D.P.A) (z : T'.left) (J),
      Good D.P.L z J → sval (f' i α) (lift τ y).left z J =
        sval (f i α) (lift (toUnit T') ((τ ≫ g'.b) * y)).left z J * (fac g' N w α τ y z J).val)
    {r : Fin n → Raw D F N} (hr : ∀ i, PullB D F φ N (f' i) (r i))
    (hs : ∀ α z J, Good D.P.L z J → sval (s' α) (𝟙 _) z J =
      ∑ i, gs (𝟙 _) z ⊤ (scal (fst (TF (R := R) F) D.P.A).left
        ((Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom c₀.val * c i)) * sval (r i α) (𝟙 _) z J) :
    PhiRaw D F N 0 g w' s s' := by
  intro α u hu hc
  refine (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ _).2 fun z J hJ => ?_
  have e : g.b = φ ≫ g'.b := Over.OverMorphism.ext hp.1
  have e₁ : φ ▷ D.P.A = lift (fst (TF (R := R) F) D.P.A ≫ φ) (snd _ _) := by ext <;> simp
  have e₂ : (DegPre.trPt D F g.b).left ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R) F) D.P.A).left :=
    congrArg (fun q => q.left) (tr_fst D F g.b)
  have h₁ := hE α _ (DegPre.trPt D F g.b).left
    (lift (toUnit _) (((fst (TF (R := R) F) D.P.A ≫ φ) ≫ g'.b) * snd (TF (R := R) F) D.P.A)).left
    (by rw [← Over.comp_left, ← Over.comp_left, lift_snd, tr_pr, e, mul_comm, Category.assoc]) z J hJ
  refine (congrArg (fun a => sval (s' a) (𝟙 _) z J) (add_zero α)).trans ((hs α z J hJ).trans ?_)
  rw [Category.id_comp, h₁, val_phi hG hp hb hw' vw α u hu hc z J hJ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gs_scal_unit, gs_scal_of _ _ e₂, hr i α z J hJ, e₁, hf' i α _ _ _ z J hJ, Units.val_mul]
  ring
end GlobalTheory.UU.Transl
