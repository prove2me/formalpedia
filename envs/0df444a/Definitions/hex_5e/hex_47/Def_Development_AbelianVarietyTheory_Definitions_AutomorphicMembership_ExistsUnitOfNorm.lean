-- Prove2me | Definitions.hex_5e.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUnitOfNorm
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUnitOfNorm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:01:30.349896+00:00
-- url     : https://prove2.me/theorems/5e479a8f-131f-5498-b617-efed256542e2
-- title:
--   Exists Unit Of Norm
-- statement:
--   Definitions and structural lemmas for Exists Unit Of Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUnitOfNorm.lean

import Mathlib
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_8e.hex_8a.Thm_GlobalTheory_QuadDeriv_add_left
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LocM.Per
section Defs
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (T : Over (Sp R))
abbrev cT (χ : D.X) : T ⟶ D.P.A := toUnit T ≫ D.c χ
def biφ (a b : D.X) : Fin 4 → (T.left ⟶ D.P.A.left) :=
  ![(cT D T (a + b)).left, (cT D T a).left, (cT D T b).left, (toUnit T ≫ η[D.P.A]).left]
abbrev BiGen (a b : D.X) : Type := LB.Gen (LB.LinComb D.P.L (biφ D T a b) Oinvε)
variable {D T}
structure IsBiTriv {O : Type} [Ring O] [StarRing O] [Module O D.X] (oa : D.OAct O) (e : ∀ a b, BiGen D T a b) : Prop where
  gen : ∀ a b, (e a b).IsGen
  symm : ∀ a b, LB.Gen.Corr D.P.L _ _ _ _ (e a b) (e b a)
  mul : ∀ a a' b, LB.Gen.Corr D.P.L _ _ _ _
    (LB.mulGen D.P.L _ _ _ _ (e (a + a') b)
      (LB.pullGen D.P.L (thφ D.P.A (x3 D.P.A)) thε D.cub.t (lift (cT D T a) (lift (cT D T a') (cT D T b))).left))
    (LB.mulGen D.P.L _ _ _ _ (e a b) (e a' b))
  bal : ∀ (x : O) (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A (oa.onB.act x) (oa.onB.act (star x))) rosatiε)), u.IsGen →
    LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (zero2 D.P.A)) (LB.oneGen D.P.L) →
    ∀ a b, LB.Gen.Corr D.P.L _ _ _ _
      (LB.mulGen D.P.L _ _ _ _ (e (x • a) b) (LB.pullGen D.P.L _ _ u (lift (cT D T a) (cT D T b)).left))
      (e a (star x • b))
def CoordAt (D : DegPre R) (χ : D.X) (i : D.P.L.ι) (r : R) : Prop :=
  ∃ (_ : (⊤ : (Sp R).Opens) ≤ (D.c χ).left ⁻¹ᵁ D.P.L.U i)
    (h : jK R ⁻¹ᵁ ⊤ ≤ (LB.LinComb D.P.L (K := PUnit) (fun _ => D.xK χ) (fun _ => -1)).U fun _ => i),
    ((jK R).app ⊤).hom (DegPre.toOpen (R := R) ⊤ r) =
      ((TK R).left.presheaf.map (homOfLE h).op).hom ((D.psi χ).s fun _ => i).val
def rigAt (D : DegPre R) (i : D.P.L.ι) : R := valR (𝟙 (Sp R)) _ (D.rig.s fun _ => i).val
variable {C : Type} [NormedField C] [IsUltrametricDist C]
def IsTauVal (g : R →+* intO C) {a b : D.X} (e : BiGen D (Over.mk (spMap g)) a b) (t : C) : Prop :=
  ∀ (j : Fin 4 → D.P.L.ι) (r₁ r₂ r₃ : R), CoordAt D (a + b) (j 0) r₁ → CoordAt D a (j 1) r₂ → CoordAt D b (j 2) r₃ →
    ⊤ ≤ eSec D.P.A ⁻¹ᵁ D.P.L.U (j 3) →
    (g r₁ : C) = t * (valR (𝟙 (Sp (intO C))) _ (e.s j).val : intO C) * g r₂ * g r₃ * g (rigAt D (j 3))
end Defs
section Rel
variable {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V]
def gen (V : Type) [CommRing V] [IsDomain V] : Sp V := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum V)
def Rel (g : R →+* V) (x : ((Sp (FractionRing R)).presheaf.stalk (gen _))ˣ) (y : ((Sp V).presheaf.stalk (gen V))ˣ) : Prop :=
  ∃ (U : (Sp R).Opens) (a : Γ(Sp R, U)ˣ), spMap g (gen V) ∈ U ∧ x = gm (jK R) (gen _) U a ∧ y = gm (spMap g) (gen V) U a
variable {g : R →+* V}
theorem Rel.inv {x y} (h : Rel g x y) : Rel g x⁻¹ y⁻¹ := by
  obtain ⟨U, a, hU, rfl, rfl⟩ := h
  exact ⟨U, a⁻¹, hU, (map_inv _ _).symm, (map_inv _ _).symm⟩
def toStk (V : Type) [CommRing V] [IsDomain V] : V →+* (Sp V).presheaf.stalk (gen V) :=
  ((Sp V).presheaf.germ ⊤ (gen V) trivial).hom.comp (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom
end Rel
section Main
variable {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] {D : DegPre R} {g : R →+* V}
abbrev trV (D : DegPre R) (x : Sp V ⟶ D.P.A.left) (i i' : D.P.L.ι) : ((Sp V).presheaf.stalk (gen V))ˣ :=
  gm x (gen V) (D.P.L.U i ⊓ D.P.L.U i') (D.P.L.g i i')
abbrev rigV (D : DegPre R) (g : R →+* V) (i : D.P.L.ι) : ((Sp V).presheaf.stalk (gen V))ˣ :=
  gm (spMap g) (gen V) (LB.wchart D.P.L (K := PUnit) (fun _ => eSec D.P.A) fun _ => i) (D.rig.s fun _ => i)
end Main
section Exist
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegPre R}
  {C : Type} [NormedField C] [IsUltrametricDist C]
end Exist
section Point
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
structure Reading (A : DatAt Y P) : Type where
  e : ∀ a b, BiGen A.U.D.toPre (Over.mk (spMap A.f)) a b
  triv : letI := H.starRing; IsBiTriv A.U.oD e
  t : A.Ylat → A.Ylat → (↥C.S)ˣ
  isVal : ∀ a b, IsTauVal A.f (e a b) (t a b)
  symm : ∀ a b, t a b = t b a
  add_left : ∀ a a' b, t (a + a') b = t a b * t a' b
  bal : ∀ (x : 𝓞 E) a b, t (x • a) b = t a (H.bar x • b)
  beta_eq : ∀ a b, A.beta a b = -Real.logb p ‖(t a b : ↥C.S)‖
end Point
end GlobalTheory.LocM.Per


