-- Prove2me | Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:38:57.175552+00:00
-- url     : https://prove2.me/theorems/4e69bb0a-6f55-5b95-8631-3588cd5759c6
-- title:
--   Exists Definite Datum Good Obj
-- statement:
--   Definitions and structural lemmas for Exists Definite Datum Good Obj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsDefiniteDatumGoodObj.lean

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsComplexCmAbelianObject
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_27.hex_6d.Thm_GlobalTheory_HostModel_coe_rt_sq
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_11.hex_c1.Thm_GlobalTheory_SecTwist_lbIso_refl
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_3a.hex_17.Thm_UpperTheory_Reformulated_B_Gc4_conj_embedding_rt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
structure Datum where
  bar : 𝓞 F ≃+* 𝓞 F
  bar_eq : ∀ a : 𝓞 F, ((bar a : 𝓞 F) : F) = IsCMField.complexConj F (a : F)
  w : 𝓞 F
  w_add : w + bar w = 1
  La : Type
  [acg : AddCommGroup La]
  [mod : Module (𝓞 F) La]
  fin : Module.Finite (𝓞 F) La
  proj : Module.Projective (𝓞 F) La
  n : ℕ
  rank : Module.finrank (𝓞 F) La = n
  EF : LinearMap.BilinForm ℤ La
  alt : ∀ x, EF x x = 0
  unimod : Function.Bijective EF
  adj : ∀ (a : 𝓞 F) x y, EF (a • x) y = EF x (bar a • y)
  sig : (F →+* ℂ) → ℕ
  sig_conj : ∀ τ, sig τ + sig ((starRingEnd ℂ).comp τ) = n
  dom : ∃ J : ℝ ⊗[ℤ] La →ₗ[ℝ] ℝ ⊗[ℤ] La, (∀ x, J (J x) = -x) ∧
    (∀ x y, EF.baseChange ℝ (J x) (J y) = EF.baseChange ℝ x y) ∧
    (∀ x, x ≠ 0 → 0 < EF.baseChange ℝ (J x) x) ∧
    ∀ (a : 𝓞 F) (A : ℝ ⊗[ℤ] La →ₗ[ℝ] ℝ ⊗[ℤ] La), (∀ x : La, A (1 ⊗ₜ x) = 1 ⊗ₜ (a • x)) →
      J ∘ₗ A = A ∘ₗ J ∧
      LinearMap.trace ℝ _ A = 2 * (∑ τ : F →+* ℂ, (sig τ : ℂ) * τ (a : F)).re ∧
      LinearMap.trace ℝ _ (J ∘ₗ A) = -2 * (∑ τ : F →+* ℂ, (sig τ : ℂ) * τ (a : F)).im
attribute [instance] Datum.acg Datum.mod
variable {F}
def Datum.reflex (D : Datum F) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range fun a : F => ∑ τ : F →+* ℂ, (D.sig τ : ℂ) * τ a)
def Datum.OEp (D : Datum F) (p : ℕ) : Subring ℂ :=
  Subring.closure ({x | x ∈ D.reflex ∧ IsIntegral ℤ x} ∪ {x | ∃ m : ℕ, m.Coprime p ∧ x = (m : ℂ)⁻¹})
def ZbarP (p : ℕ) : Subring ℂ :=
  Subring.closure ({x : ℂ | IsIntegral ℤ x} ∪ {x | ∃ m : ℕ, m.Coprime p ∧ x = (m : ℂ)⁻¹})
theorem OEp_le (D : Datum F) (p : ℕ) : D.OEp p ≤ ZbarP p :=
  Subring.closure_mono (Set.union_subset_union (fun _ hx => hx.2) le_rfl)
def embP (p : ℕ) (τ : F →+* ℂ) (a : 𝓞 F) : ZbarP p :=
  ⟨τ (a : F), Subring.subset_closure (Or.inl ((NumberField.RingOfIntegers.isIntegral_coe a).map τ.toIntAlgHom))⟩
variable {S : Scheme.{0}}
open Classical in

def DetCondP (D : Datum F) (p : ℕ) {k : Type} [Field k] {G : Over S} [GrpObj G] (act : OAct (𝓞 F) G)
    (x : Sp k ⟶ S) (β : D.OEp p →+* k) : Prop :=
  ∃ β' : ZbarP p →+* k, (∀ y : D.OEp p, β' (Subring.inclusion (OEp_le D p) y) = β y) ∧
    ∀ σ : 𝓞 F →+* k, LieMult act x σ
      (∑ τ ∈ (Finset.univ.filter fun τ : F →+* ℂ => ∀ a, β' (embP p τ a) = σ a), D.sig τ)
structure TateIsoP (D : Datum F) (p : ℕ) (k : Type) [Field k] (Q : Type) [Group Q] (act : 𝓞 F → Q → Q)
    (e : ℕ → Q → Q → kˣ → Prop) where
  ζ : ℕ → kˣ
  ζ_prim : ∀ n, 0 < n → n.Coprime p → IsPrimitiveRoot (ζ n) n
  ζ_pow : ∀ n m, 0 < n → 0 < m → (n * m).Coprime p → ζ (n * m) ^ m = ζ n
  ev : ℕ → D.La → Q
  add : ∀ n a b, ev n (a + b) = ev n a * ev n b
  lin : ∀ n (c : 𝓞 F) a, ev n (c • a) = act c (ev n a)
  ker : ∀ n, 0 < n → n.Coprime p → ∀ a, ev n a = 1 ↔ ∃ b, a = n • b
  onto : ∀ n, 0 < n → n.Coprime p → ∀ x, x ^ n = 1 ↔ ∃ a, ev n a = x
  tower : ∀ n m, 0 < n → 0 < m → (n * m).Coprime p → ∀ a, ev (n * m) a ^ m = ev n a
  isom : ∀ n, 0 < n → n.Coprime p → ∀ a b, e n (ev n a) (ev n b) (ζ n ^ D.EF a b)
structure Obj (D : Datum F) (p N : ℕ) (s : S ⟶ Sp (D.OEp p)) where
  A : Over S
  [grp : GrpObj A]
  [comm : IsCommMonObj A]
  ab : IsAbelianScheme A
  act : OAct (𝓞 F) A
  PP : RigLB A
  cub : CubicalStr A PP
  sym : PP.IsSymmetric
  adj : ∀ a, LBIso (cubeLB A ![fst A A ≫ act.act a, snd A A] PP.L)
    (cubeLB A ![fst A A, snd A A ≫ act.act (D.bar a)] PP.L)
  prim : LBIso PP.L (cubeLB A ![𝟙 A, act.act D.w] PP.L)
  ample : Out.RelAmple A PP.L
  ktriv : Out.KTriv A PP.L
  eta : D.La → (𝟙_ (Over S) ⟶ A)
  eta_add : ∀ a c, eta (a + c) = eta a * eta c
  eta_ker : ∀ a, eta (N • a) = 1
  geom : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S) (β : D.OEp p →+* k), x ≫ s = spMap β →
    DetCondP D p act x β ∧
    ∃ I : TateIsoP D p k (Over.mk x ⟶ A) (fun a g => g ≫ act.act a)
        (fun n g g' c => Out.WeilIs A PP.L n g g' (unitOn c)),
      ∀ a, toUnit _ ≫ eta a = I.ev N a
attribute [instance] Obj.grp Obj.comm
structure ObjMap {D : Datum F} {p N : ℕ} {S' : Scheme.{0}} {s' : S' ⟶ Sp (D.OEp p)} {s : S ⟶ Sp (D.OEp p)}
    (o' : Obj D p N s') (o : Obj D p N s) (f : S' ⟶ S) where
  φ : o'.A.left ⟶ o.A.left
  cart : IsGrpPullback o'.A o.A f φ
  act : ∀ a, (o'.act.act a).left ≫ φ = φ ≫ (o.act.act a).left
  pol : LBIso o'.PP.L (o.PP.L.pull φ)
  eta : ∀ a, (o'.eta a).left ≫ φ = f ≫ (o.eta a).left
def Datum.dim (D : Datum F) : ℕ := (∑ τ : F →+* ℂ, D.sig τ * (D.n - D.sig τ)) / 2
structure IntModel (D : Datum F) (p N : ℕ) where
  X : Scheme.{0}
  s : X ⟶ Sp (D.OEp p)
  qproj : IsQProjOver s
  smooth : SmoothOfRelativeDimension D.dim s
  univ : Obj D p N s
  rep : ∀ (S : Scheme.{0}) (s' : S ⟶ Sp (D.OEp p)), IsReduced S → ∀ o : Obj D p N s',
    ∃! f : S ⟶ X, f ≫ s = s' ∧ Nonempty (ObjMap o univ f)
  unram : ∀ (k : Type) [Field k] (x : Sp (DualNumber k) ⟶ X) (o : Obj D p N (x ≫ s)),
    Nonempty (ObjMap o univ x) → Nonempty (ObjMap o univ (constPt x)) → x = constPt x
def Good (F : Type) [Field F] [NumberField F] (p N : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ NumberField.discr F ∧ 3 ≤ N ∧ N.Coprime p
def Datum.Definite (D : Datum F) : Prop := ∃ τ : F →+* ℂ, D.sig τ = 0
def ObjMap.refl {D : Datum F} {p N : ℕ} {s : S ⟶ Sp (D.OEp p)} (o : Obj D p N s) : ObjMap o o (𝟙 S) where
  φ := 𝟙 _
  cart := by
    refine ⟨IsPullback.of_horiz_isIso ⟨by simp⟩, fun T x y x₀ y₀ hx hy => ?_⟩
    let j : Over.mk (T.hom ≫ 𝟙 S) ⟶ T := Over.homMk (𝟙 T.left) (by simp)
    have e₁ : x₀ = j ≫ x := Over.OverMorphism.ext (by simp [hx, j])
    have e₂ : y₀ = j ≫ y := Over.OverMorphism.ext (by simp [hy, j])
    rw [e₁, e₂, ← MonObj.comp_mul]
    simp [j]
  act a := by simp
  pol := (GlobalTheory.PolBaseChange.lbIso_refl o.PP.isLB).chartPull (Geo.Tor.chartPullId _)
    (Geo.Tor.chartPullPull _ _ _ rfl)
  eta a := by simp
section Host
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem conj_mem_type_iff (H : Host E) (τ : E →+* ℂ) :
    ((starRingEnd ℂ).comp τ) (H.rt : E) = H.rt0 ↔ ¬ τ (H.rt : E) = H.rt0 := by
  have hd : (H.d : ℂ) ≠ 0 := by exact_mod_cast H.d_prime.ne_zero
  have h0 : H.rt0 ≠ 0 := fun h1 => hd (by have h2 := H.sqrt_neg_disc_sq; rw [h1] at h2; linear_combination h2)
  have hsq : τ (H.rt : E) ^ 2 = H.rt0 ^ 2 := by rw [← map_pow, HostModel.coe_rt_sq, H.sqrt_neg_disc_sq]; simp
  rw [RingHom.comp_apply, HostModel.conj_embedding_rt]
  constructor
  · intro h h'
    rw [h'] at h
    exact h0 (by linear_combination (-1 / 2 : ℂ) * h)
  · intro h
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left h, neg_neg]
open Classical in

theorem sum_mult_eq (D : Geo.Tor.Datum H) (a : E) :
    ∑ τ : E →+* ℂ, (D.mult τ : ℂ) * τ a =
      ∑ τ ∈ Finset.univ.filter (fun τ : E →+* ℂ => τ (H.rt : E) = H.rt0),
        ((D.p : ℂ) * τ a + (D.q : ℂ) * starRingEnd ℂ (τ a)) := by
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : E →+* ℂ => τ (H.rt : E) = H.rt0)]
  congr 1
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [Geo.Tor.Datum.mult, if_pos (Finset.mem_filter.1 hτ).2]
  · refine Finset.sum_nbij' (fun τ => (starRingEnd ℂ).comp τ) (fun τ => (starRingEnd ℂ).comp τ) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact (conj_mem_type_iff H τ).2 hτ
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact fun h => (conj_mem_type_iff H τ).1 h hτ
    · intro τ _; ext x; simp
    · intro τ _; ext x; simp
    · intro τ hτ
      rw [Geo.Tor.Datum.mult, if_neg (Finset.mem_filter.1 hτ).2]
      simp
@[reducible] def Datum.ofHost (D : Geo.Tor.Datum H) : Datum E where
  bar := H.bar
  bar_eq := H.bar_eq
  w := H.w0
  w_add := by rw [HostModel.cmHost_bar_halfIntegerGenerator]; ring
  La := D.La
  fin := D.fin
  proj := D.proj
  n := D.p + D.q
  rank := D.rank
  EF := D.EF
  alt := D.alt
  unimod := D.unimod
  adj := D.adj
  sig := D.mult
  sig_conj τ := by
    unfold Geo.Tor.Datum.mult
    by_cases h : τ (H.rt : E) = H.rt0
    · rw [if_pos h, if_neg fun h' => (conj_mem_type_iff H τ).1 h' h]
    · rw [if_neg h, if_pos ((conj_mem_type_iff H τ).2 h), add_comm]
  dom := by
    obtain ⟨J, h₁, h₂, h₃, h₄⟩ := D.dom
    exact ⟨J, h₁, h₂, h₃, fun a A hA => h₄ a A _ hA (by convert sum_mult_eq D (a : E))⟩
theorem definite_ofHost_iff (D : Geo.Tor.Datum H) : (Datum.ofHost D).Definite ↔ D.p = 0 ∨ D.q = 0 := by
  obtain ⟨τ₀, h₀⟩ := HostModel.exists_embedding_rt_eq H
  constructor
  · rintro ⟨τ, hτ⟩
    change D.mult τ = 0 at hτ
    unfold Geo.Tor.Datum.mult at hτ
    split_ifs at hτ
    exacts [Or.inl hτ, Or.inr hτ]
  · rintro (h | h)
    · exact ⟨τ₀, (if_pos h₀).trans h⟩
    · exact ⟨(starRingEnd ℂ).comp τ₀, (if_neg fun h' => (conj_mem_type_iff H τ₀).1 h' h₀).trans h⟩
def TateIsoP.ofHost {D : Geo.Tor.Datum H} (p : ℕ) {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q}
    {e : ℕ → Q → Q → kˣ → Prop} (I : TateIso D k Q act e) : TateIsoP (Datum.ofHost D) p k Q act e where
  ζ := I.ζ
  ζ_prim n hn _ := I.ζ_prim n hn
  ζ_pow n m hn hm _ := I.ζ_pow n m hn hm
  ev := I.ev
  add := I.add
  lin := I.lin
  ker n hn _ := I.ker n hn
  onto n hn _ := I.onto n hn
  tower n m hn hm _ := I.tower n m hn hm
  isom n hn _ := I.isom n hn
omit [IsCMField E] in

theorem existsUnique_embedding {k : Type} [Field k] [IsAlgClosed k] (ξ : ℂ →+* k) (σ : 𝓞 E →+* k) :
    ∃! τ : E →+* ℂ, ∀ a : 𝓞 E, ξ (τ (a : E)) = σ a := by
  haveI : CharZero k := ξ.charZero_iff ξ.injective |>.1 inferInstance
  have hi : Function.Injective σ := (RingHom.injective_iff_ker_eq_bot _).2
    (Ideal.eq_bot_of_comap_eq_bot (R := ℤ) (eq_bot_iff.2 fun n hn => by simpa using hn))
  have hinj : Function.Injective fun τ : E →+* ℂ => ξ.comp τ := fun τ τ' h =>
    RingHom.ext fun x => ξ.injective (RingHom.congr_fun h x)
  have hbij : Function.Bijective fun τ : E →+* ℂ => ξ.comp τ :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by
      rw [NumberField.Embeddings.card, NumberField.Embeddings.card]⟩
  obtain ⟨τ, hτ⟩ := hbij.2 (IsFractionRing.lift (K := E) hi)
  refine ⟨τ, fun a => (RingHom.congr_fun hτ a).trans (IsFractionRing.lift_algebraMap hi a), fun τ' h => hinj ?_⟩
  rw [hτ]
  exact IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E))
    (RingHom.ext fun a => (h a).trans (IsFractionRing.lift_algebraMap hi a).symm)
theorem determinantConditionAt_of_determinantCondition (D : Geo.Tor.Datum H) (p : ℕ) {k : Type} [Field k] [IsAlgClosed k] {G : Over S} [GrpObj G]
    (act : OAct (𝓞 E) G) (x : Sp k ⟶ S) (ξ : ℂ →+* k) (h : DetCond D act x (ξ H.rt0)) :
    DetCondP (Datum.ofHost D) p act x (ξ.comp ((Datum.ofHost D).OEp p).subtype) := by
  refine ⟨ξ.comp (ZbarP p).subtype, fun y => ?_, fun σ => ?_⟩
  · simp only [RingHom.comp_apply, Subring.coe_subtype, Subring.coe_inclusion]
  obtain ⟨τ, hτ, huniq⟩ := existsUnique_embedding ξ σ
  have key : LieMult act x σ (D.mult τ) := by
    unfold Geo.Tor.Datum.mult
    split_ifs with hr
    · exact (h σ).1 (by rw [← hτ, hr])
    · exact (h σ).2 (by rw [← hτ]; exact fun h' => hr (ξ.injective h'))
  have he : ∀ τ' : E →+* ℂ, (∀ a, (ξ.comp (ZbarP p).subtype) (embP p τ' a) = σ a) ↔ τ' = τ := fun τ' =>
    ⟨fun h' => huniq τ' h', fun h' => h' ▸ hτ⟩
  rw [Finset.sum_eq_single_of_mem τ]
  · exact key
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, he]
  · intro τ' h' hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he] at h'
    exact absurd h' hne
def Obj.ofHost {D : Geo.Tor.Datum H} {l : Level H} {b : Base l ℂ} (hb : b.ρ = H.rt0) (p : ℕ) {s : S ⟶ Sp ℂ}
    (o : Geo.Tor.Obj D l b s) :
    Obj (Datum.ofHost D) p l.A (s ≫ spMap ((Datum.ofHost D).OEp p).subtype) where
  A := o.t.G
  ab := ⟨o.t.semi.comm, o.t.semi.smooth, o.proper, o.t.semi.geomConnected⟩
  act := o.t.act
  PP := o.t.PP
  cub := o.t.cub
  sym := o.t.sym
  adj := o.t.adj
  prim := o.t.prim
  ample := o.ample
  ktriv := o.ktriv
  eta := o.etaA
  eta_add := o.etaA_add
  eta_ker := o.etaA_ker
  geom k _ _ x β hx := by
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ →+* k, x ≫ s = spMap ξ :=
      ⟨(Spec.preimage (x ≫ s)).hom, (Spec.map_preimage _).symm⟩
    obtain rfl : β = ξ.comp ((Datum.ofHost D).OEp p).subtype := by
      rw [← Category.assoc, hξ] at hx
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective
        (hx.symm.trans (Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _)).symm))
    obtain ⟨hdet, I, -, hI, -⟩ := o.geom k x ξ hξ
    exact ⟨determinantConditionAt_of_determinantCondition D p _ x ξ (hb ▸ hdet), TateIsoP.ofHost p I, hI⟩
end Host
example (D : Datum F) : D.w ≠ 0 := fun h => by simpa [h] using D.w_add
example {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) :
    ¬ (Datum.ofHost (HostModel.hypDatum H)).Definite := by
  rw [definite_ofHost_iff]; simp
end GlobalTheory.UPel


