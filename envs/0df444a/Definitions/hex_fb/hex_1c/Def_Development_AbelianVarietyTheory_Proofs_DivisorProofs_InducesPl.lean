-- Prove2me | Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:41:34.097243+00:00
-- url     : https://prove2.me/theorems/fb1c6dfc-d200-5fe0-acf4-11c9ada771ec
-- title:
--   Induces Pl
-- statement:
--   Definitions and structural lemmas for Induces Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducesPl.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_9c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordAtConstMulIff
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.Toroidal
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace GlobalTheory.DetHT
section Defs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
def lnDet {X : Scheme.{0}} (t : SAB H X) (p : ℕ) [Fact p.Prime] (x : Sp ℂ_[p] ⟶ X)
    (u : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber ℂ_[p]) ⟶ t.G.left)) (τ : E →+* ℂ) : ℝ :=
  ∑ i, Real.log (Pad.grNorm t x (latHT t p x) (u τ) i) - ∑ j, Real.log (Pad.grNorm t x (latHT t p x) (u (conjEmb τ)) j)
variable {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
def InducesPl (la : HeightOneSpectrum (𝓞 c.F)) (p : ℕ) [Fact p.Prime] [Algebra c.F ℂ_[p]] : Prop :=
  ∀ a : c.F, ‖algebraMap c.F ℂ_[p] a‖ ≤ 1 ↔ la.valuation c.F a ≤ 1
variable {p : ℕ} [Fact p.Prime]
def IsAlgFr [Algebra c.F ℂ_[p]] (P : FrPt Xo c ℂ_[p]) : Prop :=
  ∃ (K : Type) (_ : Field K) (k : K →+* ℂ_[p]) (z : Sp K ⟶ Xo.XF c), (∀ a : K, IsAlgebraic ℤ a) ∧ GlobalTheory.AllWt.ptF P = spMap k ≫ z
def IsTestAt (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) [Algebra c.F ℂ_[p]] (P : FrPt Xo c ℂ_[p]) (yb : Sp 𝓞_ℂ_[p] ⟶ Z.X) : Prop :=
  spMap (algebraMap 𝓞_ℂ_[p] ℂ_[p]) ≫ yb = GlobalTheory.AllWt.ptF P ≫ Z.j ∧
    ∃ (T : CDVR) (kO : T.V →+* 𝓞_ℂ_[p]) (yT : Sp T.V ⟶ Z.X), T.FinRes ∧ Function.Injective kO ∧ spMap kO ≫ yT = yb
def PtAt [StarRing (𝓞 E)] (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (yb : Sp 𝓞_ℂ_[p] ⟶ Z.X) (yy : Sp ℂ_[p] ⟶ Xo.XF c)
    (Q : PtP E p) (π : Q.G.left ⟶ Z.t.G.left) (ψ : Q.A.A.left ⟶ Z.oF.t.G.left) : Prop :=
  spMap (algebraMap 𝓞_ℂ_[p] ℂ_[p]) ≫ yb = yy ≫ Z.j ∧ IsGrpPullback Q.G Z.t.G yb π ∧
    (∀ a, (Q.oG.act a).left ≫ π = π ≫ (Z.t.act.act a).left) ∧ IsGrpPullback Q.A.A Z.oF.t.G yy ψ ∧
    ψ ≫ Z.m.φ = Q.gen ≫ π
def DetConst (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (Zc : Formalism.L2.Pj.Comp Xo c) (τ : E →+* ℂ) (f : Rul Xo c) : Prop :=
  ∀ (la : HeightOneSpectrum (𝓞 c.F)) (p : ℕ) [Fact p.Prime], ∃ ρ : ℝ, ∀ [Algebra c.F ℂ_[p]], InducesPl la p →
    ∀ P : FrPt Xo c ℂ_[p], IsAlgFr P → GlobalTheory.AllWt.LiesOn Zc P → evR Xo c f P ≠ 0 ∧
      Real.log ‖evR Xo c f P‖ + lnDet Z.t p (GlobalTheory.AllWt.ptF P ≫ Z.j) (frameOf Z P).v τ = ρ
end Defs
def RegLocSt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : GlobalTheory.Mean4O.Cover Y) (U W : V.X.Opens), (W : Set V.X).Nonempty →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (g : V.X.functionField),
    (∀ (e : TrueGeo.Ext v) (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X),
      z ≫ V.π ≫ Y.str = spMap (algebraMap F (AlgebraicClosure F)) → spMap e.O.subtype ≫ yt = z ≫ V.j → ⊤ ≤ yt ⁻¹ᵁ U →
      below (z ≫ V.j) ∈ W → e.w (TrueGeo.valAt (z ≫ V.j) g) ≤ 1) →
    ∀ x ∈ U, (V.p x).asIdeal = v.asIdeal → RegAt x g
def GeoSt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : GlobalTheory.Mean4O.Cover Y) (L : HermLB V.p) (f : Y.X → Y.Fn)
    (a : ∀ σ : F →+* ℂ, TrueGeo.Pts Y σ → ℝ) (lg : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → TrueGeo.AlgPt Y → ℝ),
    Norms V L f a lg → ∀ (s : Y.Fn) (W : Y.X.Opens), (W : Set Y.X).Nonempty → ∀ l : ℕ, l.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → ∃ ρ : ℝ, ∀ (e : TrueGeo.Ext v) (y : TrueGeo.AlgPt Y),
      below y.1 ∈ W → UnitAt (below y.1) (s / f (below y.1)) ∧
        Real.log (e.w (TrueGeo.valAt y.1 (s / f (below y.1)))) + lg v e y = ρ) → NefOver L l
def AnyLevSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l), 1 ≤ Dw.p + Dw.q → (∀ q : ℕ, q.Prime → l.GoodAt q) →
    (∃ D₁ : Datum H, D₁.p = 1 ∧ D₁.q = 0) → GlobalTheory.CompRat.CurveOver H c.F l.M' →
    ∀ (Zc : Formalism.L2.Pj.Comp Xo c) (τ : Psi H), ∃ f ∈ secZ Xo c (exOf Dw (flatWt Dw τ) 0),
      ∀ la : HeightOneSpectrum (𝓞 c.F), ∃ ρ : ℝ, ∀ w ∈ htValOn Zc la, w f = (ρ : EReal)
def TestPtSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) (p : ℕ) [Fact p.Prime]
    [Algebra c.F ℂ_[p]] (P : FrPt Xo c ℂ_[p]), IsAlgFr P → ∃ yb, IsTestAt Z P yb
def ExFrameSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l), 1 ≤ Dw.p + Dw.q →
    ∀ (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) (Zc : Formalism.L2.Pj.Comp Xo c)
    (la : HeightOneSpectrum (𝓞 c.F)) (p : ℕ) [Fact p.Prime] [Algebra c.F ℂ_[p]], InducesPl la p →
    ∀ (P : FrPt Xo c ℂ_[p]) (yb : Sp 𝓞_ℂ_[p] ⟶ Z.X), IsTestAt Z P yb → GlobalTheory.AllWt.LiesOn Zc P →
    ∃ y : FrPt Xo c ℂ_[p], (fun f => val_vw la p (Valued.v : Valuation ℂ_[p] ℝ≥0) (evR Xo c f y)) ∈ htValOn Zc la ∧
      GlobalTheory.AllWt.ptF y = GlobalTheory.AllWt.ptF P ∧
      letI := H.starRing; ∃ (Q : PtP E p) (π : Q.G.left ⟶ Z.t.G.left) (ψ : Q.A.A.left ⟶ Z.oF.t.G.left) (z : FrPt Xo c ℂ_[p]),
        PtAt Z yb (GlobalTheory.AllWt.ptF P) Q π ψ ∧ IsHTChange Q (ψ ≫ Z.m0.toSABMap.φ) z y
def BridgeSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0})
    [IsLocallyNoetherian X] [X.IsSeparated] (t : SAB H X) (p : ℕ) [Fact p.Prime] [StarRing (𝓞 E)] (Q : PtP E p)
    (yb : Sp 𝓞_ℂ_[p] ⟶ X) (π : Q.G.left ⟶ t.G.left), IsGrpPullback Q.G t.G yb π →
    ∀ (n : ℕ) (x : Fin n → LieG Q.Gt) (u : Fin n → (Sp (DualNumber ℂ_[p]) ⟶ t.G.left)),
    (∀ j, LieTie Q (Q.gen ≫ π) (x j) (u j)) → ∀ (a : Fin n → ℂ_[p]) (w : Sp (DualNumber ℂ_[p]) ⟶ t.G.left),
    IsCombAtG t (spMap (algebraMap 𝓞_ℂ_[p] ℂ_[p]) ≫ yb) u a w →
      (w ∈ latHT t p (spMap (algebraMap 𝓞_ℂ_[p] ℂ_[p]) ≫ yb) ↔ ∑ j, a j • Q.bLie (x j) ∈ Q.latT)
def EigSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (p : ℕ)
    [Fact p.Prime], ∃ δ : ℂ_[p], δ ≠ 0 ∧ ∀ (l : Level H) (c : Coeff l) [Algebra c.F ℂ_[p]] [StarRing (𝓞 E)] (Q : PtP E p)
      (τ : Psi H) (w : Q.V), w ∈ Q.eigV (embInt c Q.integers τ.1) → (w ∈ htLat c Q τ.1 ↔ δ • w ∈ Q.latT)
def CovolSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Scheme.{0}) (t : SAB H X)
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (x : Sp C ⟶ X) (Λ : Set (Sp (DualNumber C) ⟶ t.G.left))
    (m : ℕ) (u u' : Fin m → (Sp (DualNumber C) ⟶ t.G.left)) (g : Matrix (Fin m) (Fin m) C) (δ : C), δ ≠ 0 →
    (∀ k, IsTanAtG t x (u' k)) → (∀ a a' w, IsCombAtG t x u' a w → IsCombAtG t x u' a' w → a = a') →
    (∀ a w, IsCombAtG t x u' a w → (w ∈ Λ ↔ ∀ i, ‖δ * a i‖ ≤ 1)) → (∀ i, IsCombAtG t x u' (g i) (u i)) → g.det ≠ 0 →
    ∑ i, Real.log (Pad.grNorm t x Λ u i) = Real.log ‖g.det‖ + m * Real.log ‖δ‖
def PointSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (τ : Psi H) (p : ℕ) [Fact p.Prime], ∃ K : ℝ, ∀ (l : Level H) (Xo : Moduli Dw l) (c : Coeff l)
    (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) [Algebra c.F ℂ_[p]],
    ∀ f ∈ secZ Xo c (exOf Dw (flatWt Dw τ) 0), ∀ (P y z : FrPt Xo c ℂ_[p]) (yb : Sp 𝓞_ℂ_[p] ⟶ Z.X),
    GlobalTheory.AllWt.ptF y = GlobalTheory.AllWt.ptF P →
    letI := H.starRing; ∀ (Q : PtP E p) (π : Q.G.left ⟶ Z.t.G.left) (ψ : Q.A.A.left ⟶ Z.oF.t.G.left),
      PtAt Z yb (GlobalTheory.AllWt.ptF P) Q π ψ → IsHTChange Q (ψ ≫ Z.m0.toSABMap.φ) z y → evR Xo c f y ≠ 0 →
      evR Xo c f P ≠ 0 ∧ Real.log ‖evR Xo c f P‖ + lnDet Z.t p (GlobalTheory.AllWt.ptF P ≫ Z.j) (frameOf Z P).v τ.1 =
        Real.log ‖evR Xo c f y‖ + K
def FlagSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F))
    (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (Y : FlagCpt Z e) (Zc : Formalism.L2.Pj.Comp Xo c) (τ : Psi H),
    ∀ f ∈ secZ Xo c (exOf Dw (flatWt Dw τ) 0), (letI := (constF e Y.Y).toAlgebra; GlobalTheory.AllWt.LiesOn Zc Y.y0) →
    DetConst Z Zc τ.1 f → ∀ (N : ℕ), Dw.p + Dw.q = N → ∀ (a : ℕ → Bool) (R : Option ℝ) (v : HeightOneSpectrum (𝓞 F)),
    a (resP v) = true → ∃ ρ : ℝ, ∀ (ε : TrueGeo.Ext v) (y : TrueGeo.AlgPt Y.Y), Y.π (below y.1) ∉ genBd Z →
      UnitAt (below y.1) (Y.val f / ∏ i : Fin N, genAt (divOf Y (expo Dw (rootSym Dw a R τ.1 i))) (below y.1)) ∧
      Real.log (ε.w (TrueGeo.valAt y.1
        (Y.val f / ∏ i : Fin N, genAt (divOf Y (expo Dw (rootSym Dw a R τ.1 i))) (below y.1)))) +
        ∑ i : Fin N, lgOf Y (rootSym Dw a R τ.1 i) v ε y = ρ
end GlobalTheory.DetHT
end


