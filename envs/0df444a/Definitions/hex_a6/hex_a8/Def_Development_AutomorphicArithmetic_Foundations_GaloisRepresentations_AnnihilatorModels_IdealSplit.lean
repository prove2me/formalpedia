-- Prove2me | Definitions.hex_a6.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_IdealSplit
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_IdealSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:15:56.527469+00:00
-- url     : https://prove2.me/theorems/a6a89b41-d5f7-5e8f-88f9-d09b555c84c7
-- title:
--   Ideal Split
-- statement:
--   Definitions and structural lemmas for Ideal Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/IdealSplit.lean

import Mathlib
import Definitions.hex_e2.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PulledRead
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_84.hex_38.Thm_GlobalTheory_CompRat_Acts_corr
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory.IwLevel (InSub IsIsogDeg)
open GlobalTheory.AbDual (evc IsAdditive swap)
attribute [local instance] Ideal.Quotient.field
namespace UpperTheory.Gal.crystallineComparison.Mod
open GlobalTheory.UPel.HT.EtLev
section
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {M : Model b N} {r : ℤ}
  {w 𝔞 : Ideal (𝓞 D.F)} {j c ρ : ℕ}
structure TjE (E : EtModel b N 𝔞 ρ) {π : E.X ⟶ M.X} (mπ : ObjMap E.univ M.univ π) (T : TjD M r w j c) : Type 1 where
  Z : Scheme.{0}
  s : Z ⟶ E.X
  t : Z ⟶ E.X
  g : Z ⟶ T.Y
  pb : IsPullback s g π T.s
  tπ : t ≫ π = g ≫ T.t
  o : Obj b N (s ≫ E.s)
  o' : Obj b N (s ≫ E.s)
  ms : ObjMap o E.univ s
  mt : ObjMap o' E.univ t
  ψ : o.A ⟶ o'.A
  isog : IsPIsog c o o' ψ
  tj : IsTj r w j o o' ψ
  m₀ : ObjMap o T.o g
  m' : ObjMap o' T.o' g
  sq : m₀.φ ≫ T.ψ.left = ψ.left ≫ m'.φ
  tri : m₀.φ ≫ T.ms.φ = ms.φ ≫ mπ.φ
  tri' : m'.φ ≫ T.mt.φ = mt.φ ≫ mπ.φ
  lev : ∀ (y : D.La) (l : 𝟙_ (Over Z) ⟶ o.A), l.left ≫ ms.φ = s ≫ (E.lv y).left → (l ≫ ψ).left ≫ mt.φ = t ≫ (E.lv y).left
variable {E : EtModel b N 𝔞 ρ} {π : E.X ⟶ M.X} {mπ : ObjMap E.univ M.univ π} {T : TjD M r w j c}
def TjE.ksP (L : TjE E mπ T) (k : ℕ) : (GlobalTheory.KS.pow L.o.A k).left ⟶ (GlobalTheory.KS.pow E.univ.A k).left := GlobalTheory.KS.powMap L.s L.ms.φ L.ms.cart.1.w k
def TjE.ksR (L : TjE E mπ T) (k : ℕ) : (GlobalTheory.KS.pow L.o.A k).left ⟶ (GlobalTheory.KS.pow E.univ.A k).left :=
  (Limits.Pi.map fun _ : Fin k => L.ψ).left ≫ GlobalTheory.KS.powMap L.t L.mt.φ L.mt.cart.1.w k
structure KSOKE (L : TjE E mπ T) (k d : ℕ) : Prop where
  fin : IsFinite (L.ksP k)
  et : Etale (L.ksP k ∣_ (GlobalTheory.KS.pow E.univ.A k).left.basicOpen ((p : ℕ) : Γ((GlobalTheory.KS.pow E.univ.A k).left, ⊤)))
  deg : ∀ (K : Type) [Field K] [IsAlgClosed K], (p : K) ≠ 0 → ∀ y : Spec (CommRingCat.of K) ⟶ (GlobalTheory.KS.pow E.univ.A k).left,
    Nat.card {z : Spec (CommRingCat.of K) ⟶ (GlobalTheory.KS.pow L.o.A k).left // z ≫ L.ksP k = y} = d
def KSOKE.corr {L : TjE E mπ T} {k d : ℕ} (h : KSOKE L k d) : Corr p (GlobalTheory.KS.pow E.univ.A k).left :=
  ⟨(GlobalTheory.KS.pow L.o.A k).left, L.ksP k, L.ksR k, d, h.fin, h.et, h.deg⟩
end
def TjExF : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ), j ≤ D.n → ∃ T : TjD M r w j (p ^ (f * j)), Flat (T.s ≫ M.s)
def TjEEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j c : ℕ) (T : TjD M r w j c), Flat (T.s ≫ M.s) → ∀ (𝔞 : Ideal (𝓞 D.F)) (ρ : ℕ), 𝔞 ⊔ w = ⊤ →
    (∃ e : ℕ, uIdeal D r ^ e ≤ 𝔞) → ∀ (E : EtModel b N 𝔞 ρ) (π : E.X ⟶ M.X), π ≫ M.s = E.s → ∀ mπ : ObjMap E.univ M.univ π,
    Nonempty (TjE E mπ T)
def OrdKSE : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (ϖ : O), Irreducible ϖ → ∀ (T : ∀ j : Fin (D.n + 1), TjD M r w j (p ^ (f * j)))
    (𝔞 : Ideal (𝓞 D.F)) (ρ : ℕ) (E : EtModel b N 𝔞 ρ) (π : E.X ⟶ M.X), π ≫ M.s = E.s → Flat π →
    ∀ (mπ : ObjMap E.univ M.univ π) (L : ∀ j, TjE E mπ (T j)) (k : ℕ),
    ∃ (d : Fin (D.n + 1) → ℕ) (h : ∀ j, KSOKE (L j) k (d j)),
      (∀ j, (h j).corr.r ≫ (GlobalTheory.KS.pow E.univ.A k).hom ≫ E.s = (h j).corr.p ≫ (GlobalTheory.KS.pow E.univ.A k).hom ≫ E.s) ∧
      OrdPt p (p ^ f) D.n (fn ((GlobalTheory.KS.pow E.univ.A k).hom ≫ E.s) ϖ) fun j => (h j).corr
def OrdEmb : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (ϖ : O), Irreducible ϖ → ∀ (T : ∀ j : Fin (D.n + 1), TjD M r w j (p ^ (f * j)))
    (Y : Scheme.{0}) (h : Y ⟶ M.X), Flat h → ∀ (I : Type) (a : I → (Y ⟶ M.univ.A.left)), (∀ i, a i ≫ M.univ.A.hom = h) →
    (∀ (X : Scheme.{0}) (u v : X ⟶ Y), u ≫ h = v ≫ h → (∀ i, u ≫ a i = v ≫ a i) → u = v) →
    ∀ (C : Fin (D.n + 1) → Corr p Y) (g : ∀ j, (C j).Z ⟶ (T j).Y), (∀ j, IsPullback (C j).p (g j) h (T j).s) →
    (∀ j, (C j).r ≫ h = g j ≫ (T j).t) → (∀ j i e, (C j).r ≫ a i = (T j).img (g j) ((C j).p ≫ a i) e) →
    OrdPt p (p ^ f) D.n (fn (h ≫ M.s) ϖ) C
def CorrBC : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ), j ≤ D.n → ∀ (T : TjD M r w j (p ^ (f * j))) (Y Z : Scheme.{0}) (h : Y ⟶ M.X) (s : Z ⟶ Y)
    (g : Z ⟶ T.Y), IsPullback s g h T.s → IsFinite s ∧ Etale (s ∣_ Y.basicOpen ((p : ℕ) : Γ(Y, ⊤))) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K], (p : K) ≠ 0 → ∀ y : Spec (CommRingCat.of K) ⟶ Y,
        Nat.card {z : Spec (CommRingCat.of K) ⟶ Z // z ≫ s = y} = Nat.card (Gr (𝓞 D.F ⧸ w) (Fin D.n → 𝓞 D.F ⧸ w) j)
def UKerW : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j c : ℕ) (T : TjD M r w j c), Flat (T.s ≫ M.s) →
    ∀ (X : Over T.Y) (g : X ⟶ T.o.A), UKer r T.o T.ψ X g → KilledBy T.o w g
def IdealSplit : Prop := ∀ (A : Type) [CommRing A] [IsDedekindDomain A] (𝔞 : Ideal A) (x : A), x ≠ 0 → ∀ ρ : ℕ,
    ∃ (m : ℕ) (α : A), α - 1 ∈ 𝔞 ^ ρ ∧ ∀ a ∈ 𝔞 ^ m, a * α ∈ Ideal.span {x}
def LevPull : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (S S' : Scheme.{0}) (s : S ⟶ Sp R) (s' : S' ⟶ Sp R) (f : S' ⟶ S) (o : Obj b N s) (o₁ : Obj b N s')
    (m : ObjMap o₁ o f) (𝔞 : Ideal (𝓞 D.F)) (ρ : ℕ) (lv : D.La → (𝟙_ (Over S) ⟶ o.A)), IsEtLev o 𝔞 ρ lv →
    ∃ l : D.La → (𝟙_ (Over S') ⟶ o₁.A), IsEtLev o₁ 𝔞 ρ l ∧ ∀ y, (l y).left ≫ m.φ = f ≫ (lv y).left
def LevPush : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (r : ℤ) (w 𝔞 : Ideal (𝓞 D.F)) (ρ : ℕ), 𝔞 ⊔ w = ⊤ → (∃ e : ℕ, uIdeal D r ^ e ≤ 𝔞) →
    ∀ (S : Scheme.{0}) (s : S ⟶ Sp R) (c : ℕ) (o o' : Obj b N s) (ψ : o.A ⟶ o'.A), IsPIsog c o o' ψ →
    (∀ (X : Over S) (g : X ⟶ o.A), UKer r o ψ X g → KilledBy o w g) →
    ∀ lv : D.La → (𝟙_ (Over S) ⟶ o.A), IsEtLev o 𝔞 ρ lv → IsEtLev o' 𝔞 ρ fun y => lv y ≫ ψ
def EtInj : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (M : Model b N) (𝔞 : Ideal (𝓞 D.F)) (ρ : ℕ) (E : EtModel b N 𝔞 ρ) (π : E.X ⟶ M.X),
    π ≫ M.s = E.s → ∀ (mπ : ObjMap E.univ M.univ π) (X : Scheme.{0}) (u v : X ⟶ E.X), u ≫ π = v ≫ π →
    (∀ y, u ≫ (E.lv y).left ≫ mπ.φ = v ≫ (E.lv y).left ≫ mπ.φ) → u = v
end UpperTheory.Gal.crystallineComparison.Mod


