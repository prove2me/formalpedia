-- Prove2me | Definitions.hex_e2.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PulledRead
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PulledRead
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:16:20.460062+00:00
-- url     : https://prove2.me/theorems/e2f60f95-9cd9-5611-8da7-8daffc9fb79c
-- title:
--   Pulled Read
-- statement:
--   Definitions and structural lemmas for Pulled Read, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PulledRead.lean

import Mathlib
import Definitions.hex_b4.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PairCalc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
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
def KerAt {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {M : Model b N} {r : ℤ}
    {w : Ideal (𝓞 D.F)} {j c : ℕ} (T : TjD M r w j c) {X : Scheme.{0}} (z : X ⟶ T.Y) (a : X ⟶ M.univ.A.left) : Prop :=
  ∀ a' : Over.mk z ⟶ T.o.A, a'.left ≫ T.ms.φ = a → a' ≫ T.ψ = 1
def TanAdd : Prop :=
  ∀ (κ : Type) [Field κ] (A : Over (Sp κ)) [GrpObj A] (v va vb vc : algPt κ (DualNumber κ) ⟶ A) (a b : κ),
    Inf (TrivSqZeroExt.fstHom κ κ κ) v → va.left = spMap (epsScale a) ≫ v.left → vb.left = spMap (epsScale b) ≫ v.left →
    vc.left = spMap (epsScale (a + b)) ≫ v.left → vc = va * vb
def PulledRead : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (M : Model b N) (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ) (T : TjD M r w j c)
    (S : Scheme.{0}) (x : S ⟶ M.X) (σ : S ⟶ Sp R) (o₁ : Obj b N σ) (m₁ : ObjMap o₁ M.univ x) (y : S ⟶ T.Y), y ≫ T.s = x →
    ∀ (P : Pulled T m₁ y) (a : 𝟙_ (Over S) ⟶ o₁.A), (a ≫ P.ψ = 1 ↔ KerAt T y (a.left ≫ m₁.φ)) ∧
      ∀ h, T.img y (a.left ≫ m₁.φ) h = (a ≫ P.ψ).left ≫ P.m'.φ ≫ T.mt.φ
def SecCard : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (M : Model b N) (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ) (T : TjD M r w j c), D.m = 1 →
    ∀ (K : Type) [Field K] [IsAlgClosed K], (p : K) ≠ 0 → ∀ (x : Sp K ⟶ M.X) (y : Sp K ⟶ T.Y), y ≫ T.s = x →
    Nat.card {g : Over.mk x ⟶ M.univ.A // KilledBy M.univ w g ∧ KerAt T y g.left} = Ideal.absNorm w ^ j
def SecInj : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ), j ≤ D.n → ∀ (T : TjD M r w j (p ^ (f * j))) (K : Type) [Field K] [IsAlgClosed K], (p : K) ≠ 0 →
    ∀ (x : Sp K ⟶ M.X) (y y' : Sp K ⟶ T.Y), y ≫ T.s = x → y' ≫ T.s = x →
    (∀ g : Over.mk x ⟶ M.univ.A, KilledBy M.univ w g → (KerAt T y g.left ↔ KerAt T y' g.left)) → y = y'
def SecSurj : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ), j ≤ D.n → ∀ (T : TjD M r w j (p ^ (f * j))) (K : Type) [Field K] [IsAlgClosed K], (p : K) ≠ 0 →
    ∀ (x : Sp K ⟶ M.X) (G : Subgroup (Over.mk x ⟶ M.univ.A)), (∀ g ∈ G, KilledBy M.univ w g) →
    (∀ g ∈ G, ∀ a : 𝓞 D.F, g ≫ M.univ.act.act (algebraMap (𝓞 D.F) D.O a) ∈ G) → Nat.card G = Ideal.absNorm w ^ j →
    ∃ y : Sp K ⟶ T.Y, y ≫ T.s = x ∧ ∀ g : Over.mk x ⟶ M.univ.A, KilledBy M.univ w g → (KerAt T y g.left ↔ g ∈ G)
def WVal : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (M : Model b N) (w : Ideal (𝓞 D.F)) (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (x : Sp V ⟶ M.X),
    ∃ ρ : (Over.mk x ⟶ M.univ.A) ≃* (Over.mk (spMap (algebraMap V (FractionRing V)) ≫ x) ⟶ M.univ.A),
      (∀ g, (ρ g).left = spMap (algebraMap V (FractionRing V)) ≫ g.left) ∧ (∀ g (a : M.univ.A ⟶ M.univ.A), ρ (g ≫ a) = ρ g ≫ a) ∧
      (∀ g, KilledBy M.univ w g ↔ KilledBy M.univ w (ρ g)) ∧
      ∀ (r : ℤ) (j c : ℕ) (T : TjD M r w j c) (z : Sp V ⟶ T.Y), z ≫ T.s = x → ∀ g,
        KerAt T z g.left ↔ KerAt T (spMap (algebraMap V (FractionRing V)) ≫ z) (ρ g).left
def RankN : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)], (p : V) ≠ 0 → ∀ (x : Sp V ⟶ M.X) (W : WMod M.univ w (Over.mk x)),
    Module.Finite (𝓞 D.F ⧸ w) W.H ∧ Module.finrank (𝓞 D.F ⧸ w) W.H = D.n
def LineC : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)] [IsAlgClosed (IsLocalRing.ResidueField V)], (p : V) ≠ 0 → ∀ (x : Sp V ⟶ M.X), IsWOrd M.univ w (resPt V ≫ x) →
    ∀ W : WMod M.univ w (Over.mk x), ∃ C : Submodule (𝓞 D.F ⧸ w) W.H, Module.finrank (𝓞 D.F ⧸ w) C = 1 ∧
      ∀ a a', resPt V ≫ (W.pt a).left = resPt V ≫ (W.pt a').left ↔ a - a' ∈ C
def SecEquiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ), j ≤ D.n → ∀ (T : TjD M r w j (p ^ (f * j))) (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)], (p : V) ≠ 0 →
    ∀ (x : Sp V ⟶ M.X) (W : WMod M.univ w (Over.mk x)), ∃ e : {z : Sp V ⟶ T.Y // z ≫ T.s = x} ≃ Gr (𝓞 D.F ⧸ w) W.H j,
      ∀ z h, h ∈ (e z).1 ↔ KerAt T z.1 (W.pt h).left
def KerRead : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ) (T : TjD M r w j (p ^ (f * j))) (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)], (p : V) ≠ 0 →
    ∀ (x : Sp V ⟶ M.X) (z : Sp V ⟶ T.Y), z ≫ T.s = x → ∀ (σ : Sp (IsLocalRing.ResidueField V) ⟶ Sp O) (o₁ : Obj b N σ)
      (m₁ : ObjMap o₁ M.univ (resPt V ≫ x)) (P : Pulled T m₁ (resPt V ≫ z)), RepAlg o₁.A (UKer r o₁ P.ψ) ((p ^ f) ^ j) ∧
      ∀ a : 𝟙_ (Over (Sp (IsLocalRing.ResidueField V))) ⟶ o₁.A, UKer r o₁ P.ψ _ a ↔
        ∃ g : Over.mk x ⟶ M.univ.A, KilledBy M.univ w g ∧ KerAt T z g.left ∧ a.left ≫ m₁.φ = resPt V ≫ g.left
def CaseE : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j c : ℕ) (T : TjD M r w j c) (κ : Type) [Field κ] [IsAlgClosed κ] (x : Sp κ ⟶ M.X) (σ : Sp κ ⟶ Sp O),
    x ≫ M.s = σ → ∀ (o₁ : Obj b N σ) (m₁ : ObjMap o₁ M.univ x) (y y' : Sp κ ⟶ T.Y), y ≫ T.s = x → y' ≫ T.s = x →
    ∀ (P : Pulled T m₁ y) (P' : Pulled T m₁ y') (d : ℕ), RepAlg o₁.A (UKer r o₁ P.ψ) d → RepAlg o₁.A (UKer r o₁ P'.ψ) d →
    Nat.card {g : 𝟙_ (Over (Sp κ)) ⟶ o₁.A // UKer r o₁ P.ψ _ g} = d → (∀ g : 𝟙_ (Over (Sp κ)) ⟶ o₁.A, UKer r o₁ P.ψ _ g ↔ UKer r o₁ P'.ψ _ g) →
    y ≫ T.t = y' ≫ T.t ∧ ∀ a h h', T.img y a h = T.img y' a h'
def CaseW : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ) (j₁ : ℕ), j₁ = j + 1 → ∀ (T : TjD M r w j₁ (p ^ (f * j₁))) (T' : TjD M r w j (p ^ (f * j)))
    (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] (φ : κ →+* κ), (∀ a, φ a = a ^ p ^ f) → ∀ (x : Sp κ ⟶ M.X) (β : O →+* κ),
    x ≫ M.s = spMap β → (∀ a ∈ IsLocalRing.maximalIdeal O, β a = 0) → ∀ (o₁ : Obj b N (spMap β)) (m₁ : ObjMap o₁ M.univ x)
      (y : Sp κ ⟶ T.Y) (y' : Sp κ ⟶ T'.Y), y ≫ T.s = x → y' ≫ T'.s = x → ∀ (P : Pulled T m₁ y) (P' : Pulled T' m₁ y'),
    RepAlg o₁.A (UKer r o₁ P.ψ) ((p ^ f) ^ j₁) → RepAlg o₁.A (UKer r o₁ P'.ψ) ((p ^ f) ^ j) →
    Nat.card {g : 𝟙_ (Over (Sp κ)) ⟶ o₁.A // UKer r o₁ P'.ψ _ g} = (p ^ f) ^ j → (∀ g : 𝟙_ (Over (Sp κ)) ⟶ o₁.A, UKer r o₁ P.ψ _ g ↔ UKer r o₁ P'.ψ _ g) →
    y ≫ T.t = spMap φ ≫ y' ≫ T'.t ∧ ∀ a h h', T.img y a h = spMap φ ≫ T'.img y' a h'
def KSFin : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (M : Model b N) (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ) (T : TjD M r w j c) (k : ℕ),
    IsPullback (T.ksP k) (GlobalTheory.KS.pow T.o.A k).hom (GlobalTheory.KS.pow M.univ.A k).hom T.s ∧ IsFinite (T.ksP k) ∧
    Etale (T.ksP k ∣_ (GlobalTheory.KS.pow M.univ.A k).left.basicOpen ((p : ℕ) : Γ((GlobalTheory.KS.pow M.univ.A k).left, ⊤))) ∧
    T.ksR k ≫ (GlobalTheory.KS.pow M.univ.A k).hom = (GlobalTheory.KS.pow T.o.A k).hom ≫ T.t ∧
    ∀ (X : Scheme.{0}) (z : X ⟶ (GlobalTheory.KS.pow T.o.A k).left) (i : Fin k) h, z ≫ T.ksR k ≫ (GlobalTheory.KS.pr M.univ.A i).left =
      T.img (z ≫ (GlobalTheory.KS.pow T.o.A k).hom) (z ≫ T.ksP k ≫ (GlobalTheory.KS.pr M.univ.A i).left) h
def PowExt : Prop := ∀ (S : Scheme.{0}) (A : Over S) (k : ℕ), (Smooth A.hom → Flat (GlobalTheory.KS.pow A k).hom) ∧
    ∀ (X : Scheme.{0}) (u v : X ⟶ (GlobalTheory.KS.pow A k).left), u ≫ (GlobalTheory.KS.pow A k).hom = v ≫ (GlobalTheory.KS.pow A k).hom →
      (∀ i, u ≫ (GlobalTheory.KS.pr A i).left = v ≫ (GlobalTheory.KS.pr A i).left) → u = v
def KSDeg : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ), j ≤ D.n → ∀ (T : TjD M r w j (p ^ (f * j))) (k : ℕ),
    KSOK T k (Nat.card (Gr (𝓞 D.F ⧸ w) (Fin D.n → 𝓞 D.F ⧸ w) j))
def OrdAt : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (ϖ : O), Irreducible ϖ → ∀ (k : ℕ) (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)] [IsAlgClosed (IsLocalRing.ResidueField V)]
    (y : Sp V ⟶ (GlobalTheory.KS.pow M.univ.A k).left), GenPt (fn ((GlobalTheory.KS.pow M.univ.A k).hom ≫ M.s) ϖ) (y (IsLocalRing.closedPoint V)) →
    M.s ((y ≫ (GlobalTheory.KS.pow M.univ.A k).hom) (IsLocalRing.closedPoint V)) = IsLocalRing.closedPoint O ∧
      IsWOrd M.univ w (resPt V ≫ y ≫ (GlobalTheory.KS.pow M.univ.A k).hom)
end UpperTheory.Gal.crystallineComparison.Mod


