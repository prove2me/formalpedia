-- Prove2me | Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:00:57.373632+00:00
-- url     : https://prove2.me/theorems/f5996809-8921-529e-b17e-068433ca7f1b
-- title:
--   Torus Hom Of Iff
-- statement:
--   Definitions and structural lemmas for Torus Hom Of Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusHomOfIff.lean

import Mathlib
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIso
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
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
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
namespace GlobalTheory.Mum.Two
def TorusHomOf {S : Scheme.{0}} {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (h : X' → X)
    (t : splitTorus S X ⟶ splitTorus S X') : Prop :=
  ∀ χ : X', res (fun x _ => show t.left.base x ∈ (⊤ : TopologicalSpace.Opens _) from trivial)
    (pullU t.left ⊤ (charUnit S X' χ)) = charUnit S X (h χ)
variable {R : Type} [CommRing R] [IsDomain R]
instance nonempty_av {S : Type} [CommRing S] [IsDomain S] (P : PolAV (Sp S)) : Nonempty P.A.left :=
  ⟨eSec P.A (⊥ : PrimeSpectrum S)⟩
abbrev JN (D₁ D₂ : DegPre R) : LB (D₁.P.A.left ⨿ D₂.P.A.left) := join D₁.P.L D₂.P.L
abbrev CmpLB (D₁ D₂ : DegPre R) (a : D₁.P.A ⟶ D₂.P.A) (χ₁ : D₁.X) (χ₂ : D₂.X) : LB D₁.P.A.left :=
  LB.LinComb (JN D₁ D₂) (Sum.elim (fun k => D₁.Oφ (𝟙 _) χ₁ k ≫ coprod.inl) (fun k => D₂.Oφ a χ₂ k ≫ coprod.inr))
    (Sum.elim Oε Oinvε)
def Nrm {D₁ D₂ : DegPre R} {a : D₁.P.A ⟶ D₂.P.A} {χ₁ : D₁.X} {χ₂ : D₂.X} (u : LB.Gen (CmpLB D₁ D₂ a χ₁ χ₂)) : Prop :=
  u.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp R) (z : Z) (J), Good (JN D₁ D₂) z J → val u (r ≫ eSec D₁.P.A) z J = 1
def Act (D₁ D₂ : DegPre R) (a : D₁.P.A ⟶ D₂.P.A) (h : D₂.X →+ D₁.X) {F : Type} [Field F] [Algebra (FractionRing R) F]
    (g : GtPtF D₁ F) (g' : GtPtF D₂ F) : Prop :=
  g'.b = g.b ≫ a ∧ ∀ (χ : D₂.X) (u : LB.Gen (CmpLB D₁ D₂ a (h χ) χ)), Nrm u → ∀ z J, Good (JN D₁ D₂) z J →
    val (g'.s χ) (𝟙 _) z (rr J) = val (g.s (h χ)) (𝟙 _) z (rl J) * val u g.b.left z J
variable {I : Ideal R} {D₁ D₂ : DegData R I} {A₁ A₂ : PolAV (Sp (FractionRing R))}
  {G₁ G₂ : Over (Sp R)} [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂]
def Over₀ (U₁ : UnifPre I D₁ A₁ G₁) (U₂ : UnifPre I D₂ A₂ G₂) (a : G₁ ⟶ G₂) (b : D₁.toPre.P.A ⟶ D₂.toPre.P.A) : Prop :=
  ∀ e, (Over.pullback (thick R I e)).map a ≫ (U₂.gt e).q = (U₁.gt e).q ≫ (Over.pullback (thick R I e)).map b
def OnTorus (U₁ : UnifPre I D₁ A₁ G₁) (U₂ : UnifPre I D₂ A₂ G₂) (a : G₁ ⟶ G₂) (h : D₂.toPre.X → D₁.toPre.X) : Prop :=
  ∀ e, ∃ t : splitTorus (Sp (R ⧸ I ^ (e + 1))) D₁.toPre.X ⟶ splitTorus (Sp (R ⧸ I ^ (e + 1))) D₂.toPre.X,
    TorusHomOf h t ∧ (U₁.gt e).i ≫ (Over.pullback (thick R I e)).map a = t ≫ (U₂.gt e).i
def Lin (U₁ : UnifPre I D₁ A₁ G₁) (U₂ : UnifPre I D₂ A₂ G₂) (a : G₁ ⟶ G₂) (b : D₁.toPre.P.A ⟶ D₂.toPre.P.A)
    (h : D₂.toPre.X →+ D₁.toPre.X) : Prop :=
  IsMonHom a ∧ IsMonHom b ∧ Over₀ U₁ U₂ a b ∧ OnTorus U₁ U₂ a h
def Coord (U₁ : UnifPre I D₁ A₁ G₁) (U₂ : UnifPre I D₂ A₂ G₂) (a : G₁ ⟶ G₂) (b : D₁.toPre.P.A ⟶ D₂.toPre.P.A)
    (h : D₂.toPre.X →+ D₁.toPre.X) : Prop :=
  ∀ χ, ∃ u : LB.Gen (CmpLB D₁.toPre D₂.toPre b (h χ) χ), Nrm u ∧
    ∀ (e : ℕ) (Z : Scheme.{0}) (x : Z ⟶ (thickObj R I e G₁).left) (z : Z) (J), Good (JN D₁.toPre D₂.toPre) z J →
      val ((U₂.gt e).t χ) (x ≫ ((Over.pullback (thick R I e)).map a).left) z (rr J) =
        val ((U₁.gt e).t (h χ)) x z (rl J) * val u (x ≫ (U₁.gt e).pG.left) z J
def Gen₀ (U₁ : UnifPre I D₁ A₁ G₁) (U₂ : UnifPre I D₂ A₂ G₂) (a : G₁ ⟶ G₂) (c : A₁.A ⟶ A₂.A) : Prop :=
  (Over.pullback (jK R)).map a ≫ U₂.gen.hom = U₁.gen.hom ≫ c
def CrossH {F : Type} [Field F] [Algebra (FractionRing R) F] (c : A₁.A ⟶ A₂.A) {j j' : ℕ} (t₁ t₂ : SecA A₂ F j)
    (t₁' t₂' : SecA A₁ F j') : Prop :=
  ∀ z J₁ J₂, Good A₁.L z J₁ → Good A₂.L z J₂ →
    sA t₁ (TFK (R := R) F ◁ c).left z J₂ * sA t₂' (𝟙 _) z J₁ = sA t₂ (TFK (R := R) F ◁ c).left z J₂ * sA t₁' (𝟙 _) z J₁
def Key (U₁ : UnifPre I D₁ A₁ G₁) (U₂ : UnifPre I D₂ A₂ G₂) (c : A₁.A ⟶ A₂.A) (b : D₁.toPre.P.A ⟶ D₂.toPre.P.A)
    (h : D₂.toPre.X →+ D₁.toPre.X) (F : Type) [Field F] [Algebra (FractionRing R) F] : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (p : QkPt D₁.toPre F k) (x : TFK (R := R) F ⟶ A₁.A), QkToAkU U₁ F k p x →
    ∀ g', Act D₁.toPre D₂.toPre b h p.g g' → ∃ p' : QkPt D₂.toPre F k, p'.g = g' ∧ QkToAkU U₂ F k p' (x ≫ c)
end GlobalTheory.Mum.Two


