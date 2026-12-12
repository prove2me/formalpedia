-- Prove2me | Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:50:04.964356+00:00
-- url     : https://prove2.me/theorems/8e80b8df-a51a-5cd4-bc5d-b65bb2f46ac5
-- title:
--   Frob Field Exists
-- statement:
--   Definitions and structural lemmas for Frob Field Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/FrobFieldExists.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsCyclicClassPolynomial
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
open CategoryTheory Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory.AV GlobalTheory.AV.AbVar
namespace GlobalTheory.HT
def frobMin {k : Type} [Field k] [Fintype k] (A : AbVar k) : ℚ[X] := minpoly ℚ (toEnd0 A (frob A))
def IsFrobField {k : Type} [Field k] [Fintype k] (A : AbVar k) (F : Type) [Field F] [CharZero F]
    [Algebra F (End0 A)] (π : F) : Prop :=
  algebraMap F (End0 A) π = toEnd0 A (frob A) ∧ Algebra.adjoin ℚ {π} = ⊤
def TateQ : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (l : ℕ) [Fact l.Prime], (l : k) ≠ 0 → ∀ A B : AbVar k,
    Function.Injective (tateHomQ l A B) ∧ LinearMap.range (tateHomQ l A B) = galHomV l A B
def FrobFieldExists : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (A : AbVar k), IsSimple A →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F (End0 A)) (π : F), IsFrobField A F π
def Structure : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (A : AbVar k), IsSimple A →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra F (End0 A)] (π : F), IsFrobField A F π →
      IsWeil (Fintype.card k) π ∧ Algebra.IsCentral F (End0 A) ∧ IsSimpleRing (End0 A) ∧
      (∀ x : End0 A, x ≠ 0 → IsUnit x) ∧
      ∃ d : ℕ, Module.finrank F (End0 A) = d ^ 2 ∧ 2 * A.dim = d * Module.finrank ℚ F ∧
        (charpoly (frob A)).map (algebraMap ℤ ℚ) = minpoly ℚ π ^ d ∧
        ∀ v : HeightOneSpectrum (𝓞 F), ((ringChar k : ℕ) : 𝓞 F) ∉ v.asIdeal →
          Nonempty (v.adicCompletion F ⊗[F] End0 A ≃ₐ[v.adicCompletion F]
            Matrix (Fin d) (Fin d) (v.adicCompletion F))
def InvAtP : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (A : AbVar k), IsSimple A →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra F (End0 A)] (π : F), IsFrobField A F π →
      ∀ (p a f m : ℕ) (v : HeightOneSpectrum (𝓞 F)), p.Prime → Fintype.card k = p ^ a →
        Ideal.absNorm v.asIdeal = p ^ f → v.valuation F π = WithZero.exp (-(m : ℤ)) →
        HasInv (v.adicCompletionIntegers F) (v.adicCompletion F) (v.adicCompletion F ⊗[F] End0 A)
          ((m : ℚ) * f / a)
def InvAtReal : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (A : AbVar k), IsSimple A →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra F (End0 A)] (π : F), IsFrobField A F π →
      ∀ [Algebra F ℝ], ∃ n : ℕ,
        Nonempty (ℝ ⊗[F] End0 A ≃ₐ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ))
def Injective : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (A B : AbVar k), IsSimple A → IsSimple B →
    (Isog A B ↔ frobMin A = frobMin B)
def Honda : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (L : Type) [Field L] [CharZero L] (π : L), IsWeil (Fintype.card k) π →
    ∃ A : AbVar k, IsSimple A ∧ frobMin A = minpoly ℚ π
def HondaTate : Prop :=
  FrobFieldExists ∧ Structure ∧ InvAtP ∧ InvAtReal ∧ Injective ∧ Honda
def IsCMSet (L : Type) [Field L] [NumberField L] [IsCMField L] (S : Finset (L ≃ₐ[ℚ] L)) : Prop :=
  ∀ s, s ∈ S ↔ (IsCMField.complexConj L).restrictScalars ℚ * s ∉ S
def IsCMData {L : Type} [Field L] [NumberField L] (S : Finset (L ≃ₐ[ℚ] L)) {k : Type} [Field k] (A : AbVar k)
    (ι : 𝓞 L →+* End A) (j : 𝓞 L →+* k) : Prop :=
  2 * A.dim = Module.finrank ℚ L ∧
    ∃ a : ReciprocityTheory.ChartRestriction.G.Geo.Tor.OAct (𝓞 L) A.X, (∀ x, Hom.hom (ι x) = a.act x) ∧
      (open Classical in IsLieType a fun s : S =>
        j.comp (RingOfIntegers.mapRingHom (s.1 : L →+* L)))
def IsDieudonne {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [PerfectRing k p]
    (A : AbVar k) {M : Type} [AddCommGroup M] [Module (WittVector p k) M]
    (ρ : (End A)ᵐᵒᵖ →+* Module.End (WittVector p k) M)
    (Φ : M →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M) : Prop :=
  Module.Free (WittVector p k) M ∧ Module.Finite (WittVector p k) M ∧
    Module.finrank (WittVector p k) M = 2 * A.dim ∧ (∀ f m, Φ (ρ f m) = ρ f (Φ m)) ∧
    (∀ a, Fintype.card k = p ^ a → ∀ m, Φ^[a] m = ρ (MulOpposite.op (frob A)) m) ∧
    ∀ f : End A, IsIsogeny (A := A) (B := A) f → Function.Bijective (ρ (MulOpposite.op f)) → ¬ p ∣ deg (A := A) (B := A) f
end GlobalTheory.HT


