-- Prove2me | Definitions.hex_2b.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleOfCrystalline
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleOfCrystalline
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:09.11761+00:00
-- url     : https://prove2.me/theorems/2bb20b2a-f289-5d04-8029-56869cdeef66
-- title:
--   Admissible Of Crystalline
-- statement:
--   Definitions and structural lemmas for Admissible Of Crystalline, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/AdmissibleOfCrystalline.lean

import Mathlib
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_cb.hex_f6.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux1__94f92b22043b
import Theorems.hex_d9.hex_12.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux2__09dfafc3a222
import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_fe.hex_fd.Thm_P2M_UpperTheory_Reformulated_B_Qp7_summable_absNorm_rpow_inv__1131da3fa2ce
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_dc.hex_95.Thm_P2M_UpperTheory_Reformulated_B_RightCosetSpaceCompact_exists_isCompact_subset_mk_image__602cb71fd151
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct Module Matrix
open scoped Formalism.Per
namespace UpperTheory.Gal.crystallineComparison
def AffFinProj : Prop :=
  ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver f → AffFin Y
def HeckeRoots : Prop :=
  ∀ (K : Type) [CommRing K] (q n : ℕ) (t u : K) (β : Multiset K) (θ : ℕ → K), t ^ 2 = q → β.card = n →
    (∀ j ≤ n, θ j = u * t ^ (j * (n - j)) * β.esymm j) → heckePol q n θ = Polynomial.C u * rootPol (β.map fun b => t ^ (n - 1) * b)
def AnnMat {F G C : Type} [Field F] [CommRing C] (c : F →+* C) (s : G → C → C) (φ : C → C) (q n : ℕ) {a : ℕ}
    (M : G → Matrix (Fin a) (Fin a) F) (T : ℕ → Matrix (Fin a) (Fin a) F) : Prop :=
  ∀ x : Fin a → C, (∀ g, (M g).map c *ᵥ (fun i => s g (x i)) = x) →
    ∑ j ∈ Finset.range (n + 1), ((-1) ^ j * (q : ℤ) ^ (j.choose 2)) • ((T j).map c *ᵥ fun i => φ^[n - j] (x i)) = 0
def AnnOfMat : Prop :=
  ∀ (F G B C : Type) [Field F] [Group G] [CommRing B] [Algebra F B] [CommRing C] (σ : G → End F B) (ψ : End F B)
    (c : F →+* C) (s : G → C → C) (φ : C → C) (e : B ≃+* C), (∀ z, e (algebraMap F B z) = c z) → (∀ g b, e (σ g b) = s g (e b)) →
    (∀ b, e (ψ b) = φ (e b)) → ∀ (V : Type) [AddCommGroup V] [Module F V] (a : ℕ) (b : Basis (Fin a) F V) (ρ : Representation F G V)
    (q n : ℕ) (T : ℕ → End F V), AnnMat c s φ q n (fun g => LinearMap.toMatrix b b (ρ g)) (fun j => LinearMap.toMatrix b b (T j)) →
      AnnD σ ψ q n ρ T
def AdmOfCrys : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V]
    (ρ : Representation ℚ_[l] ↥(GK K) V), IsCrys (P.PD K) ρ → admitted (σCr P K) (finrank ℚ_[l] ↥(K0 K)) ρ
def AnnTied : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (K : FinExt l)
    (c : ℚ_[l] →+* Formalism.Per.Bcris l), (∀ z : ℤ_[l], c (z : ℚ_[l]) = Formalism.Per.zB l z) →
    ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (a : ℕ) (b : Basis (Fin a) ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK K) V)
      (f q n : ℕ) (T : ℕ → End ℚ_[l] V),
      AnnMat c (fun (g : ↥(GK K)) x => Formalism.Per.σB (g : GQ l) x) (⇑(Formalism.Per.φB l))^[f] q n (fun g => LinearMap.toMatrix b b (ρ g))
        (fun j => LinearMap.toMatrix b b (T j)) → AnnD (σCr P K) (ψCr P f) q n ρ T
def JoinSt : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (K LL : FinExt l)
    (c : ℚ_[l] →+* Formalism.Per.Bcris l), (∀ z : ℤ_[l], c (z : ℚ_[l]) = Formalism.Per.zB l z) →
    ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (a : ℕ) (b : Basis (Fin a) ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK K) V)
      (f q n : ℕ) (T : ℕ → End ℚ_[l] V), IsCrys (P.PD K) ρ →
      AnnMat c (fun (g : ↥(GK K)) x => Formalism.Per.σB (g : GQ l) x) (⇑(Formalism.Per.φB l))^[f] q n (fun g => LinearMap.toMatrix b b (ρ g))
        (fun j => LinearMap.toMatrix b b (T j)) →
    ∀ (U : Type) [AddCommGroup U] [Module ↥LL.1 U] (ρU : Representation ↥LL.1 ↥(GK K) U) (i : U →ₗ[↥LL.1] ↥LL.1 ⊗[ℚ_[l]] V)
      (TU : ℕ → End ↥LL.1 U) (θ : ℕ → ↥LL.1),
      Inter ρU (extRep ↥LL.1 ρ) i → Function.Injective i → (∀ j u, i (TU j u) = (T j).baseChange ↥LL.1 (i u)) →
      (∀ j g, Commute (TU j) (ρU g)) → (∀ j j', Commute (TU j) (TU j')) → (∀ j ≤ n, IsNilpotent (TU j - θ j • (1 : End ↥LL.1 U))) →
    ∀ (W : Type) [AddCommGroup W] [Module ↥LL.1 W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] ↥LL.1 W] (ρW : Representation ↥LL.1 ↥(GK K) W)
      (I : Type) [Finite I] (C : I → Type) [∀ a, AddCommGroup (C a)] [∀ a, Module ↥LL.1 (C a)]
      (ρC : ∀ a, Representation ↥LL.1 ↥(GK K) (C a)) (e : ∀ a, W →ₗ[↥LL.1] C a),
      (∀ a, Subq ρU (ρC a)) → (∀ a, Inter ρW (ρC a) (e a)) → (∀ v, (∀ a, e a v = 0) → v = 0) →
      NilD (σSt P K) (ψSt P f) ρW (heckePol q n θ)
end UpperTheory.Gal.crystallineComparison


