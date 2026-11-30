-- Prove2me | Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:50.598912+00:00
-- url     : https://prove2.me/theorems/f99971ce-73c5-5ea5-b711-a8e5c5a89567
-- title:
--   Frobenius Pow Uniformizer Factorisation
-- statement:
--   Definitions and structural lemmas for Frobenius Pow Uniformizer Factorisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_82.hex_81.Thm_Formalism_RepresentationBoundsCohomology_N2_descent_cost_all
import Theorems.hex_b5.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters
import Theorems.hex_c5.hex_24.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters_extended
import Theorems.hex_54.hex_70.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_and_w_all
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section Zl
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {H : LocHW l P}
theorem zl_map_eq (LL : FinExt l) (z : ℤ_[l]) :
    algebraMap ℤ_[l] ↥LL.1 z = algebraMap ℚ_[l] ↥LL.1 (z : ℚ_[l]) :=
  IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥LL.1 z
theorem zl_inj_LL (LL : FinExt l) : Function.Injective (algebraMap ℤ_[l] ↥LL.1) := by
  intro a b hab
  rw [zl_map_eq, zl_map_eq] at hab
  exact Subtype.ext ((algebraMap ℚ_[l] ↥LL.1).injective hab)
theorem zl_map_O (LL : FinExt l) (z : ℤ_[l]) :
    algebraMap ↥(OL LL) ↥LL.1 (algebraMap ℤ_[l] ↥(OL LL) z) = algebraMap ℤ_[l] ↥LL.1 z := rfl
theorem zl_inj_O (LL : FinExt l) : Function.Injective (algebraMap ℤ_[l] ↥(OL LL)) := by
  intro a b hab
  apply zl_inj_LL LL
  rw [← zl_map_O, ← zl_map_O, hab]
theorem zl_O_inj (LL : FinExt l) : Function.Injective (algebraMap ↥(OL LL) ↥LL.1) :=
  Subtype.val_injective
variable {P}
theorem zl_chi_int {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
    (g : (H.W K s LL h).Gam) :
    ∃ y : ℤ_[l], algebraMap ℤ_[l] ↥(OL LL) y = (((H.W K s LL h).χΓ g : (↥(OL LL))ˣ) : ↥(OL LL)) := by
  obtain ⟨g', rfl⟩ := (H.W K s LL h).resΓ_onto g
  have h1 := (H.W K s LL h).χΓ_res g'
  have hint : IsIntegral ℤ_[l] (algebraMap ℚ_[l] ↥LL.1 (((P.PD K).χ g' : ℚ_[l]ˣ) : ℚ_[l])) := by
    rw [← h1]
    exact (((H.W K s LL h).χΓ ((H.W K s LL h).resΓ g') : (↥(OL LL))ˣ) : ↥(OL LL)).2
  have hint' : IsIntegral ℤ_[l] (((P.PD K).χ g' : ℚ_[l]ˣ) : ℚ_[l]) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ_[l] ↥LL.1).injective).1 hint
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[l]) (K := ℚ_[l])).1 hint'
  refine ⟨y, ?_⟩
  apply zl_O_inj LL
  rw [h1, zl_map_O, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥LL.1, hy]
theorem chi_zl {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
    (g : (H.W K s LL h).Gam) :
    ∃ z : ℤ_[l]ˣ, algebraMap ℤ_[l] ↥(OL LL) (z : ℤ_[l]) =
      (((H.W K s LL h).χΓ g : (↥(OL LL))ˣ) : ↥(OL LL)) := by
  obtain ⟨y, hy⟩ := zl_chi_int h g
  obtain ⟨y', hy'⟩ := zl_chi_int h g⁻¹
  have h1 : y * y' = 1 := by
    apply zl_inj_O LL
    rw [map_mul, hy, hy', map_inv, Units.mul_inv, map_one]
  exact ⟨⟨y, y', h1, by rw [mul_comm]; exact h1⟩, hy⟩
end Zl
example {l : ℕ} [Fact l.Prime] (LL : FinExt l) : IsDomain ↥(OL LL) := inferInstance
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section PartR
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {H : LocHW l P}
def coreHval {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    v (algebraMap O LL (u₁ W ^ r - 1)) = ((1 + padicValNat PD.p r : ℕ) : WithTop ℚ)
def coreHleg (p : ℕ) : Prop :=
  ∀ r : ℕ, ((r + padicValNat p r.factorial : ℕ) : ℚ) ≤ r * p / ((p : ℚ) - 1)
end PartR
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section PartH1
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
abbrev P9π₀ (W : LocWach PD LL O v n) : Prop :=
  Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
    (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))
def coreHgr (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) : Prop :=
  ∀ (r : ℕ) (x : W.DD T), InNΔi W T i x → ∃ x', InNΔi W T i x' ∧
    W.γ T (W.π₀ ^ r • x) - W.π₀ ^ r • x = (u₁ W ^ r - 1) • (W.π₀ ^ r • x) + W.π₀ ^ (r + 1) • x'
end PartH1
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Finset
section Seq
variable {α : Type} (Q : ℕ → (ℕ → α) → Prop) (a : α) (h1 : ∀ c : ℕ → α, c 0 = a → Q 1 c)
  (hstep : ∀ R : ℕ, 1 ≤ R → ∀ c : ℕ → α, Q R c → ∃ e, Q (R + 1) (Function.update c R e))
def h3F : (n : ℕ) → {c : ℕ → α // c 0 = a ∧ Q (n + 1) c}
  | 0 => ⟨fun _ => a, rfl, h1 _ rfl⟩
  | n + 1 => ⟨Function.update (h3F n).1 (n + 1)
      (Classical.choose (hstep (n + 1) (by omega) _ (h3F n).2.2)),
      by rw [Function.update_of_ne (by omega)]; exact (h3F n).2.1,
      Classical.choose_spec (hstep (n + 1) (by omega) _ (h3F n).2.2)⟩
end Seq
section Abs
variable {O A LL D : Type} [CommRing O] [CommRing A] [Algebra O A] [Field LL] [Algebra O LL]
  [AddCommGroup D] [Module O D] [Module A D] [IsScalarTower O A D]
def h3β {d : ℕ} (b : Fin d → D) (y : Fin d → O) : D := ∑ m, y m • b m
structure GammaEquationHypotheses (v : AddValuation LL (WithTop ℚ)) (p : ℕ) (P : A) (U : O) (g : D →ₗ[O] D)
    (N : Submodule O D) {d : ℕ} (b : Fin d → D) : Prop where
  hp : p.Prime
  inj : Function.Injective (algebraMap O LL)
  v_p : v ((p : ℕ) : LL) = 1
  v_int : ∀ y : O, 0 ≤ v (algebraMap O LL y)
  v_O : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x
  precomp_injective : ∀ x : D, P • x = 0 → x = 0
  P_N : ∀ x ∈ N, P • x ∈ N
  b_N : ∀ m, b m ∈ N
  dec : ∀ x ∈ N, ∃ y : Fin d → O, ∃ x' ∈ N, x = h3β b y + P • x'
  uniq : ∀ y : Fin d → O, (∃ x' ∈ N, h3β b y = P • x') → y = 0
  gr : ∀ (r : ℕ), ∀ x ∈ N, ∃ x' ∈ N,
    g (P ^ r • x) - P ^ r • x = (U ^ r - 1) • (P ^ r • x) + P ^ (r + 1) • x'
  val : ∀ r : ℕ, 1 ≤ r →
    v (algebraMap O LL (U ^ r - 1)) = ((1 + padicValNat p r : ℕ) : WithTop ℚ)
def h3P (LL : Type) [Field LL] [Algebra O LL] (p : ℕ) (P : A) (g : D →ₗ[O] D) (N : Submodule O D) {d : ℕ}
    (b : Fin d → D) (z : D) (c : ℕ → Fin d → LL) (R : ℕ) : Prop :=
  ∀ (k : ℕ) (y : ℕ → Fin d → O),
    (∀ r < R, ∀ m, algebraMap O LL (y r m) = ((p : ℕ) : LL) ^ k * c r m) →
    ∃ x, x ∈ N ∧ g (∑ r ∈ range R, P ^ r • h3β b (y r)) - (∑ r ∈ range R, P ^ r • h3β b (y r)) -
      ((p : ℕ) : O) ^ k • z = P ^ R • x
variable {v : AddValuation LL (WithTop ℚ)} {p : ℕ} {P : A} {U : O} {g : D →ₗ[O] D}
  {N : Submodule O D} {d : ℕ} {b : Fin d → D}
namespace GammaEquationHypotheses
variable (H : GammaEquationHypotheses v p P U g N b)
include H
end GammaEquationHypotheses
end Abs
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section PartH3
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def NΔi (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) : Submodule O (W.DD T) :=
  W.NΔ T ⊓ (W.Nl T i).restrictScalars O
end PartH3
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section Frame
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def frameI {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ)) (d : ℕ) :
    Subring (Matrix (Fin d) (Fin d) LL) where
  carrier := {M | ∀ i j, 0 ≤ v (M i j)}
  mul_mem' := by
    intro a b ha hb i j
    rw [Matrix.mul_apply]
    refine v.map_le_sum fun k _ => ?_
    rw [v.map_mul]
    exact add_nonneg (ha i k) (hb k j)
  one_mem' := by
    intro i j
    show 0 ≤ v ((1 : Matrix (Fin d) (Fin d) LL) i j)
    rw [Matrix.one_apply]
    split_ifs
    · rw [v.map_one]
    · rw [v.map_zero]
      exact le_top
  add_mem' := by
    intro a b ha hb i j
    exact v.map_le_add (ha i j) (hb i j)
  zero_mem' := by
    intro i j
    simp [v.map_zero]
  neg_mem' := by
    intro a ha i j
    rw [Matrix.neg_apply, v.map_neg]
    exact ha i j
end Frame
section FrameG
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end FrameG
section FrameP
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end FrameP
section FrameC
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end FrameC
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section FrameS
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def frameε (O : Type) [CommRing O] (n : ℕ) (i : ZMod n) : LetA O n →+* O :=
  (PowerSeries.constantCoeff (R := O)).comp (Pi.evalRingHom (fun _ : ZMod n => PowerSeries O) i)
end FrameS
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section FrameA
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def coreHex (W : LocWach PD LL O v n) : Prop :=
  CaseA W → ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (i : ZMod n) (d : ℕ) (b : Fin d → W.DD T),
    IsFrameΔ W T i b → ∀ z : W.DD T, (∃ z', InNΔi W T i z' ∧ z = W.π₀ • z') → ∀ c₀ : Fin d → O,
      ∃ c : ℕ → Fin d → LL, IsSol W T i b z c ∧ c 0 = fun m => algebraMap O LL (c₀ m)
end FrameA
def GammaSubSolutionsExist (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    coreHex ((HW l).W K s LL h)
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section Local
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end Local
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LagLocal
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end LagLocal
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section DescGen
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] {O : Type} [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace G] [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    [Module O V'] [IsScalarTower O LL V'] {ρ' : Representation LL G V'}
    [TopologicalSpace V'] [ContinuousAdd V'] [ContinuousConstSMul LL V']
    {L : Lattice (O := O) ρ} {L' : Lattice (O := O) ρ'} (F : LatHom L L')
abbrev descCls (L' : Lattice (O := O) ρ') : ↥(latticeCocycles L') →ₗ[O] LatticeCohomology L' := Submodule.mkQ _
end DescGen
section DescCore
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp K₀ K K₀' K' : Type} [Field Qp] [Field K₀] [Field K] [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B] [Algebra K₀' BdR] [Algebra K' BdR]
    [IsScalarTower Qp K' BdR] [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end DescCore
section DescD
variable {l : ℕ} [Fact l.Prime]
end DescD
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section TruncPart
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def UniformizerRingClause (W : LocWach PD LL O v n) : Prop :=
  Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀ (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))
theorem tr_γA_mul (W : LocWach PD LL O v n) (g h : W.Gam) (a : LetA O n) :
    W.γA (g * h) a = W.γA g (W.γA h a) := by
  funext i
  simp [LocWach.γA, letγ, map_mul]
theorem tr_γA_mem (W : LocWach PD LL O v n) (g : W.Gam) {a : LetA O n} (ha : a ∈ W.AΔ) :
    W.γA g a ∈ W.AΔ := by
  intro δ hδ
  rw [← tr_γA_mul, mul_comm, tr_γA_mul, ha δ hδ]
theorem tr_φA_mem (W : LocWach PD LL O v n) {a : LetA O n} (ha : a ∈ W.AΔ) :
    W.φA a ∈ W.AΔ := by
  intro δ hδ
  rw [← W.φA_γA, ha δ hδ]
def trφ (W : LocWach PD LL O v n) : ↥W.AΔ →ₐ[O] ↥W.AΔ :=
  (W.φA.comp W.AΔ.val).codRestrict W.AΔ fun a => tr_φA_mem W a.2
def trγ (W : LocWach PD LL O v n) : ↥W.AΔ →ₐ[O] ↥W.AΔ :=
  ((W.γA W.gam).comp W.AΔ.val).codRestrict W.AΔ fun a => tr_γA_mem W W.gam a.2
end TruncPart
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section GenZ
variable {l : ℕ} [Fact l.Prime]
def genRed (l : ℕ) [Fact l.Prime] : ℤ_[l]ˣ →* (ZMod l)ˣ :=
  Units.map (PadicInt.toZMod (p := l)).toMonoidHom
end GenZ
section GenW
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {H : LocHW l P}
def genPsi {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL) :
    (H.W K s LL h).Gam →* ℤ_[l]ˣ :=
  MonoidHom.mk' (fun g => Classical.choose (chi_zl h g)) (by
    intro a b
    apply Units.ext
    apply zl_inj_O LL
    have hab := Classical.choose_spec (chi_zl h (a * b))
    have ha := Classical.choose_spec (chi_zl h a)
    have hb := Classical.choose_spec (chi_zl h b)
    rw [hab, Units.val_mul, RingHom.map_mul, ha, hb, MonoidHom.map_mul, Units.val_mul])
end GenW
section GenW2
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {H : LocHW l P}
end GenW2
section GenCrys
open TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
variable [TopologicalSpace G]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end GenCrys
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section LiftBRing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end LiftBRing
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.RepresentationBoundsCohomology.N2 (GBase GPair IsGen Letters lagrange_and_w_all descent_cost_all dual_w_by_letters dual_w_by_letters_extended cost cW)
section WMap
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
theorem wmap_γ₀X (W : LocWach PD LL O v n) (g : W.Gam) : ∃ t : PowerSeries O,
    W.γ₀ g PowerSeries.X = PowerSeries.X * (PowerSeries.C (W.χΓ g : O) + PowerSeries.X * t) := by
  obtain ⟨h0, h1⟩ := W.γ₀_X g
  obtain ⟨f₁, hf₁⟩ := PowerSeries.X_dvd_iff.mpr h0
  have h2 : PowerSeries.constantCoeff (f₁ - PowerSeries.C (W.χΓ g : O)) = 0 := by
    rw [hf₁, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul] at h1
    rw [map_sub, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h1,
      sub_self]
  obtain ⟨t, ht⟩ := PowerSeries.X_dvd_iff.mpr h2
  exact ⟨t, by rw [hf₁, ← ht]; ring⟩
theorem wmap_φpow_γA (W : LocWach PD LL O v n) (g : W.Gam) (k : ℕ) (a : LetA O n) :
    W.γA g ((W.φA ^ k) a) = (W.φA ^ k) (W.γA g a) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ, AlgHom.mul_apply, AlgHom.mul_apply, ih, W.φA_γA]
theorem wmap_γAX (W : LocWach PD LL O v n) (g : W.Gam) (k : ℕ) : ∃ t : LetA O n,
    W.γA g ((W.φA ^ k) letπ) =
      (W.φA ^ k) letπ * (algebraMap O (LetA O n) (W.χΓ g : O) + (W.φA ^ k) letπ * t) := by
  obtain ⟨t, ht⟩ := wmap_γ₀X W g
  have hπ : W.γA g letπ = letπ * (algebraMap O (LetA O n) (W.χΓ g : O) + letπ * fun _ => t) := by
    funext i
    simp only [LocWach.γA, letγ, letπ, AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply,
      Pi.mul_apply, Pi.add_apply, Pi.algebraMap_apply, ht]
    rfl
  refine ⟨(W.φA ^ k) fun _ => t, ?_⟩
  rw [wmap_φpow_γA, hπ, map_mul, map_add, map_mul, AlgHom.commutes]
theorem wmap_φE_pow (W : LocWach PD LL O v n) (k : ℕ) (a : LetA O n) :
    algebraMap (LetA O n) W.EE ((W.φA ^ k) a) = (W.φE ^ k) (algebraMap (LetA O n) W.EE a) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, AlgHom.mul_apply, pow_succ, AlgHom.mul_apply, ih, W.φE_ext]
    rfl
theorem wmap_unit (W : LocWach PD LL O v n) (k : ℕ) :
    IsUnit (algebraMap (LetA O n) W.EE ((W.φA ^ k) letπ)) := by
  rw [wmap_φE_pow]
  exact W.EE_π.map (W.φE ^ k)
theorem wmap_γA_letE (W : LocWach PD LL O v n) (g : W.Gam) (i : ZMod n) :
    W.γA g (letE i) = letE i := by
  funext j
  simp only [LocWach.γA, letγ, letE, AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]
theorem wmap_letE_idem (i : ZMod n) : (letE i : LetA O n) * letE i = letE i := by
  funext j
  by_cases h : j = i
  · subst h; simp [letE]
  · simp [letE, Pi.single_eq_of_ne h]
theorem wmap_γD_smul (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (g : W.Gam) (a : LetA O n)
    (x : W.DD T) : W.γD T g (a • x) = W.γA g a • W.γD T g x := by
  have := W.γD_smul T g (algebraMap (LetA O n) W.EE a) x
  rw [algebraMap_smul, W.γE_ext, algebraMap_smul] at this
  exact this
theorem wmap_φD_smul (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (a : LetA O n)
    (x : W.DD T) : W.φD T (a • x) = W.φA a • W.φD T x := by
  have := W.φD_smul T (algebraMap (LetA O n) W.EE a) x
  rw [algebraMap_smul, W.φE_ext, algebraMap_smul] at this
  exact this
theorem wmap_map_smul (W : LocWach PD LL O v n) {T T' : LocLat G Qp LL O} (F : LatHom T.L T'.L)
    (a : LetA O n) (x : W.DD T) : W.map F (a • x) = a • W.map F x := by
  rw [← algebraMap_smul W.EE a x, map_smul, algebraMap_smul]
theorem wmap_mem_Nl (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (x : W.DD T) :
    x ∈ W.Nl T i ↔ ∃ y ∈ W.N T, (letE i : LetA O n) • y = x := by
  unfold LocWach.Nl
  rw [Submodule.mem_map]
  rfl
theorem wmap_Nl_le (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) :
    W.Nl T i ≤ W.N T := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (wmap_mem_Nl W T i x).1 hx
  exact (W.N T).smul_mem _ hy
theorem wmap_Nl_fix (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (x : W.DD T)
    (hx : x ∈ W.Nl T i) : (letE i : LetA O n) • x = x := by
  obtain ⟨y, _, rfl⟩ := (wmap_mem_Nl W T i x).1 hx
  rw [smul_smul, wmap_letE_idem]
theorem wmap_mem_Nimg (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (i : ZMod n) (x : W.DD T₂) : x ∈ Nimg W F i ↔ ∃ y ∈ W.Nl T₁ i, W.map F y = x := by
  unfold Nimg
  rw [Submodule.mem_map]
  rfl
theorem wmap_Nimg_le (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (c₁ : IsCrys PD T₁.ρ) (c₂ : IsCrys PD T₂.ρ) (i : ZMod n) : Nimg W F i ≤ W.Nl T₂ i := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (wmap_mem_Nimg W F i x).1 hx
  obtain ⟨y', hy', rfl⟩ := (wmap_mem_Nl W T₁ i y).1 hy
  rw [wmap_map_smul]
  exact (wmap_mem_Nl W T₂ i _).2 ⟨_, W.map_N F c₁ c₂ _ hy', rfl⟩
theorem wmap_Nl_γ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (g : W.Gam) (X : LetA O n)
    (h : ∀ x ∈ W.N T, ∃ x' ∈ W.N T, W.γD T g x - x = X • x') (i : ZMod n) :
    ∀ x ∈ W.Nl T i, ∃ x' ∈ W.Nl T i, W.γD T g x - x = X • x' := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (wmap_mem_Nl W T i x).1 hx
  obtain ⟨y', hy', e⟩ := h y hy
  refine ⟨(letE i : LetA O n) • y', (wmap_mem_Nl W T i _).2 ⟨y', hy', rfl⟩, ?_⟩
  rw [wmap_γD_smul, wmap_γA_letE, ← smul_sub, e, smul_comm]
theorem wmap_Nimg_γ (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (g : W.Gam) (X : LetA O n) (i : ZMod n)
    (h : ∀ x ∈ W.Nl T₁ i, ∃ x' ∈ W.Nl T₁ i, W.γD T₁ g x - x = X • x') :
    ∀ x ∈ Nimg W F i, ∃ x' ∈ Nimg W F i, W.γD T₂ g x - x = X • x' := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (wmap_mem_Nimg W F i x).1 hx
  obtain ⟨y', hy', e⟩ := h y hy
  refine ⟨W.map F y', (wmap_mem_Nimg W F i _).2 ⟨y', hy', rfl⟩, ?_⟩
  rw [← W.map_γ, ← map_sub, e, wmap_map_smul]
variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
def DZ (_ℓ : ℕ) (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Type := W.DD T
instance DZ.acg (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : AddCommGroup (DZ ℓ W T) :=
  inferInstanceAs (AddCommGroup (W.DD T))
instance DZ.modA (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) :
    Module (LetA O n) (DZ ℓ W T) :=
  inferInstanceAs (Module (LetA O n) (W.DD T))
instance DZ.modZ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Module ℤ_[ℓ] (DZ ℓ W T) :=
  Module.compHom (W.DD T) (algebraMap ℤ_[ℓ] O)
theorem wmap_tow (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (z : ℤ_[ℓ]) (a : LetA O n)
    (x : W.DD T) : (z • a) • x = algebraMap ℤ_[ℓ] O z • (a • x) := by
  rw [← smul_assoc, algebraMap_smul]
instance DZ.tow (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) :
    IsScalarTower ℤ_[ℓ] (LetA O n) (DZ ℓ W T) :=
  ⟨fun z a x => wmap_tow W T z a x⟩
theorem wmap_X_inj (W : LocWach PD LL O v n) (k : ℕ) (T : LocLat G Qp LL O) (x : W.DD T)
    (hx : (W.φA ^ k) letπ • x = 0) : x = 0 := by
  rw [← algebraMap_smul W.EE] at hx
  exact (wmap_unit W k).smul_eq_zero.1 hx
def gBase (W : LocWach PD LL O v n) (g : W.Gam) (z : ℤ_[ℓ]ˣ)
    (hz : algebraMap ℤ_[ℓ] O (z : ℤ_[ℓ]) = (W.χΓ g : O)) (k : ℕ) : GBase ℓ (LetA O n) where
  γ := (W.γA g).restrictScalars ℤ_[ℓ]
  X := (W.φA ^ k) letπ
  u := z
  γX := by
    obtain ⟨t, ht⟩ := wmap_γAX W g k
    refine ⟨t, ?_⟩
    rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] O (LetA O n), hz]
    exact ht
def gPair (W : LocWach PD LL O v n) (g : W.Gam) (z : ℤ_[ℓ]ˣ)
    (hz : algebraMap ℤ_[ℓ] O (z : ℤ_[ℓ]) = (W.χΓ g : O)) (k : ℕ) (T : LocLat G Qp LL O)
    (N N' : Submodule (LetA O n) (W.DD T)) (le : N' ≤ N)
    (hN : ∀ x ∈ N, ∃ x' ∈ N, W.γD T g x - x = (W.φA ^ k) letπ • x')
    (hN' : ∀ x ∈ N', ∃ x' ∈ N', W.γD T g x - x = (W.φA ^ k) letπ • x') :
    GPair (gBase W g z hz k) (DZ ℓ W T) where
  N := N
  N' := N'
  le := le
  γ :=
    { toFun := W.γD T g
      map_add' := map_add _
      map_smul' := fun c x => (W.γD T g).map_smul (algebraMap ℤ_[ℓ] O c) x }
  γ_smul := fun a x => wmap_γD_smul W T g a x
  X_inj := fun x hx => wmap_X_inj W k T x hx
  γ_N := hN
  γ_N' := hN'
theorem wmap_P2π (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (g : W.Gam) :
    ∀ x ∈ W.N T, ∃ x' ∈ W.N T, W.γD T g x - x = (W.φA ^ 0) letπ • x' := by
  intro x hx
  obtain ⟨x', hx', e⟩ := W.N_π T g x hx
  exact ⟨x', hx', e⟩
def gPairL (W : LocWach PD LL O v n) (g : W.Gam) (z : ℤ_[ℓ]ˣ)
    (hz : algebraMap ℤ_[ℓ] O (z : ℤ_[ℓ]) = (W.χΓ g : O)) (k : ℕ) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (c₁ : IsCrys PD T₁.ρ) (c₂ : IsCrys PD T₂.ρ)
    (h₁ : ∀ x ∈ W.N T₁, ∃ x' ∈ W.N T₁, W.γD T₁ g x - x = (W.φA ^ k) letπ • x')
    (h₂ : ∀ x ∈ W.N T₂, ∃ x' ∈ W.N T₂, W.γD T₂ g x - x = (W.φA ^ k) letπ • x') (i : ZMod n) :
    GPair (gBase W g z hz k) (DZ ℓ W T₂) :=
  gPair W g z hz k T₂ (W.Nl T₂ i) (Nimg W F i) (wmap_Nimg_le W F c₁ c₂ i) (wmap_Nl_γ W T₂ g _ h₂ i)
    (wmap_Nimg_γ W F g _ i (wmap_Nl_γ W T₁ g _ h₁ i))
def gPairπ (W : LocWach PD LL O v n) (g : W.Gam) (z : ℤ_[ℓ]ˣ)
    (hz : algebraMap ℤ_[ℓ] O (z : ℤ_[ℓ]) = (W.χΓ g : O)) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (c₁ : IsCrys PD T₁.ρ) (c₂ : IsCrys PD T₂.ρ) (i : ZMod n) : GPair (gBase W g z hz 0) (DZ ℓ W T₂) :=
  gPairL W g z hz 0 F c₁ c₂ (wmap_P2π W T₁ g) (wmap_P2π W T₂ g) i
theorem wmap_q₀ (W : LocWach PD LL O v n) : ∃ w : PowerSeries O,
    W.q₀ = ((PD.p : ℕ) : PowerSeries O) * w + PowerSeries.X ^ (PD.p - 1) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq PD.hp (1 : PowerSeries O) PowerSeries.X
  refine ⟨r, ?_⟩
  have h : PowerSeries.X * W.q₀ =
      PowerSeries.X * (((PD.p : ℕ) : PowerSeries O) * r + PowerSeries.X ^ (PD.p - 1)) := by
    rw [W.q₀_def, hr, mul_add, ← pow_succ', Nat.sub_add_cancel PD.hp.one_le, one_pow]
    ring
  ext m
  have h' := congrArg (PowerSeries.coeff (m + 1)) h
  rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at h'
def PhiBasis (W : LocWach PD LL O v n) : Prop :=
  ∀ a : LetA O n, ∃ e : Fin PD.p → LetA O n, a = ∑ k : Fin PD.p, letπ ^ (k : ℕ) * W.φA (e k)
def PhiLinInj (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Prop :=
  ∀ (i : ZMod n) (x : Fin PD.p → W.DD T), (∀ k, x k ∈ W.Nl T (i - 1)) →
    ∑ k : Fin PD.p, (letπ : LetA O n) ^ (k : ℕ) • W.φD T (x k) = 0 → ∀ k, x k = 0
def JumpsQuot (W : LocWach PD LL O v n) : Prop :=
  ∀ (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (Mi hi : ZMod n → ℕ),
    Sur W F → JumpsLet W T₁ Mi hi → JumpsLet W T₂ Mi hi
section LettersA
variable [Fact PD.p.Prime] [Algebra ℤ_[PD.p] O]
def gLetters (W : LocWach PD LL O v n) (g : W.Gam) (z : ℤ_[PD.p]ˣ)
    (hz : algebraMap ℤ_[PD.p] O (z : ℤ_[PD.p]) = (W.χΓ g : O)) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (c₁ : IsCrys PD T₁.ρ) (c₂ : IsCrys PD T₂.ρ) : Letters (gBase W g z hz 0) n (DZ PD.p W T₂) where
  pair := gPairπ W g z hz F c₁ c₂
  φA := (W.φA : LetA O n →+* LetA O n)
  q := W.q
  w := fun _ => Classical.choose (wmap_q₀ W)
  φπ := W.φA_π
  hq := by
    funext i
    exact Classical.choose_spec (wmap_q₀ W)
  φ := fun _ => (W.φD T₂).toAddMonoidHom
  φ_smul := fun _ a x => wmap_φD_smul W T₂ a x
end LettersA
end WMap
def opnJumpsQuot (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    CaseA ((HW l).W K s LL h) → JumpsQuot ((HW l).W K s LL h)
def opnPhiBasis (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    CaseA ((HW l).W K s LL h) → PhiBasis ((HW l).W K s LL h)
def opnPhiLinInj (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    CaseA ((HW l).W K s LL h) → ∀ T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL),
      IsCrys ((D.loc l).PD K) T.ρ → PhiLinInj ((HW l).W K s LL h) T
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.RepresentationBoundsCohomology.N2 (GBase GPair lagrange_and_w_all)
section WK1
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
theorem gammaA_comm' (W : LocWach PD LL O v n) (g g' : W.Gam) (a : LetA O n) :
    W.γA g (W.γA g' a) = W.γA g' (W.γA g a) := by
  funext i
  have h1 : W.γ₀ g (W.γ₀ g' (a i)) = (W.γ₀ (g * g')) (a i) := by rw [map_mul]; rfl
  have h2 : W.γ₀ g' (W.γ₀ g (a i)) = (W.γ₀ (g' * g)) (a i) := by rw [map_mul]; rfl
  change W.γ₀ g (W.γ₀ g' (a i)) = W.γ₀ g' (W.γ₀ g (a i))
  rw [h1, h2, mul_comm]
theorem delta_mul_mem (W : LocWach PD LL O v n) {δ δ' : W.Gam} (h : δ ∈ W.DelF) (h' : δ' ∈ W.DelF) :
    δ * δ' ∈ W.DelF := by
  obtain ⟨k, hk, e⟩ := (W.DelF_def δ).1 h
  obtain ⟨k', hk', e'⟩ := (W.DelF_def δ').1 h'
  exact (W.DelF_def _).2 ⟨k * k', Nat.mul_pos hk hk', by
    rw [mul_pow, pow_mul, e, one_pow, mul_comm k k', pow_mul, e', one_pow, one_mul]⟩
theorem delta_inv_mem_alt (W : LocWach PD LL O v n) {δ : W.Gam} (h : δ ∈ W.DelF) : δ⁻¹ ∈ W.DelF := by
  obtain ⟨k, hk, e⟩ := (W.DelF_def δ).1 h
  exact (W.DelF_def _).2 ⟨k, hk, by rw [inv_pow, e, inv_one]⟩
theorem mem_delta_iff_mul_mem (W : LocWach PD LL O v n) {δ' : W.Gam} (h' : δ' ∈ W.DelF) (δ : W.Gam) :
    δ ∈ W.DelF ↔ δ' * δ ∈ W.DelF :=
  ⟨fun h => delta_mul_mem W h' h, fun h => by
    have := delta_mul_mem W (delta_inv_mem_alt W h') h
    rwa [inv_mul_cancel_left] at this⟩
def wk1Tr (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (x : W.DD T) : W.DD T :=
  ∑ δ ∈ W.DelF, W.γD T δ x
theorem trace_delta_invariant (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (x : W.DD T) :
    ∀ δ' ∈ W.DelF, W.γD T δ' (wk1Tr W T x) = wk1Tr W T x := by
  intro δ' h'
  unfold wk1Tr
  rw [map_sum]
  simp_rw [← W.γD_mul]
  exact Finset.sum_equiv (Equiv.mulLeft δ') (fun δ => mem_delta_iff_mul_mem W h' δ) (fun δ _ => rfl)
theorem trace_of_fixed (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (x : W.DD T)
    (h : ∀ δ ∈ W.DelF, W.γD T δ x = x) : wk1Tr W T x = (W.DelF.card : O) • x := by
  unfold wk1Tr
  rw [Finset.sum_congr rfl h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul O]
theorem trace_map_comm (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (x : W.DD T₁) : W.map F (wk1Tr W T₁ x) = wk1Tr W T₂ (W.map F x) := by
  unfold wk1Tr
  rw [map_sum]
  simp_rw [W.map_γ]
theorem gammaD_mem_letter (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (g : W.Gam) (i : ZMod n)
    (x : W.DD T) (hx : x ∈ W.Nl T i) : W.γD T g x ∈ W.Nl T i := by
  obtain ⟨y, hy, rfl⟩ := (wmap_mem_Nl W T i x).1 hx
  rw [wmap_γD_smul, wmap_γA_letE]
  exact (wmap_mem_Nl W T i _).2 ⟨_, W.N_Γ T g y hy, rfl⟩
theorem trace_mem_letter (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (x : W.DD T)
    (hx : x ∈ W.Nl T i) : wk1Tr W T x ∈ W.Nl T i :=
  Submodule.sum_mem _ fun δ _ => gammaD_mem_letter W T δ i x hx
theorem exists_invariant_preimage_trace (W : LocWach PD LL O v n) (c : O) (hc : c * (W.DelF.card : O) = 1)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (i : ZMod n) (x : W.DD T₂)
    (hx : x ∈ Nimg W F i) (hΔ : ∀ δ ∈ W.DelF, W.γD T₂ δ x = x) :
    ∃ y ∈ W.Nl T₁ i, (∀ δ ∈ W.DelF, W.γD T₁ δ y = y) ∧ W.map F y = x := by
  obtain ⟨y, hy, rfl⟩ := (wmap_mem_Nimg W F i x).1 hx
  refine ⟨c • wk1Tr W T₁ y, Submodule.smul_of_tower_mem _ c (trace_mem_letter W T₁ i y hy),
    fun δ hδ => by rw [map_smul, trace_delta_invariant W T₁ y δ hδ], ?_⟩
  rw [LinearMap.map_smul_of_tower, trace_map_comm, trace_of_fixed W T₂ _ hΔ, smul_smul, hc, one_smul]
theorem exists_invariant_gamma_sub (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (π' : LetA O n)
    (hm : ∀ x ∈ W.NΔ T, ∃ x' ∈ W.NΔ T, W.γ T x - x = π' • x') (i : ZMod n) (x : W.DD T)
    (hx : x ∈ W.Nl T i) (hΔ : ∀ δ ∈ W.DelF, W.γD T δ x = x) :
    ∃ x' ∈ W.Nl T i, (∀ δ ∈ W.DelF, W.γD T δ x' = x') ∧ W.γD T W.gam x - x = π' • x' := by
  obtain ⟨x₁, hx₁, e⟩ := hm x ⟨wmap_Nl_le W T i hx, hΔ⟩
  refine ⟨(letE i : LetA O n) • x₁, (wmap_mem_Nl W T i _).2 ⟨x₁, hx₁.1, rfl⟩,
    fun δ hδ => by rw [wmap_γD_smul, wmap_γA_letE, hx₁.2 δ hδ], ?_⟩
  have h1 : (letE i : LetA O n) • W.γ T x = W.γ T x :=
    wmap_Nl_fix W T i _ (gammaD_mem_letter W T W.gam i x hx)
  rw [smul_comm, ← e, smul_sub, h1, wmap_Nl_fix W T i x hx]
  rfl
def wk1Sub (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (S : Submodule (LetA O n) (W.DD T)) :
    Submodule ↥W.AΔ (W.DD T) where
  carrier := {x | x ∈ S ∧ ∀ δ ∈ W.DelF, W.γD T δ x = x}
  zero_mem' := ⟨S.zero_mem, fun δ _ => map_zero _⟩
  add_mem' := fun {a b} ha hb =>
    ⟨S.add_mem ha.1 hb.1, fun δ hδ => by rw [map_add, ha.2 δ hδ, hb.2 δ hδ]⟩
  smul_mem' := fun a x hx => ⟨S.smul_mem (a : LetA O n) hx.1, fun δ hδ => by
    change W.γD T δ ((a : LetA O n) • x) = (a : LetA O n) • x
    rw [wmap_γD_smul, a.2 δ hδ, hx.2 δ hδ]⟩
theorem unit_mul_pi_pow_smul_injective (W : LocWach PD LL O v n) (w : (LetA O n)ˣ) (k : ℕ) (T : LocLat G Qp LL O)
    (x : W.DD T) (h : ((w : LetA O n) * letπ ^ k) • x = 0) : x = 0 := by
  have h1 : (letπ : LetA O n) ^ k • x = 0 := by
    have := congrArg (fun y => ((w⁻¹ : (LetA O n)ˣ) : LetA O n) • y) h
    simpa [smul_smul, ← mul_assoc] using this
  rw [← algebraMap_smul W.EE, map_pow] at h1
  exact (W.EE_π.pow k).smul_eq_zero.1 h1
theorem gamma_sub_mem_trace_image (W : LocWach PD LL O v n) (π' : LetA O n) (c : O)
    (hc : c * (W.DelF.card : O) = 1) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (i : ZMod n)
    (hm₁ : ∀ x ∈ W.NΔ T₁, ∃ x' ∈ W.NΔ T₁, W.γ T₁ x - x = π' • x') :
    ∀ x ∈ wk1Sub W T₂ (Nimg W F i), ∃ x' ∈ wk1Sub W T₂ (Nimg W F i),
      W.γD T₂ W.gam x - x = π' • x' := by
  intro x hx
  obtain ⟨y, hy, hyΔ, rfl⟩ := exists_invariant_preimage_trace W c hc F i x hx.1 hx.2
  obtain ⟨y', h1, h2, h3⟩ := exists_invariant_gamma_sub W T₁ π' hm₁ i y hy hyΔ
  refine ⟨W.map F y', ⟨(wmap_mem_Nimg W F i _).2 ⟨y', h1, rfl⟩,
    fun δ hδ => by rw [← W.map_γ, h2 δ hδ]⟩, ?_⟩
  rw [← W.map_γ, ← map_sub, h3, wmap_map_smul]
theorem gamma_sub_mem_invariants_sub (W : LocWach PD LL O v n) (π' : LetA O n) (T : LocLat G Qp LL O) (i : ZMod n)
    (hm : ∀ x ∈ W.NΔ T, ∃ x' ∈ W.NΔ T, W.γ T x - x = π' • x') :
    ∀ x ∈ wk1Sub W T (W.Nl T i), ∃ x' ∈ wk1Sub W T (W.Nl T i),
      W.γD T W.gam x - x = π' • x' := by
  intro x hx
  obtain ⟨x', h1, h2, h3⟩ := exists_invariant_gamma_sub W T π' hm i x hx.1 hx.2
  exact ⟨x', ⟨h1, h2⟩, h3⟩
variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
def wk1γ (W : LocWach PD LL O v n) : ↥W.AΔ →ₐ[O] ↥W.AΔ :=
  ((W.γA W.gam).comp W.AΔ.val).codRestrict W.AΔ (fun a δ hδ => by
    change W.γA δ (W.γA W.gam (a : LetA O n)) = W.γA W.gam (a : LetA O n)
    rw [gammaA_comm', a.2 δ hδ])
instance DZ.towΔ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) :
    IsScalarTower ℤ_[ℓ] ↥W.AΔ (DZ ℓ W T) :=
  ⟨fun z a x => wmap_tow W T z (a : LetA O n) x⟩
def wk1Base (W : LocWach PD LL O v n) (π' t : LetA O n) (hπ : π' ∈ W.AΔ) (ht : t ∈ W.AΔ)
    (u : ℤ_[ℓ]ˣ)
    (h : W.γA W.gam π' =
      π' * (algebraMap O (LetA O n) (algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ])) + π' * t)) :
    GBase ℓ ↥W.AΔ where
  γ := (wk1γ W).restrictScalars ℤ_[ℓ]
  X := ⟨π', hπ⟩
  u := u
  γX := ⟨⟨t, ht⟩, Subtype.ext (by
    rw [← IsScalarTower.algebraMap_apply ℤ_[ℓ] O (LetA O n)] at h
    exact h)⟩
def wk1Pair (W : LocWach PD LL O v n) (π' t : LetA O n) (hπ : π' ∈ W.AΔ) (ht : t ∈ W.AΔ)
    (u : ℤ_[ℓ]ˣ)
    (h : W.γA W.gam π' =
      π' * (algebraMap O (LetA O n) (algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ])) + π' * t))
    (w : (LetA O n)ˣ) (k : ℕ) (hw : π' = (w : LetA O n) * letπ ^ k) (c : O)
    (hc : c * (W.DelF.card : O) = 1) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (c₁ : IsCrys PD T₁.ρ) (c₂ : IsCrys PD T₂.ρ) (i : ZMod n)
    (hm₁ : ∀ x ∈ W.NΔ T₁, ∃ x' ∈ W.NΔ T₁, W.γ T₁ x - x = π' • x')
    (hm₂ : ∀ x ∈ W.NΔ T₂, ∃ x' ∈ W.NΔ T₂, W.γ T₂ x - x = π' • x') :
    GPair (wk1Base W π' t hπ ht u h) (DZ ℓ W T₂) where
  N := wk1Sub W T₂ (W.Nl T₂ i)
  N' := wk1Sub W T₂ (Nimg W F i)
  le := fun x hx => ⟨wmap_Nimg_le W F c₁ c₂ i hx.1, hx.2⟩
  γ :=
    { toFun := W.γD T₂ W.gam
      map_add' := map_add _
      map_smul' := fun z x => (W.γD T₂ W.gam).map_smul (algebraMap ℤ_[ℓ] O z) x }
  γ_smul := fun a x => wmap_γD_smul W T₂ W.gam (a : LetA O n) x
  X_inj := fun x hx => unit_mul_pi_pow_smul_injective W w k T₂ x (by rw [← hw]; exact hx)
  γ_N := gamma_sub_mem_invariants_sub W π' T₂ i hm₂
  γ_N' := gamma_sub_mem_trace_image W π' c hc F i hm₁
end WK1
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section PhiB
variable {O : Type} [CommRing O]
def phibY (O : Type) [CommRing O] (p : ℕ) : Polynomial O := (Polynomial.X + 1) ^ p - 1
end PhiB
section PhiBW
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end PhiBW
section PhiBC
end PhiBC
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section PhiI1
variable {O : Type} [CommRing O]
end PhiI1
section PhiI2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end PhiI2
section PhiI3
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end PhiI3
end Formalism.MainNotions.LiftingTheory
namespace Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
end Formalism.MainNotions.LiftingTheory


