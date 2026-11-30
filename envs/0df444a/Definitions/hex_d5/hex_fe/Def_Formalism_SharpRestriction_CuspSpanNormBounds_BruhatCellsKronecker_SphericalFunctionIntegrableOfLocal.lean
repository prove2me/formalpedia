-- Prove2me | Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:38:28.884999+00:00
-- url     : https://prove2.me/theorems/d5fe6354-ca04-40f7-bce6-29815f746faf
-- title:
--   Spherical Function Integrable Of Local
-- statement:
--   Definitions and structural lemmas for Spherical Function Integrable Of Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
theorem one_mem_rational_points (I : AutInst) : (1 : I.GA) ∈ I.GFset := by
  refine ⟨1, one_mem _, fun v => ?_, ?_⟩
  · have hP : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)
    simp [uMat, Matrix.nonsing_inv_mul _ hP]
  · simp [AutInst.fmat]
structure CData : Type 1 where
  I : AutInst
  b : ℝ
  lam : InfinitePlace I.F → Fin I.n → ℝ
  g : ℕ
  g₀ : ℕ
  e : I.Gf → ℂ
  H : InfinitePlace I.F → Type
  [hN : ∀ v, NormedAddCommGroup (H v)]
  [hI : ∀ v, InnerProductSpace ℂ (H v)]
  [hC : ∀ v, CompleteSpace (H v)]
  σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)
  w : ∀ v, H v
  Hs : Type
  [sN : NormedAddCommGroup Hs]
  [sI : InnerProductSpace ℂ Hs]
  [sC : CompleteSpace Hs]
  σs : I.Ginf → (Hs →L[ℂ] Hs)
  tens : (∀ v, H v) → Hs
  μf : Measure I.Gf
  [sf : SigmaFinite μf]
  fund : Set I.GA
  R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund)
  Re : I.L2 μf fund →L[ℂ] I.L2 μf fund
  h : ℝ
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace CData
variable (X : CData)
abbrev L2 : Type := X.I.L2 X.μf X.fund
abbrev rg (T : X.L2 →L[ℂ] X.L2) : Submodule ℂ X.L2 := LinearMap.range (T : X.L2 →ₗ[ℂ] X.L2)
def φ : X.I.GA → ℂ := phe X.I (phOf X.I X.σ X.w) X.e
def μ : Measure X.I.GA := (X.I.muA X.μf).restrict X.fund
def Dc : ℝ := (X.I.Dcount X.σs X.μf X.fund X.R X.Re : ℝ)
def Ds : ℝ := X.I.Dstar (fdegAll X.I X.σ X.w) X.μf X.fund X.e
def one' : X.I.GFset := ⟨1, one_mem_rational_points X.I⟩
def kerD (x : X.I.GA) : ℂ := ∑' γ : X.I.GFset, X.φ (x⁻¹ * (γ : X.I.GA) * x)
open Classical in

def kerR (x : X.I.GA) : ℂ := ∑' γ : X.I.GFset, if γ = X.one' then 0 else X.φ (x⁻¹ * (γ : X.I.GA) * x)
def IsOp (T : X.L2 →L[ℂ] X.L2) : Prop := X.I.IsRConv X.μf X.fund X.R X.φ T
def HypB (n₀ : ℕ) (A : ℝ) : Prop :=
  HidaSetting X.I n₀ A X.b X.lam X.μf X.g X.g₀ X.e ∧
    CountData X.I X.lam X.σ X.w X.σs X.tens X.μf X.fund X.R X.e X.Re ∧
    ∀ v, Formalism.QuantumDeterminants.GapAtLeast (X.I.ε v) (X.lam v) X.h
def GapAboveThreeHalvesPower : Prop := ∀ v, 120 * (X.I.n : ℝ) * (q0At X.I v : ℝ) ^ ((3 : ℝ) / 2) ≤ X.h
def GapAboveSquareRootThreshold (C : ℝ) : Prop := ∀ v, C * (X.I.n : ℝ) ^ 2 * Real.sqrt (q0At X.I v : ℝ) ≤ X.h
def HypC (n₀ : ℕ) (A C cb : ℝ) : Prop :=
  X.HypB n₀ A ∧ C * (X.I.n : ℝ) ^ 19 * (X.I.f : ℝ) ^ 5 * Real.log (X.b * X.I.rd) ≤ X.h ∧
    Real.log (X.I.f : ℝ) ≤ Real.sqrt (X.I.n : ℝ) ∧
    Real.log (Real.log X.b) ≤ cb * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ)
def ConB (C : ℝ) : Prop :=
  ConclB X.I X.σ X.w X.σs X.μf X.fund X.R X.e X.Re X.GapAboveThreeHalvesPower (X.GapAboveThreeHalvesPower ∧ X.GapAboveSquareRootThreshold C)
def ConC (c : ℝ) : Prop :=
  |X.Dc - X.Ds| ≤ Real.exp (-c * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ)) * X.Ds
end CData
namespace CData
variable (X : CData)
def ProjStep : Prop := ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T
def CountedStep : Prop := ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T →
  ∃ κ : X.I.eHom X.σs X.μf X.fund X.R X.Re ≃ₗ[ℂ] X.rg T,
    ∀ Φ, ((κ Φ : X.rg T) : X.L2) = (Φ : X.Hs →L[ℂ] X.L2) (X.tens X.w)
def CuspStep : Prop := ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T →
  ∀ Fv ∈ X.rg T, X.I.IsCuspFn (X.I.muA X.μf) (X.I.ext Fv)
end CData
def StepsB (n₀ : ℕ) (A C : ℝ) : Prop :=
  ∀ X : CData, X.HypB n₀ A → X.GapAboveThreeHalvesPower → X.GapAboveSquareRootThreshold C → X.ProjStep ∧ X.CountedStep ∧ X.CuspStep
namespace CData
variable (X : CData)
def OpExists : Prop := ∃ T : X.L2 →L[ℂ] X.L2, X.IsOp T
def KernelDiag : Prop := ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T →
  ∀ (N : ℕ) (F : OrthonormalBasis (Fin N) ℂ (X.rg T)), ∀ᵐ x ∂X.μ,
    Summable (fun γ : X.I.GFset => X.φ (x⁻¹ * (γ : X.I.GA) * x)) ∧
      X.kerD x = ((∑ w, ‖(((F w : X.rg T) : X.L2) : X.I.GA → ℂ) x‖ ^ 2 : ℝ) : ℂ)
def FinVol : Prop := (X.I.muA X.μf) X.fund ≠ ⊤
def ProbMod (c₁ : ℝ) (Mod : Set X.I.GA) : Prop :=
  (1 - Real.exp (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ)))) * X.I.vol X.μf X.fund ≤ X.μ.real Mod
def ModerateSum (c₁ A₁ : ℝ) (Mod : Set X.I.GA) : Prop :=
  |∫ x in Mod, (X.kerR x).re ∂X.μ| ≤
    A₁ * Real.exp (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) * X.Ds
def DeepInt (A₁ : ℝ) (Mod : Set X.I.GA) : Prop :=
  |∫ x in Modᶜ, (X.kerD x).re ∂X.μ| ≤ A₁ * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) * X.Dc
def Regions (c₁ A₁ : ℝ) : Prop :=
  ∃ Mod : Set X.I.GA, MeasurableSet Mod ∧ X.ProbMod c₁ Mod ∧ X.ModerateSum c₁ A₁ Mod ∧ X.DeepInt A₁ Mod
end CData
def StepsC (n₀ : ℕ) (A C cb c₁ A₁ : ℝ) : Prop :=
  ∀ X : CData, X.HypC n₀ A C cb → X.OpExists ∧ X.KernelDiag ∧ X.FinVol ∧ X.Regions c₁ A₁
def ClosedThirdTermEstimates : Prop :=
  ∃ c₁ cb A₁ : ℝ, 0 < c₁ ∧ 0 < cb ∧ 0 ≤ A₁ ∧ ∀ Cres A Cb : ℝ, 1 ≤ A → ∃ (n₀ : ℕ) (C₀ : ℝ),
    ∀ n₀' ≥ n₀, ∀ C ≥ C₀, ∀ D : Formalism.BasicNotions.D7,
      (ArchimedeanSignatureMatching D ∧ adm5 D ∧ adm6 D ∧ adm7 D Cres ∧ adm8 D) → DiscreteSeriesDecayBound D → Conclusion2 D n₀' A Cb →
        StepsC n₀' A C cb c₁ A₁
def cartanDistance {n : ℕ} (ε : Fin n → Bool) (g : Formalism.REAL.UJ ε) : ℝ :=
  sInf {t | ∃ k X : Matrix (Fin n) (Fin n) ℂ, k ∈ Formalism.REAL.Kset ε ∧ Formalism.REAL.inP ε X ∧
    umat g = k * NormedSpace.exp X ∧ t = Real.sqrt (Formalism.REAL.hs X)}
namespace CData
variable (X : CData)
def dist (x : X.I.GA) (γ : X.I.GFset) (v : InfinitePlace X.I.F) : ℝ :=
  cartanDistance (X.I.ε v) ((x⁻¹ * (γ : X.I.GA) * x).1 v)
open Classical in

def nearS (εN : ℝ) (x : X.I.GA) : ℝ≥0∞ :=
  ∑' γ : X.I.GFset, if γ ≠ X.one' ∧ ∀ v, X.dist x γ v ≤ εN then ‖X.φ (x⁻¹ * (γ : X.I.GA) * x)‖ₑ else 0
open Classical in

def farS (εN : ℝ) (x : X.I.GA) : ℝ≥0∞ :=
  ∑' γ : X.I.GFset, if γ ≠ X.one' ∧ ¬ ∀ v, X.dist x γ v ≤ εN then ‖X.φ (x⁻¹ * (γ : X.I.GA) * x)‖ₑ else 0
def NearStep (εN c₁ A₂ : ℝ) (Mod : Set X.I.GA) : Prop :=
  ∫⁻ x in Mod, X.nearS εN x ∂X.μ ≤
    ENNReal.ofReal (A₂ * Real.exp (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) * X.Ds)
def FarPoint (εN δ : ℝ) (Mod : Set X.I.GA) : Prop :=
  ∀ x ∈ Mod, X.farS εN x ≤ ENNReal.ofReal (fdegAll X.I X.σ X.w * (X.e 1).re * δ)
end CData
namespace CData
variable (X : CData)
def LowProj : Prop :=
  ∀ v, ∃ E : X.H v →L[ℂ] X.H v, IsOrthProjOnto E (lowKSub (X.I.ε v) (X.lam v) (X.σ v))
end CData
namespace CData
variable (X : CData)
def FarCount (Ac B : ℝ) (Mod : Set X.I.GA) : Prop :=
  ∀ x ∈ Mod, ∀ r : InfinitePlace X.I.F → ℝ, (∀ v, 0 ≤ r v) → ∀ S : Finset X.I.GFset,
    (∀ γ ∈ S, X.φ (x⁻¹ * (γ : X.I.GA) * x) ≠ 0 ∧ ∀ v, X.dist x γ v ≤ r v) →
    (S.card : ℝ) ≤ Ac * Real.exp (B * ∑ v, r v)
end CData
section Numbers
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)
end Numbers
namespace CData
variable (X : CData)
def qq : ℕ := Finset.univ.sup fun v => q0At X.I v
def Acnt (C₁ : ℝ) : ℝ :=
  (3 * Real.sqrt (X.I.n : ℝ) /
    (Formalism.HermitianLatticeCounting.S7.Ydat X.I.n X.I.f X.I.rd (X.g : ℝ) X.b ^ (-(C₁ * (X.qq : ℝ)))) ^ 2) ^ (2 * X.I.n ^ 2 * X.I.f)
end CData
def StepsC' (n₀ : ℕ) (A C cb c₁ A₂ cε C₁ : ℝ) : Prop :=
  ∀ X : CData, X.HypC n₀ A C cb → X.OpExists ∧ X.KernelDiag ∧ X.FinVol ∧ X.LowProj ∧
    ∃ Mod : Set X.I.GA, MeasurableSet Mod ∧ X.ProbMod c₁ Mod ∧
      X.NearStep (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) c₁ A₂ Mod ∧
      X.FarCount (X.Acnt C₁) (2 * (X.I.n : ℝ) ^ 2) Mod ∧ X.DeepInt (A₂ + 1) Mod
def StepsU3' : Prop :=
  ∃ c₁ cb A₂ cε : ℝ, 0 < c₁ ∧ 0 < cb ∧ 0 ≤ A₂ ∧ 0 < cε ∧ cε ≤ 1 / 2 ∧ ∀ Cres A Cb : ℝ, 1 ≤ A →
    ∃ (C₁ : ℝ) (n₀ : ℕ) (C₀ : ℝ), 1 ≤ C₁ ∧ ∀ n₀' ≥ n₀, ∀ C ≥ C₀, ∀ D : Formalism.BasicNotions.D7,
      (ArchimedeanSignatureMatching D ∧ adm5 D ∧ adm6 D ∧ adm7 D Cres ∧ adm8 D) → DiscreteSeriesDecayBound D → Conclusion2 D n₀' A Cb →
        StepsC' n₀' A C cb c₁ A₂ cε C₁
namespace CData
variable (X : CData)
def RegRep : Prop :=
  (∀ g (F : X.L2), ‖X.R g F‖ = ‖F‖) ∧
    ∀ x y : X.L2, AEStronglyMeasurable (fun g => ⟪x, X.R g y⟫_ℂ) (X.I.muA X.μf)
end CData
def StepsC'' (n₀ : ℕ) (A C cb c₁ A₂ cε C₁ : ℝ) : Prop :=
  ∀ X : CData, X.HypC n₀ A C cb → X.RegRep ∧ X.KernelDiag ∧ X.FinVol ∧
    ∃ Mod : Set X.I.GA, MeasurableSet Mod ∧ X.ProbMod c₁ Mod ∧
      X.NearStep (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) c₁ A₂ Mod ∧
      X.FarCount (X.Acnt C₁) (2 * (X.I.n : ℝ) ^ 2) Mod ∧ X.DeepInt (A₂ + 1) Mod
end Formalism.MainNotions.BridgeLemma
end


