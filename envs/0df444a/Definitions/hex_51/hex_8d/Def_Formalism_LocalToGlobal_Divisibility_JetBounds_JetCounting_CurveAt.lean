-- Prove2me | Definitions.hex_51.hex_8d.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_CurveAt
-- name    : Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_CurveAt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:50:57.910662+00:00
-- url     : https://prove2.me/theorems/518d3c5b-66b7-5552-ad28-2b3012237c5a
-- title:
--   Curve At
-- statement:
--   Definitions and structural lemmas for Curve At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetCounting/CurveAt.lean

import Definitions.hex_b3.hex_2f.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_PlaceInputAllEntries
import Definitions.hex_d3.hex_92.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_RelShape
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
import Definitions.hex_68.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_AgreeOnAdjoin
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Definitions.hex_16.hex_12.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFrameEOf
import Definitions.hex_01.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Tensor
import Definitions.hex_36.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFinal
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_33.hex_62.Thm_Formalism_L2_Th1_E_TransW_Sim_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace Formalism.L2.DIV.C
open Formalism.L2.DIV Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (OwOK TrDual beMean xOfZ sumE phFF thetaS NormRel expF PV)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob at1)
def CurveAt (l : ℕ) [Fact l.Prime] (g2 g3 s2 ε : MaximalUnramifiedExtension l) (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)) : Prop :=
  5 ≤ l ∧ ‖g2‖ ≤ 1 ∧ ‖g3‖ ≤ 1 ∧ ‖ε‖ = 1 ∧ (∀ n, ‖PowerSeries.coeff n (thetaS l g2 g3 ε)‖ ≤ 1) ∧
    UnrOK (MaximalUnramifiedExtension l) l σ ∧ IsLawOfLog l F ∧
    (∀ α : MaximalUnramifiedExtension l, ‖α‖ = 1 → σ (σ α) = α → NormRel l σ (phFF l g2 g3 s2 ε) α) ∧
    ‖(g2 : ℂ_[l]) ^ 3 - 27 * (g3 : ℂ_[l]) ^ 2‖ = 1
def HostInt (l : ℕ) [Fact l.Prime] (g2 g3 s2 ε : MaximalUnramifiedExtension l) {n : Type} [Fintype n] (Θ : MvPowerSeries n ℂ_[l]) : Prop :=
  Integral (Formalism.DworkPowerSeriesWeights.mvExp (Formalism.L2.Th1.E.phSum (Formalism.L2.Th1.Top.phL l g2 g3 s2 ε) : MvPowerSeries n ℂ_[l]) * Θ)
inductive IsHostA (l : ℕ) [Fact l.Prime] (Q : OrbSys ℂ_[l] → ℝ → Prop) (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (be0 : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)) (N0 N1 : ℕ) :
    (ιr P : Type) → (PV ιr N0 N1 → P) → (S : OrbSys ℂ_[l]) → (P → MvPowerSeries S.ι ℂ_[l]) → MvPowerSeries P ℂ_[l] → ℝ → Prop
  | orbit (d : ℕ) [NeZero d] (h2 : 2 ≤ d) (he : Even d) (hN0 : 0 < N0)
      (ιr : Type) [Fintype ιr] [DecidableEq ιr] (om oms : ιr → MaximalUnramifiedExtension l) (hO : OwOK d σ om oms) (hT : TrDual d σ om oms)
      (ζ : MaximalUnramifiedExtension l) (hζ : IsPrimitiveRoot ζ (l ^ d - 1))
      (g : ZV d N0 N1 → MvPowerSeries (ZV d N0 N1) ℂ_[l])
      (hg0 : ∀ y, MvPowerSeries.constantCoeff (g y) = 0)
      (hg : ∀ y, MvPowerSeries.subst g (entLog (K := ℂ_[l]) l y) = MvPowerSeries.X y)
      (TT : Finset (ZMod d)) (colN : ZMod d → ℕ) (p : ∀ s, Fin (colN s) → ℕ)
      (hp : ∀ s c, p s c ≤ N0) (hp1 : ∀ s c, 1 ≤ p s c) (I : ∀ s c, Fin (p s c) → Fin N1)
      (nu1 nu2 size : ZMod d → ℕ) (h1 : ∀ s, nu1 s = colN s)
      (h22 : ∀ s, nu2 s = (Finset.univ.filter (fun c => 2 ≤ p s c)).card)
      (hs : ∀ s, size s = ∑ c, p s c)
      (hJ : ∀ s, JnumOneLetter l d TT nu1 size s + (if s ∈ TT then 1 else 0) ≤ N0)
      (δ : MvPolynomial (ZMod d × Fin N0 × Fin N0) ℂ_[l] →ₗ[ℂ_[l]] ℂ_[l])
      (hδ : ∀ R ∈ nablaO (K := ℂ_[l]) colN p hp, ‖δ R‖ ≤ 1) :
      IsHostA l Q σ be0 N0 N1 ιr (PV ιr N0 N1) (fun y => y)
        ((sysA l d N0 N1 (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype (beMean l σ be0 om oms ζ)) g (-1) colN p hp I).ap δ)
        (xOfZ (d := d) l (MaximalUnramifiedExtension l).subtype σ om oms) (sumE (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0))
        (expA l d N0 N1 TT nu1 nu2 size)
  | quoted (d : ℕ) [NeZero d] (h2 : 2 ≤ d) (he : Even d)
      (ιr : Type) [Fintype ιr] [DecidableEq ιr] (om oms : ιr → MaximalUnramifiedExtension l) (hO : OwOK d σ om oms) (hT : TrDual d σ om oms)
      (ζ : MaximalUnramifiedExtension l) (hζ : IsPrimitiveRoot ζ (l ^ d - 1))
      (g : ZV d N0 N1 → MvPowerSeries (ZV d N0 N1) ℂ_[l])
      (hg0 : ∀ y, MvPowerSeries.constantCoeff (g y) = 0)
      (hg : ∀ y, MvPowerSeries.subst g (entLog (K := ℂ_[l]) l y) = MvPowerSeries.X y)
      (colN : ZMod d → ℕ) (p : ∀ s, Fin (colN s) → ℕ) (hp : ∀ s c, p s c ≤ N0) (I : ∀ s c, Fin (p s c) → Fin N1) (β : ℝ)
      (hq : Q (sysF l d N0 N1 g (Formalism.DworkPowerSeriesWeights.mvExp ((-1 : ℂ_[l]) • bSum (idM : ZV d N0 N1 → ZV d N0 N1 → ℂ_[l])
        (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype (beMean l σ be0 om oms ζ)))) colN p hp I) β)
      (δ : MvPolynomial (ZMod d × Fin N0 × Fin N0) ℂ_[l] →ₗ[ℂ_[l]] ℂ_[l])
      (hδ : ∀ R ∈ nablaO (K := ℂ_[l]) colN p hp, ‖δ R‖ ≤ 1) :
      IsHostA l Q σ be0 N0 N1 ιr (PV ιr N0 N1) (fun y => y)
        ((sysF l d N0 N1 g (Formalism.DworkPowerSeriesWeights.mvExp ((-1 : ℂ_[l]) • bSum (idM : ZV d N0 N1 → ZV d N0 N1 → ℂ_[l])
          (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype (beMean l σ be0 om oms ζ)))) colN p hp I).ap δ)
        (xOfZ (d := d) l (MaximalUnramifiedExtension l).subtype σ om oms) (sumE (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype be0)) β
  | mul {ι₁ ι₂ P₁ P₂ : Type} {e₁ : PV ι₁ N0 N1 → P₁} {e₂ : PV ι₂ N0 N1 → P₂} {S₁ S₂ : OrbSys ℂ_[l]}
      {x₁ : P₁ → MvPowerSeries S₁.ι ℂ_[l]} {x₂ : P₂ → MvPowerSeries S₂.ι ℂ_[l]}
      {Ψ₁ : MvPowerSeries P₁ ℂ_[l]} {Ψ₂ : MvPowerSeries P₂ ℂ_[l]} {β₁ β₂ : ℝ}
      (h₁ : IsHostA l Q σ be0 N0 N1 ι₁ P₁ e₁ S₁ x₁ Ψ₁ β₁) (h₂ : IsHostA l Q σ be0 N0 N1 ι₂ P₂ e₂ S₂ x₂ Ψ₂ β₂) :
      IsHostA l Q σ be0 N0 N1 (ι₁ ⊕ ι₂) (P₁ ⊕ P₂)
        (fun y => Sum.elim (fun i => Sum.inl (e₁ (y.1, i, y.2.2))) (fun i => Sum.inr (e₂ (y.1, i, y.2.2))) y.2.1)
        (S₁.mul S₂)
        (Sum.elim (fun q => serAlong Sum.inl (x₁ q)) (fun q => serAlong Sum.inr (x₂ q)))
        (serAlong Sum.inl Ψ₁ + serAlong Sum.inr Ψ₂) (β₁ + β₂)
inductive IsHostB (l : ℕ) [Fact l.Prime] (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (be0 : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)) (ph : PowerSeries (MaximalUnramifiedExtension l))
    (N0 N1 : ℕ) :
    (P : Type) → (S : OrbSys ℂ_[l]) → (P → MvPowerSeries S.ι ℂ_[l]) → MvPowerSeries P ℂ_[l] → ℝ → Prop
  | orbit (Cn : ℕ) (ζ : MaximalUnramifiedExtension l) (hζ : IsPrimitiveRoot ζ (l ^ 2 - 1))
      (g : Fin N0 × Fin N1 → MvPowerSeries (Fin N0 × Fin N1) ℂ_[l])
      (hg0 : ∀ y, MvPowerSeries.constantCoeff (g y) = 0)
      (hg : ∀ y, MvPowerSeries.subst g (oneLog (K := ℂ_[l]) l y) = MvPowerSeries.X y)
      (p : Fin Cn → ℕ) (hp : ∀ c, p c ≤ N0) (I : ∀ c, Fin (p c) → Fin N1)
      (δ : MvPolynomial (Fin N0 × Fin N0) ℂ_[l] →ₗ[ℂ_[l]] ℂ_[l])
      (hδ : ∀ R ∈ minorProductsLattice (k := ℂ_[l]) p hp, ‖δ R‖ ≤ 1) :
      IsHostB l σ be0 ph N0 N1 (Fin N0 × Fin N1)
        ((sysB l N0 N1 Cn (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype
          (beMean (d := 2) l σ be0 (fun _ : Unit => (1 : MaximalUnramifiedExtension l)) (fun _ => 1) ζ)) 1 g (-1) p hp I).ap δ)
        (fun y => at1 y (expF ℂ_[l] l)) (∑ y, at1 y (PowerSeries.map (MaximalUnramifiedExtension l).subtype ph))
        (expB l N0 N1 Cn p)
  | mul {P₁ P₂ : Type} {S₁ S₂ : OrbSys ℂ_[l]}
      {x₁ : P₁ → MvPowerSeries S₁.ι ℂ_[l]} {x₂ : P₂ → MvPowerSeries S₂.ι ℂ_[l]}
      {Ψ₁ : MvPowerSeries P₁ ℂ_[l]} {Ψ₂ : MvPowerSeries P₂ ℂ_[l]} {β₁ β₂ : ℝ}
      (h₁ : IsHostB l σ be0 ph N0 N1 P₁ S₁ x₁ Ψ₁ β₁) (h₂ : IsHostB l σ be0 ph N0 N1 P₂ S₂ x₂ Ψ₂ β₂) :
      IsHostB l σ be0 ph N0 N1 (P₁ ⊕ P₂) (S₁.mul S₂)
        (Sum.elim (fun q => serAlong Sum.inl (x₁ q)) (fun q => serAlong Sum.inr (x₂ q)))
        (serAlong Sum.inl Ψ₁ + serAlong Sum.inr Ψ₂) (β₁ + β₂)
end Formalism.L2.DIV.C


