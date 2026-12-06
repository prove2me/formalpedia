-- Prove2me | solution 1 for GlobalTheory.T.exists_discreteSeriesModel_negSpace_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:11:34.111577+00:00
-- url     : https://prove2.me/submissions/2e063018-fc2a-43df-94e4-c23f42ad6491

import Mathlib
import Definitions.hex_3c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDiscreteSeriesModelNegSpaceTransfer
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_47.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDiscreteSeriesModelNegSpaceTransferStatement
import Theorems.hex_5a.hex_6f.Thm_GlobalTheory_NegModel_UH_sgn
import Theorems.hex_c7.hex_4f.Thm_GlobalTheory_NegModel_cart_negModel
import Theorems.hex_27.hex_a5.Thm_GlobalTheory_NegModel_exists_equiv_incl
import Theorems.hex_42.hex_2b.Thm_GlobalTheory_NegModel_isAtTau_sgn
import Theorems.hex_08.hex_25.Thm_GlobalTheory_NegModel_lieAt_sgn
import Theorems.hex_cc.hex_d1.Thm_GlobalTheory_NegModel_ofSgn_oneP
import Theorems.hex_40.hex_57.Thm_GlobalTheory_NegModel_onb_negModel
import Theorems.hex_b7.hex_be.Thm_GlobalTheory_NegModel_sm_negModel
import Theorems.hex_d1.hex_7f.Thm_GlobalTheory_NegModel_val_dite_congr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid
variable {D : D7}
section Sign
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Sign
end GlobalTheory.Grid
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid
variable {D : D7}
end GlobalTheory.Grid
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.NegModel
variable {D : D7}
theorem ofSgn_atTau (θ : InfFam D) (V : HSp D) (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    GlobalTheory.Grid.ofSgn true V (atTau θ (GlobalTheory.Grid.sgn true V) τ g) = atTau θ V τ g := by
  classical
  have h := val_dite_congr (G := GL (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E))
    (H := HR (AF D.host.F) D.sp.cm.sig (GlobalTheory.Grid.sgn true V).gram) (H' := HR (AF D.host.F) D.sp.cm.sig V.gram)
    (GlobalTheory.Grid.hr_sgn true V) (fun x => IsAtTau θ (GlobalTheory.Grid.sgn true V) τ g x) (fun x => IsAtTau θ V τ g x)
    (fun x => isAtTau_sgn θ V τ g x)
  exact Subtype.ext h
end GlobalTheory.NegModel
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.NegModel
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
theorem exists_negModel_transfer : ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S), ∃ M₁ : DSModel (GlobalTheory.Grid.sgn true V) (fun τ => (S τ).image fun x => (x.1, !x.2)), (∀ τ, cart M₁ τ = -cart M τ) ∧ (∀ τ, onb M₁ τ = onb M τ) ∧ ∀ {W : HSp D} {S' : D.what₂.Tau → SPar} (M' : DSModel W S') (θ : InfFam D), IsInfFam θ → ∀ (ω : GlobalTheory.Grid.WRep V W) (pt : PolF D W.rank V.rank → (WO V W → ℂ)) (It₁ : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M₁), IsItW θ M₁ M' (GlobalTheory.Grid.WRep.toSgn true ω) pt It₁ → ∃ It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M, IsItW θ M M' ω pt It := by
  intro D V S M
  refine ⟨negModel M, cart_negModel M, onb_negModel M, ?_⟩
  intro W S' M' θ _ ω pt It₁ h₁
  obtain ⟨e, he⟩ := exists_equiv_incl (H := M.H) (fun τ => (negModel M).sm τ) (fun τ => M.sm τ)
    (funext (sm_negModel M))
  have he' : ∀ x : SmT (negModel M), inclT M (e x) = inclT (negModel M) x := he
  refine ⟨It₁.compr₂ e.toLinearMap, ?_⟩
  have hIt : ∀ φ v, It₁.compr₂ e.toLinearMap φ v = e (It₁ φ v) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h₁.ne
    refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    have h2 : e (It₁ φ v) = 0 := by rw [← hIt, h0]; rfl
    simpa using h2
  · intro φ w
    obtain ⟨c, hc⟩ := h₁.bdd φ w
    refine ⟨c, fun v => ?_⟩
    rw [hIt, he']
    exact hc v
  · intro τ g hg φ φ' hpt v
    rw [hIt, hIt, he', he']
    refine h₁.eqK τ g (by rw [UH_sgn]; exact hg) φ φ' ?_ v
    rw [hpt]
    show ω (atTau θ V τ g, 1) (pt φ) = ω (GlobalTheory.Grid.ofSgn true V (atTau θ (GlobalTheory.Grid.sgn true V) τ g), 1) (pt φ)
    rw [ofSgn_atTau]
  · intro τ X hX φ φ' hd v w
    rw [hIt, hIt, he', he']
    refine h₁.eqg τ X (by rw [lieAt_sgn]; exact hX) φ φ' (fun z => ?_) v w
    have h3 : (fun t : ℝ => (GlobalTheory.Grid.WRep.toSgn true ω) (oneP θ (GlobalTheory.Grid.sgn true V) τ X t, 1) (pt φ) z) =
        fun t : ℝ => ω (oneP θ V τ X t, 1) (pt φ) z := by
      funext t
      show ω (GlobalTheory.Grid.ofSgn true V (oneP θ (GlobalTheory.Grid.sgn true V) τ X t), 1) (pt φ) z = _
      rw [ofSgn_oneP]
    rw [h3]
    exact hd z
  · intro τ h hh φ φ' v v' hpt hv
    rw [hIt, hIt, h₁.invK τ h hh φ φ' v v' ?_ hv]
    rw [hpt]
    show ω (1, atTau θ W τ h) (pt φ) = ω (GlobalTheory.Grid.ofSgn true V 1, atTau θ W τ h) (pt φ)
    rw [map_one]
  · intro τ X hX φ φ' v v' hd hv
    rw [hIt, hIt, ← map_add, h₁.invg τ X hX φ φ' v v' ?_ hv, map_zero]
    intro z
    have h3 : (fun t : ℝ => (GlobalTheory.Grid.WRep.toSgn true ω) (1, oneP θ W τ X t) (pt φ) z) =
        fun t : ℝ => ω (1, oneP θ W τ X t) (pt φ) z := by
      funext t
      show ω (GlobalTheory.Grid.ofSgn true V 1, oneP θ W τ X t) (pt φ) z = _
      rw [map_one]
    rw [h3]
    exact hd z
end GlobalTheory.NegModel
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S), ∃ M₁ : DSModel (GlobalTheory.Grid.sgn true V) (fun τ => (S τ).image fun x => (x.1, !x.2)), (∀ τ, cart M₁ τ = -cart M τ) ∧ (∀ τ, onb M₁ τ = onb M τ) ∧ ∀ {W : HSp D} {S' : D.what₂.Tau → SPar} (M' : DSModel W S') (θ : InfFam D), IsInfFam θ → ∀ (ω : GlobalTheory.Grid.WRep V W) (pt : PolF D W.rank V.rank → (WO V W → ℂ)) (It₁ : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M₁), IsItW θ M₁ M' (GlobalTheory.Grid.WRep.toSgn true ω) pt It₁ → ∃ It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M, IsItW θ M M' ω pt It := by
  first | exact @GlobalTheory.NegModel.exists_negModel_transfer | exact GlobalTheory.NegModel.exists_negModel_transfer | (intros; apply GlobalTheory.NegModel.exists_negModel_transfer <;> assumption)
