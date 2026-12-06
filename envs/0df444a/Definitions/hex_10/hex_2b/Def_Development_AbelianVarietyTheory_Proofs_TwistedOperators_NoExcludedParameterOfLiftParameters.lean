-- Prove2me | Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoExcludedParameterOfLiftParameters
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoExcludedParameterOfLiftParameters
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:51:27.510915+00:00
-- url     : https://prove2.me/theorems/102b11ec-b78e-5756-a65b-35672faff65e
-- title:
--   No Excluded Parameter Of Lift Parameters
-- statement:
--   Definitions and structural lemmas for No Excluded Parameter Of Lift Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoExcludedParameterOfLiftParameters.lean

import Mathlib
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_8a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSphericalStatement
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_c7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterBound
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPrimeAvoiding
import Definitions.hex_9a.hex_2e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_CondSq
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimePlacesSplit
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_5b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterInfiniteOrderAtSplit
import Definitions.hex_cb.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharacterEquivalenceLocalData
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links
open GlobalTheory.IndefiniteRowSideFullHecke.IteratedLiftChains GlobalTheory.PRep GlobalTheory.LFun
open Formalism.UG (IsCommensurated Hecke)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
noncomputable section
namespace GlobalTheory.NoExcl
open Formalism.MainNotions.StandardLattice Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Lift GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Param
variable {V : HSp D} {ν : Measure (GA D V)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {W : Submodule ℂ (DividedPowerChartLift V ν)}
end Param
section Chars
open Formalism.L2.Host
variable {T : Type} {L : LevCh D T} {t₀ : T}
end Chars
def liftParam (μ : ℕ → (AE D)ˣ →* Circle) (η : (AE D)ˣ →* Circle) (k : ℕ) (w : HeightOneSpectrum (𝓞 D.host.E))
    (B : Multiset ℂˣ) : Multiset ℂˣ :=
  (B + ∑ i ∈ Finset.range k, seg w (val (μ (i + 1)) w) D.R.t).map (· * if Odd k then (val η w)⁻¹ else 1)
def LiftParameters (D : D7) : Prop :=
  (∃ N : ℕ, D.R.rankY D.R.m + 1 ≤ N ∧ D.NodeGap ((D.R.t : ℝ) + 2 * (N : ℝ) ^ 3 + 1)) →
  ∀ (T : Type) (L : LevCh D T) (t₀ : T), L.Is t₀ → ∀ (t : T) (θ : InfFam D), IsInfFam θ →
  ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
  ∀ (th : ∀ k, GA D (Yc D k) → GA D (Yc D (k + 1)) → (WO (Yc D k) (Yc D (k + 1)) → ℂ) → ℂ),
    IsChainKernel ψ (L.mu t) L.eta D.R.m (Yc D) th →
  ∀ (ν : ∀ k, Measure (GA D (Yc D k))) [∀ k, (ν k).IsHaarMeasure] [∀ k, (ν k).IsMulRightInvariant]
    (𝓕 : ∀ k, Set (GA D (Yc D k))), (∀ k, IsFundamentalDomain (GQ (Yc D k)) (𝓕 k) (ν k)) →
  ∀ (σ : Submodule ℂ (DividedPowerChartLift (Yc D 0) (ν 0))) (hσ : IsCuspIrr (Yc D 0) (ν 0) σ),
    HasRealType σ θ (parA (tparRec D) 0) → (∀ v ∉ typePlaces D, SphAt hσ v) →
  ∀ k, 1 ≤ k → k < D.R.m → ∀ (π : Submodule ℂ (DividedPowerChartLift (Yc D k) (ν k))) (hπ : IsCuspIrr (Yc D k) (ν k) π),
    MeetsLift θ ψ th ν 𝓕 σ k π →
  ∀ v ∉ badPlaces L t, IsSplit (E := D.host.E) v →
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (h : w.under (𝓞 D.host.F) = v) (B : Multiset ℂˣ),
    HasParam D.sp.cm.sig (Yc D 0).gram (frameLat (Yc D 0)) h (locRep hσ v) B →
    HasParam D.sp.cm.sig (Yc D k).gram (frameLat (Yc D k)) h (locRep hπ v) (liftParam (L.mu t) L.eta k w B)
section Zero
variable {V : HSp D} {ν : Measure (GA D V)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {σ π : Submodule ℂ (DividedPowerChartLift V ν)}
def funsOf (σ : Submodule ℂ (DividedPowerChartLift V ν)) : Submodule ℂ (GA D V → ℂ) where
  carrier := {F | ∃ h : MemL2Quotient (GQ V) ν F, h.toL2 ∈ σ}
  zero_mem' := ⟨⟨fun _ _ _ => rfl, MemLp.zero⟩, by
    convert σ.zero_mem using 1
    exact MemLp.toLp_zero _⟩
  add_mem' := fun ⟨h, e⟩ ⟨h', e'⟩ => ⟨⟨fun γ hγ g => congrArg₂ (· + ·) (h.1 γ hγ g) (h'.1 γ hγ g), h.2.add h'.2⟩,
    σ.add_mem e e'⟩
  smul_mem' := fun c _ ⟨h, e⟩ => ⟨⟨fun γ hγ g => congrArg (c • ·) (h.1 γ hγ g), h.2.const_smul c⟩, σ.smul_mem c e⟩
end Zero
end GlobalTheory.NoExcl
end


