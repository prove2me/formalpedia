-- Prove2me | Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:48:21.945173+00:00
-- url     : https://prove2.me/theorems/e0c70650-93c2-54d7-96f1-0a87bf835791
-- title:
--   Cuspidal No Radical Fixed
-- statement:
--   Definitions and structural lemmas for Cuspidal No Radical Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CuspidalNoRadicalFixed.lean

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_02.hex_83.Thm_GlobalTheory_AutomorphicL2Unitary_hasSum_kernel
import Theorems.hex_c7.hex_f7.Thm_GlobalTheory_OpTrace_IsTraceClass_summable_norm
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.AutMult
open GlobalTheory.Orb (TypeDataG CcGA ResF)
open GlobalTheory.PRep (IsAdmissible fixed)
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev radicalTwo (k : Type) [CommRing k] {a b r : ℕ} (h : a + b = r) : Subgroup (GL (Fin r) k) :=
  GlobalTheory.SmGL.unipRad k (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum h))
def NoRadicalFixed {V : HSp D} (T : TypeDataG V) : Prop :=
  ∀ (a b : ℕ) (h : a + b = V.rank), 0 < a → 0 < b → ∃ v : T.S, fixed (T.τ v) (radicalTwo (ResF v.1) h) = ⊥
def RadicalIntegralsVanish (V : HSp D) (f : GA D V → ℂ) : Prop :=
  ∀ 𝔉 : IsoFlag V, 𝔉.Proper → ∀ ν : Measure (NA 𝔉), ν.IsHaarMeasure →
    ∀ x y : GA D V, ∫ n : NA 𝔉, f (x * (n : GA D V) * y) ∂ν = 0
variable (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
structure IsCuspidalOp (f : GA D V → ℂ) : Prop where

  map_mem : ∀ F : DividedPowerChartLift V μ, RopG V μ f F ∈ L2cusp V μ

  map_orthogonal : ∀ F ∈ (L2cusp V μ)ᗮ, RopG V μ f F = 0

  traceClass : IsTraceClass (RopG V μ f)

  integrable_kernel : ∀ (F : DividedPowerChartLift V μ) (p : Quot (GQ V)),
    Integrable (fun q => kernelQ (GQ V) f p q * F q) (autMeasure V μ)

  apply_eq_kernel : ∀ F : DividedPowerChartLift V μ,
    RopG V μ f F =ᵐ[autMeasure V μ] fun p => ∫ q, kernelQ (GQ V) f p q * F q ∂autMeasure V μ

  integrable_diag : Integrable (fun p => kernelQ (GQ V) f p p) (autMeasure V μ)

  trace_eq_integral : trace (RopG V μ f) = ∫ p, kernelQ (GQ V) f p p ∂autMeasure V μ

  mult_finite : ∀ c : UDual (GA D V), mCusp V μ c.rep.π < Cardinal.aleph0

  traceClass_rep : ∀ c : UDual (GA D V), mCusp V μ c.rep.π ≠ 0 → IsTraceClass (repOp c.rep.π μ f)

  summable_norm : Summable fun c : UDual (GA D V) => ‖((mCusp V μ c.rep.π).toNat : ℂ) * repTrace c.rep.π μ f‖

  hasSum_trace : HasSum (fun c : UDual (GA D V) => ((mCusp V μ c.rep.π).toNat : ℂ) * repTrace c.rep.π μ f)
    (trace (RopG V μ f))
def CuspidalOperators : Prop :=
  ∀ f ∈ CcGA V, RadicalIntegralsVanish V f → RadicalIntegralsVanish V (starFn f) → IsCuspidalOp V μ f
def CopiesCuspidal (T : TypeDataG V) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : GA D V →* (H →L[ℂ] H)),
    IsIrrUnitary π → ContainsTypes T (finRes π) →
      (∀ U ≤ L2discG V μ, IsCopy π (RG V μ) U → U ≤ L2cusp V μ) ∧ mDisc V μ π = mCusp V μ π
def TensorCopiesCuspidal (T : TypeDataG V) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GfC V) W),
    σ.IsIrreducible → IsAdmissible σ → ContainsTypes T σ →
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] (δ : GinfC V →* (X →L[ℂ] X)), IsIrrUnitary δ →
        (∀ U ≤ L2discG V μ, IsCopyFinInf V σ δ (RG V μ) U → U ≤ L2cusp V μ) ∧ mDiscT V μ σ δ = mCuspT V μ σ δ
def DiscreteSeriesCopiesCuspidal (T : TypeDataG V) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GfC V) W),
    σ.IsIrreducible → IsAdmissible σ → ContainsTypes T σ →
      ∀ (S : D.what₂.Tau → SPar) (M : DSModel V S),
        (∀ U ≤ L2discG V μ, IsCopyFinDS σ M (RG V μ) U → U ≤ L2cusp V μ) ∧ mDiscDS μ σ M = mCuspDS μ σ M
def TypesForceCuspidal : Prop :=
  ∀ T : TypeDataG V, T.S.Nonempty → NoRadicalFixed T →
    CopiesCuspidal V μ T ∧ TensorCopiesCuspidal V μ T ∧ DiscreteSeriesCopiesCuspidal V μ T
def Statement : Prop :=
  ∀ (D : D7) (V : HSp D), Odd V.rank → ∀ (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
    CuspidalOperators V μ ∧ TypesForceCuspidal V μ
example {f : GA D V → ℂ} (hf : f ∈ CcGA V) (x y : GA D V) : Summable fun γ : GQ V => f (x⁻¹ * γ * y) :=
  (hasSum_kernel (GlobalTheory.Orb.continuous_of_mem_ccAd hf).2 x y).summable
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in

example (h : V.rank = 1) (T : TypeDataG V) : NoRadicalFixed T := fun a b e ha hb => by omega
end GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
end


