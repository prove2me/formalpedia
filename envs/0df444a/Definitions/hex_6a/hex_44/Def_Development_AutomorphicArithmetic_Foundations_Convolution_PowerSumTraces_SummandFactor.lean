-- Prove2me | Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:54:43.493663+00:00
-- url     : https://prove2.me/theorems/6a44b7c7-0a23-5822-986e-18919389aae6
-- title:
--   Summand Factor
-- statement:
--   Definitions and structural lemmas for Summand Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SummandFactor.lean

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_2d.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IwahoriDoubleCosets
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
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
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL
open scoped InnerProductSpace Classical
namespace UpperTheory.ConvolutionTheory.C
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev Gw (n : ℕ) (w : Pl K) : Type := GL (Fin n) (w.adicCompletion K)
def IsOloc (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K) [MeasurableSpace (Gw n w)] (m : Measure (Gw n w))
    (φ : Gw n w → ℂ) (T : LL μ →L[ℂ] LL μ) : Prop :=
  ∀ u v : LL μ, ⟪u, T v⟫_ℂ = ∫ g, φ g * ⟪u, rhoL μ w g v⟫_ℂ ∂m
def Occurs (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ)) (w : Pl K) (σ : SmIrr (Gw n w)) : Prop :=
  ∃ f : σ.V →ₗ[ℂ] LL μ, f ≠ 0 ∧ (∀ x, f x ∈ V) ∧ ∀ g x, f (σ.ρ g x) = rhoL μ w g (f x)
def CO {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) : Prop := IsCompact (U : Set G) ∧ IsOpen (U : Set G)
def Test {G : Type} [TopologicalSpace G] (φ : G → ℂ) : Prop := IsLocallyConstant φ ∧ HasCompactSupport φ
def OlocEx : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K)
    [MeasurableSpace (Gw n w)] [BorelSpace (Gw n w)] (m : Measure (Gw n w)) [m.IsHaarMeasure] (φ : Gw n w → ℂ), Test φ →
    ∃! T, IsOloc μ w m φ T
def HopOloc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K)
    [MeasurableSpace (Gw n w)] [BorelSpace (Gw n w)] (m : Measure (Gw n w)) [m.IsHaarMeasure] (J : Subgroup (Gw n w))
    (x : Gw n w), CO J → m J = 1 →
    IsOloc μ w m (Set.indicator {g | ∃ a ∈ J, ∃ b ∈ J, g = a * x * b} 1) (Hop μ w J x)
def OccursIff : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ))
    (hV : IsSummand μ V) (w : Pl K) (σ : SmIrr (Gw n w)),
    Occurs μ V w σ ↔ ∃ f : σ.V →ₗ[ℂ] V, f ≠ 0 ∧ ∀ g x, f (σ.ρ g x) = Dp.locOn hV w g (f x)
def SummandFactor : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (V Z : Submodule ℂ (LL μ))
    (r : ℕ) (w : Fin r → Pl K) [∀ i, MeasurableSpace (Gw n (w i))] [∀ i, BorelSpace (Gw n (w i))]
    (σ : ∀ i, SmIrr (Gw n (w i))), IsSummand μ V → Function.Injective w → (∀ i, Occurs μ V (w i) (σ i)) →
    Z ≤ V → Z ≠ ⊥ → IsClosed (Z : Set (LL μ)) → (∀ i g, ∀ v ∈ Z, rhoL μ (w i) g v ∈ Z) →
    (∀ U : ∀ i, Subgroup (Gw n (w i)), (∀ i, CO (U i)) → FiniteDimensional ℂ ↥(Z ⊓ ⨅ i, fixL μ (w i) (U i))) →
    ∃ N : ℕ, 0 < N ∧ ∀ (U : ∀ i, Subgroup (Gw n (w i))) (m : ∀ i, Measure (Gw n (w i))) (φ : ∀ i, Gw n (w i) → ℂ)
      (T : Fin r → LL μ →L[ℂ] LL μ) (s : Fin r → ℂ), (∀ i, CO (U i)) → (∀ i, (m i).IsHaarMeasure) → (∀ i, Test (φ i)) →
      (∀ i, ∀ u ∈ U i, ∀ g, φ i (u * g) = φ i g) → (∀ i, IsOloc μ (w i) (m i) (φ i) (T i)) →
      (∀ i, HasTrace (m i) (σ i).ρ (φ i) (s i)) →
      trOn (Z ⊓ ⨅ i, fixL μ (w i) (U i)) (List.ofFn T).prod = N * ∏ i, s i
def OccursBasics : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ))
    (w : Pl K) [MeasurableSpace (Gw n w)] [BorelSpace (Gw n w)] (m : Measure (Gw n w)) [m.IsHaarMeasure], IsSummand μ V →
    (∃ σ, Occurs μ V w σ) ∧ (∀ σ σ', Occurs μ V w σ → Occurs μ V w σ' → Nonempty (σ.ρ.Equiv σ'.ρ)) ∧
      ∀ σ, Occurs μ V w σ → ∀ φ, Test φ → ∃ s, HasTrace m σ.ρ φ s
def CharIndep : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (U : Subgroup G), CO U → ∀ (ι : Type) [Fintype ι] (σ : ι → SmIrr G) (c : ι → ℂ),
    (∀ i, FiniteDimensional ℂ (fixedVectors (σ i).ρ U)) →
    (∀ (φ : G → ℂ) (s : ι → ℂ), Test φ → (∀ u ∈ U, ∀ g, φ (u * g) = φ g ∧ φ (g * u) = φ g) →
      (∀ i, HasTrace m (σ i).ρ φ (s i)) → ∑ i, c i * s i = 0) →
    ∀ i₀, fixedVectors (σ i₀).ρ U ≠ ⊥ → ∑ᶠ i ∈ {i | Nonempty ((σ i).ρ.Equiv (σ i₀).ρ)}, c i = 0
def IwPow : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w : Pl K) [MeasurableSpace (Gw n w)] [BorelSpace (Gw n w)]
    (m : Measure (Gw n w)) [m.IsHaarMeasure], m (GLnLocal.iwahori (w.adicCompletion K) n) = 1 →
    ∀ (σ : SmIrr (Gw n w)) (ν : Fin n → ℤ), Antitone ν →
    FiniteDimensional ℂ (fixedVectors σ.ρ (GLnLocal.iwahori (w.adicCompletion K) n)) →
    ∃ Z : Multiset ℂ, 0 ∉ Z ∧ Z.card = Module.finrank ℂ (fixedVectors σ.ρ (GLnLocal.iwahori (w.adicCompletion K) n)) ∧
      ∀ j : ℕ, HasTrace m σ.ρ (Set.indicator {g | ∃ a ∈ GLnLocal.iwahori (w.adicCompletion K) n,
        ∃ b ∈ GLnLocal.iwahori (w.adicCompletion K) n, g = a * Cartan.diagPow (w.adicCompletion K) n (j • ν) * b} 1)
        (Z.map (· ^ j)).sum
def UiwPow : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K) (ν : Fin n → ℤ),
    Antitone ν → ∀ j : ℕ, (Uiw μ w ν ^ j) ∘L prj (fixL μ w (GLnLocal.iwahori (w.adicCompletion K) n)) = Uiw μ w (j • ν)
def PowIndep : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (Z : ι → Multiset ℂ), (∀ i, 0 ∉ Z i) →
    (∀ᶠ j : ℕ in atTop, ∑ i, c i * ((Z i).map (· ^ j)).sum = 0) →
    ∀ ζ : ℂ, ∑ i, c i * (Multiset.filter (· = ζ) (Z i)).card = 0
end UpperTheory.ConvolutionTheory.C


