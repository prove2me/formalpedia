-- Prove2me | Definitions.hex_30.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_PublishedAut
-- name    : Formalism_LocalToGlobal_IndefiniteReal_PublishedAut
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:25:49.798035+00:00
-- url     : https://prove2.me/theorems/30627afb-b381-5078-a625-d3603ab64c46
-- title:
--   Published Aut
-- statement:
--   Definitions and structural lemmas for Published Aut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PublishedAut.lean

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_c7.hex_8c.Def_Formalism_PeriodIntegrals_AdelFinVol
import Definitions.hex_0b.hex_61.Def_Formalism_PeriodIntegrals_AdelClassFin
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_e9.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicEvaluation
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory
open scoped TensorProduct
namespace Formalism.IndefR.PublishedAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def FinCovolGA (D : D7) : Prop :=
  ∀ V : HSp D, V.SigOK → ∀ (μ : Measure (GA D V)), μ.IsHaarMeasure → ∀ 𝓕 : Set (GA D V),
    IsFundamentalDomain (GQ V) 𝓕 μ → μ 𝓕 ≠ ⊤
def ClassFinGA (D : D7) : Prop :=
  ∀ V : HSp D, V.SigOK → ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) →
    ∃ S : Finset (GA D V), ∀ x : GA D V, ∃ γ ∈ GQ V, ∃ s ∈ S, ∃ r ∈ GinfC V, ∃ u ∈ U, x = γ * s * r * u
def StepFinCovolGA (D : D7) : Prop := PI.AdelFinVol.AdelFinVol → FinCovolGA D
def StepClassFinGA (D : D7) : Prop := PI.AdelClassFin.AdelClassFin → ClassFinGA D
def StepDSExists (D : D7) : Prop :=
  Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExists → ∀ (V : HSp D) (S : D.what₂.Tau → SPar),
    Formalism.IndefR.Mult.DSExists V S
def StrongApproxSU (D : D7) : Prop :=
  ∀ V : HSp D, 2 ≤ V.rank → ∀ e : AE D, IsSplitIdem D e → ∀ g : GA D V, (mt V g).det = 1 →
    g ∈ closure {x : GA D V | ∃ γ ∈ GQ V, (mt V γ).det = 1 ∧
      ∃ h : GA D V, (mt V h).det = 1 ∧ SuppAt e V h ∧ x = γ * h}
variable {D : D7}
def opPoly {X : Type} (A : (X → ℂ) → (X → ℂ)) (P : Polynomial ℂ) (φ : X → ℂ) : X → ℂ :=
  ∑ j ∈ P.support, P.coeff j • (A^[j] φ)
def AtTauExists (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) : Prop :=
  ∀ τ (g : Matrix (Fin V.rank) (Fin V.rank) ℂ), g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) → ∃ x, IsAtTau θ V τ g x
def KtauS (V : HSp D) (s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (τ : D.what₂.Tau) :
    Set (Matrix (Fin V.rank) (Fin V.rank) ℂ) :=
  {k | k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) ∧ k * s τ = s τ * k}
def HCFiniteness (D : D7) : Prop :=
  ∀ (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ →
  ∀ (V : HSp D), AtTauExists θ V → ∀ (s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ),
    (∀ τ, Formalism.IndefR.Datum.IsCartanInv (gramAt D V τ) (s τ)) →
  ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) →
  ∀ (p : D.what₂.Tau → ℕ → Polynomial ℂ), (∀ τ j, p τ j ≠ 0) →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ → Matrix ι ι ℂ),
    FiniteDimensional ℂ (Submodule.span ℂ {Φ : GA D V → (ι → ℂ) |
      (∀ i, IsAutFunSm θ V fun g => Φ g i) ∧
      (∀ τ, ∀ k ∈ KtauS V s τ, ∀ g, Φ (g * atTau θ V τ k) = (ρ τ k).mulVec (Φ g)) ∧
      (∀ u ∈ U, u ∈ GfC V → ∀ g, Φ (g * u) = Φ g) ∧
      ∀ τ, ∀ j < V.rank, ∀ i, opPoly (gelf θ V τ j) (p τ j) (fun g => Φ g i) = 0})
def KTypeSm {V : HSp D} {S : D.what₂.Tau → SPar} (M : Formalism.IndefR.Mult.DSModel V S) : Prop :=
  ∀ τ, ∃ W : Submodule ℂ (M.H τ), FiniteDimensional ℂ W ∧ W ≠ ⊥ ∧ Formalism.MainNotions.S.IsKStableOn (M.ε τ) (M.σ τ) W ∧
    ∀ w ∈ W, w ∈ M.sm τ
def GelfScalar (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) {V : HSp D} {S : D.what₂.Tau → SPar}
    (M : Formalism.IndefR.Mult.DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ) : Prop :=
  ∀ τ (j : ℕ), ∃ c : ℂ, ∀ T ∈ Formalism.IndefR.Mult.Mult θ M J χ, ∀ v : M.Vec, gelf θ V τ j (T v) = c • T v
def StepHCFinite (D : D7) : Prop :=
  HCFiniteness D → ∀ (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
    (S : D.what₂.Tau → SPar) (M : Formalism.IndefR.Mult.DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ),
    KTypeSm M → GelfScalar θ M J χ →
    Formalism.IndefR.AutomorphicEvaluation.ResInjVec M (Formalism.IndefR.Mult.Mult θ M J χ) → Formalism.IndefR.Mult.HCFinite θ M J χ
end Formalism.IndefR.PublishedAut
end


