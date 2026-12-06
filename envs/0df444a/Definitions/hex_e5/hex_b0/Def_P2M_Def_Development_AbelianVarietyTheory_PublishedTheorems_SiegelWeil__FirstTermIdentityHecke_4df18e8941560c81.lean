-- Prove2me | Definitions.hex_e5.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentityHecke_4df18e8941560c81
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentityHecke_4df18e8941560c81
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:03:00.795095+00:00
-- url     : https://prove2.me/theorems/e5b0f098-bdb1-5344-b7b8-7682e7731224
-- title:
--   First Term Identity Hecke
-- statement:
--   Definitions and structural lemmas for First Term Identity Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/FirstTermIdentityHecke.lean

import Mathlib
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFSingleOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RegSch
def RegBy {D : D7} {n : ℕ} {V V₀ : HSp D} {r : ℕ} {K : Subgroup (GA D V)} (ν : Measure K)
    {v : HeightOneSpectrum (𝓞 D.host.F)} {θ : InfFam D} (ω : StdUnn.G D n →* Module.End ℂ (schwartzA θ V.rank n))
    (d : HypDec V V₀ r) (m : Measure (GA D V)) (z : Loc V v →₀ ℂ) (P : ℂ → ℂ) (Φ Ψ : schwartzA θ V.rank n) : Prop :=
  Ψ.1 = heckeS ν z Φ.1 ∧ (∀ s, heckeF ν z (sphericalSectionIwasawa d K s) = P s • sphericalSectionIwasawa d K s) ∧
  (∀ g, Grow.RapidDec V (StdUnn.theta ω Ψ g)) ∧
  ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g,
    Integrable (descend (GQ V) fun h => StdUnn.theta ω Ψ g h * sphericalEisensteinSeriesOnGroup d K h s) (autMeasure V m)
end GlobalTheory.RegSch
namespace GlobalTheory.Published
open GlobalTheory.RegSch
def FirstTermIdentityHecke : Prop :=
  ∀ (D : D7) (n : ℕ) (T T' : HSp D) (t : ℕ) (d : HypDec T T' t),
    T.rank + T'.rank = 2 * n → T'.rank < T.rank → 0 < T'.rank →
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsCharAF D.host.F ψ → ∀ θ : InfFam D, IsInfFam θ →
  ∀ χ : (AE D)ˣ →* Circle, IsHeckeChar D χ → ResEta D χ T.rank →
  ∀ (μ : Measure (Mx D T.rank n)) (𝓕 : Set (Mx D T.rank n)), IsCovolOne (ratMx D T.rank n) μ 𝓕 →
  ∀ (μ' : Measure (Mx D T'.rank n)) (𝓕' : Set (Mx D T'.rank n)), IsCovolOne (ratMx D T'.rank n) μ' 𝓕' →
  ∀ (μ₁ : Measure (Mx D t n)) (𝓕₁ : Set (Mx D t n)), IsCovolOne (ratMx D t n) μ₁ 𝓕₁ →
  ∀ (ω : StdUnn.G D n →* Module.End ℂ (schwartzA θ T.rank n)) (ω' : StdUnn.G D n →* Module.End ℂ (schwartzA θ T'.rank n)),
    StdUnn.IsWeilSch ψ χ θ T μ ω → StdUnn.IsWeilSch ψ χ θ T' μ' ω' →
  ∀ H : StdUnn.G D n → ℝ≥0, StdUnn.IsHeight H →
  ∀ (l : Lvl T) (l' : Lvl T'), l.Good → l'.Good → Compat d l l' → HasIw d l.K →
  ∀ ν : Measure l.K, ν.IsHaarMeasure → IsProbabilityMeasure ν →
  ∀ m : Measure (GA D T'), m.IsHaarMeasure →
  ∀ lr : D.what₂.Tau → ℝ, StdUnn.HasRealPar ψ θ lr →
  ∀ s : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ, (∀ τ, IsCartanInv (gramAt D T τ) (s τ)) →
    (∀ k ∈ l.K, ∀ τ, compAt θ τ (Formalism.L2.Theta.mt T k) * s τ = s τ * compAt θ τ (Formalism.L2.Theta.mt T k)) →
    (IsAniso T' → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ Φ : schwartzA θ T.rank n, Φ.1 ∈ StdUnn.fockA θ T n lr s → KFin ω Φ →
      ∀ Φ' : schwartzA θ T'.rank n, Φ'.1 = ikS d μ₁ (projS ν Φ.1) → ∀ g,
        ResidueAt (eisS ω H Φ g) (StdUnn.s0 T n) (κ * StdUnn.thetaInt ω' m Φ' g)) ∧
    ∀ (T₀ : HSp D) (r' : ℕ) (d₀ : HypDec T' T₀ r'), IsAniso T₀ → 0 < r' →
    ∀ l₀ : Lvl T₀, l₀.Good → Compat d₀ l' l₀ → HasIw d₀ l'.K →
    ∀ ν' : Measure l'.K, ν'.IsHaarMeasure → IsProbabilityMeasure ν' →
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ Φ : schwartzA θ T.rank n, Φ.1 ∈ StdUnn.fockA θ T n lr s → KFin ω Φ →
        ∀ Φ' : schwartzA θ T'.rank n, Φ'.1 = ikS d μ₁ (projS ν Φ.1) →
          ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (z : Loc T' v →₀ ℂ) (P : ℂ → ℂ) (Ψ : schwartzA θ T'.rank n),
            RegBy ν' ω' d₀ m z P Φ' Ψ ∧ ∀ g, ∃ B : ℂ, ResidueAt (regIntH l'.K ω' d₀ m P Ψ g) (rhoH T' r') B ∧
              ResidueAt (eisS ω H Φ g) (StdUnn.s0 T n) (κ * B)
end GlobalTheory.Published
end


