-- Prove2me | Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:25:52.540484+00:00
-- url     : https://prove2.me/theorems/0e1e6b77-e7ca-5744-9f5e-05e811337b09
-- title:
--   Unif Mod Growth Of Is Unif Moderate
-- statement:
--   Definitions and structural lemmas for Unif Mod Growth Of Is Unif Moderate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/UnifModGrowthOfIsUnifModerate.lean

import Mathlib
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ContDiff
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published
open GlobalTheory.Grow in

def CuspDecayBound : Prop :=
  ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ →
    ∀ (V : HSp D) (U : Subgroup (GA D V)), IsOpen (U : Set (GA D V)) → ∀ A N : ℕ,
      ∃ (L : Finset (List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ))) (C : ℝ),
        (∀ l ∈ L, ∀ p ∈ l, p.2 ∈ lieAt V p.1) ∧
        ∀ φ : GA D V → ℂ, IsAutFun V φ → (∀ k ∈ U, k ∈ GfC V → ∀ g, φ (g * k) = φ g) →
          (∀ (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ),
            (∀ i, Xs i ∈ lieAt V (τs i)) → ∀ g,
              ContDiff ℝ ∞ fun t : Fin k → ℝ => φ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)) →
          (∀ l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ), (∀ p ∈ l, p.2 ∈ lieAt V p.1) →
            ModGrowthExp V A (l.foldr (fun p f => Rder θ V p.1 p.2 f) φ)) →
          IsCuspFun V φ →
          ∀ c : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ) → ℝ,
            (∀ l ∈ L, ∀ g, ‖(l.foldr (fun p f => Rder θ V p.1 p.2 f) φ) g‖ ≤ c l * height V g ^ A) →
            ∀ g, ‖φ g‖ * quotHeight V g ^ N ≤ C * ∑ l ∈ L, c l
end GlobalTheory.Published
namespace GlobalTheory.Grow
open GlobalTheory.SmoothForms
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (IsUnifModerate IsSmoothInf)
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
end GlobalTheory.Grow
end


