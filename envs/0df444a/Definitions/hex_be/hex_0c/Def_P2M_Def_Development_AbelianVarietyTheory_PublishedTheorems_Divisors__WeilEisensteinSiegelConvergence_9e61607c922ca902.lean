-- Prove2me | Definitions.hex_be.hex_0c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilEisensteinSiegelConvergence_9e61607c922ca902
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilEisensteinSiegelConvergence_9e61607c922ca902
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:24:27.405581+00:00
-- url     : https://prove2.me/theorems/be0c0bc6-ae5f-5615-90f0-301457977254
-- title:
--   Weil Eisenstein Siegel Convergence
-- statement:
--   Definitions and structural lemmas for Weil Eisenstein Siegel Convergence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/WeilEisensteinSiegelConvergence.lean

import Mathlib
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published
open GlobalTheory.StdUnn
def WeilEisensteinSiegelConvergence : Prop :=
  ∀ (D : D7) (n : ℕ) (V : HSp D), 1 ≤ n → 2 * n < V.rank →
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsCharAF D.host.F ψ →
  ∀ χ : (AE D)ˣ →* Circle, IsHeckeChar D χ → ResEta D χ V.rank →
  ∀ θ : InfFam D, IsInfFam θ →
  ∀ (μ : Measure (Mx D V.rank n)) (𝓕 : Set (Mx D V.rank n)), IsCovolOne (ratMx D V.rank n) μ 𝓕 →
  ∀ ω : G D n →* Module.End ℂ (schwartzA θ V.rank n), IsWeilSch ψ χ θ V μ ω →
  ∀ Φ : schwartzA θ V.rank n, Eis.CosetConv (P D n) (GF D n) (fun γ => (ω γ Φ).1 0) 1
end GlobalTheory.Published
end


