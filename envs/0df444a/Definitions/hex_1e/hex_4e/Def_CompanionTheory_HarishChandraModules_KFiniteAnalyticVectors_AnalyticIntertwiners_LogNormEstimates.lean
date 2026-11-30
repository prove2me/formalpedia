-- Prove2me | Definitions.hex_1e.hex_4e.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LogNormEstimates
-- name    : CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LogNormEstimates
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T16:20:11.045442+00:00
-- url     : https://prove2.me/theorems/1e4e82d9-c011-5e88-8932-641321bbaa75
-- title:
--   Log Norm Estimates
-- statement:
--   Definitions and structural lemmas for Log Norm Estimates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_4f.hex_fe.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Upqcpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH
section Adj
variable {p q : ℕ}
def sgD : Ix p q → ℂ := Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1)
end Adj
section Forms
variable {p q : ℕ} (M : GKMod p q) {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
def SkewD (ι : M.V →ₗ[ℂ] H₁) : Prop :=
  ∀ Y ∈ upq p q, ∀ v w, ⟪ι (M.act Y v), ι w⟫_ℂ = -⟪ι v, ι (M.act Y w)⟫_ℂ
variable {M}
end Forms
section Weights
variable {p q : ℕ} {M : GKMod p q}
def shD (μ : Ix p q → ℚ) (a b : Ix p q) : Ix p q → ℚ := μ + Pi.single a 1 - Pi.single b 1
end Weights
section Main
variable {p q : ℕ} {M : GKMod p q} {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
def cwD : Ix p q → ℚ := Sum.elim (fun i => -(i : ℚ)) (fun j => -(j : ℚ))
def ellD (μ : Ix p q → ℚ) : ℚ := ∑ a, cwD a * μ a
end Main
end CompanionTheory.D.gk.HC


