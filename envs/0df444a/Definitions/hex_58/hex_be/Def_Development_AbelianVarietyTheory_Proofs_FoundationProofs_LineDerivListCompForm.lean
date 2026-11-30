-- Prove2me | Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:03:16.474326+00:00
-- url     : https://prove2.me/theorems/58be0827-c9b1-41d7-8a4b-31d2fac32e88
-- title:
--   Line Deriv List Comp Form
-- statement:
--   Definitions and structural lemmas for Line Deriv List Comp Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LineDerivListCompForm.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiable
import Theorems.hex_fd.hex_aa.Thm_GlobalTheory_taylorDir_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
namespace GlobalTheory.ProdThetaConj
section General
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
end General
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
def ConjPair (D : D7) {N N' : ℕ} (s : ℂ →+* ℂ) (F F' : VC D N N' → ℂ) : Prop :=
  Differentiable ℂ F ∧ Differentiable ℂ F' ∧
    MvPowerSeries.map s (taylorDir (coordV D) F) = taylorDir (coordV D) F'
variable {D : D7} {N N' : ℕ} {s : ℂ →+* ℂ}
theorem an0 {F : VC D N N' → ℂ} (h : Differentiable ℂ F) : AnalyticAt ℂ F 0 :=
  SCV.analyticOnNhd_of_differentiable h Set.univ 0 (Set.mem_univ _)
theorem ConjPair.prod {κ : Type*} [Fintype κ] {F F' : κ → VC D N N' → ℂ}
    (h : ∀ i, ConjPair D s (F i) (F' i)) :
    ConjPair D s (fun z => ∏ i, F i z) (fun z => ∏ i, F' i z) := by
  have hp : ∀ G : κ → VC D N N' → ℂ, (∀ i, Differentiable ℂ (G i)) →
      Differentiable ℂ fun z => ∏ i, G i z := fun G hG z =>
    (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => (hG i z).hasFDerivAt).differentiableAt
  refine ⟨hp _ fun i => (h i).1, hp _ fun i => (h i).2.1, ?_⟩
  rw [taylorDir_prod _ _ fun i _ => an0 (h i).1, taylorDir_prod _ _ fun i _ => an0 (h i).2.1, map_prod]
  exact Finset.prod_congr rfl fun i _ => (h i).2.2
end GlobalTheory.ProdThetaConj


