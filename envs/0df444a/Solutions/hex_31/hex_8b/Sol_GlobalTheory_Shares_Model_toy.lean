-- Prove2me | solution 1 for GlobalTheory.Shares.Model.toy
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:26:54.776357+00:00
-- url     : https://prove2.me/submissions/4165dc63-2c39-4b2c-8937-d1729ba5c555

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_95.hex_09.Thm_GlobalTheory_Shares_Model_anFacts_of_poly
import Theorems.hex_90.hex_bb.Thm_GlobalTheory_Shares_Model_exampleEvaluation_span_univ
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
section Examples₂
open MvPolynomial
variable {D : D7} (B₀ : WeightFamilies.Prov D)
variable {B₀} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X₀ : PJ D B₀ P j) (hj : InR D j)
variable {K : Type} [Field K] (σ : K →+* ℂ)
end Examples₂
end GlobalTheory.Shares.Model
end
end
section
noncomputable section
namespace GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
section Examples₂
open MvPolynomial
variable {D : D7} (B₀ : WeightFamilies.Prov D)
variable {B₀} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X₀ : PJ D B₀ P j) (hj : InR D j)
end Examples₂
end GlobalTheory.Shares.Model
end
end
section
noncomputable section
namespace GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
section Examples₂
open MvPolynomial
variable {D : D7} (B₀ : WeightFamilies.Prov D)
variable {B₀} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X₀ : PJ D B₀ P j) (hj : InR D j)
end Examples₂
end GlobalTheory.Shares.Model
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
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
open MvPolynomial
variable {D : D7} (B₀ : WeightFamilies.Prov D)
variable {B₀} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X₀ : PJ D B₀ P j) (hj : InR D j)
variable {K : Type} [Field K] (σ : K →+* ℂ)
theorem solution (σ : B₀.KO →+* ℂ) (T : ℕ) (hT : WeightFamilies.dimY D j ≤ T) :
    AnFacts (exampleEvaluation X₀ hj σ) (toyW hj) (fun p => if p.1 = p.2 then 1 else 0) (wscalar D j (2 * T) (even_two_mul T))
      (wscalar D j 0 Even.zero) T ⊤ (fun _ : Fin 1 => (Pi.single 0 1 : Fin (WeightFamilies.dimY D j + 1) → ℂ)) := by
  refine anFacts_of_poly (exampleEvaluation X₀ hj σ) (fn _) (exampleEvaluation_span_univ X₀ hj σ) _ _ (fun i => ?_) (fn_inj _) _
    (fun p => fn_apply p _) rfl _ _ rfl T hT rfl
  have h : ∀ k, (exampleEvaluation X₀ hj σ).ev ((toyX X₀ hj).inc _ (toyW hj k)) = fn _ (MvPolynomial.X k) := fun k =>
    (evalEmbedding_single σ _ _).trans (congrArg _ (map_X σ k))
  simp only [Rdg.s, h]
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg hb.symm]; exact zero_smul ℂ _) (by simp), if_pos rfl]
  exact one_smul ℂ _
