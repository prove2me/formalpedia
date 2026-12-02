-- Prove2me | Definitions.hex_4f.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
-- name    : Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T13:03:39.785153+00:00
-- url     : https://prove2.me/theorems/4f602083-6fdb-5e49-94d2-a16efa356ee8
-- title:
--   Analytic Conclusion Compatible Mean Square
-- statement:
--   Definitions and structural lemmas for Analytic Conclusion Compatible Mean Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/AnalyticConclusionCompatibleMeanSquare.lean

import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Definitions.hex_5b.hex_a8.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountAllStatement
import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareOfPrimeNumberTheorem
import Definitions.hex_88.hex_6c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareWeakOfPrimeNumberTheorem
import Theorems.hex_8a.hex_4b.Thm_Formalism_HermitianLattices_Ext_PrimitiveCharacterCasts_ZD_zero_density_box
import Theorems.hex_b0.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_analyticEndClosed
import Theorems.hex_b4.hex_84.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_analyticEndClosedTied
import Theorems.hex_7a.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_chain6AtClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2b
open Formalism.LFunctionChainParameters Formalism.HermitianLattices Formalism.L2.GlobalTheoryTheory.MergeGL2
def AnalyticEndFinal : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ ε A C₄ x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → 0 < C₄ →
    WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → FiltrationCocycleLiftCriterion.QDExists ε CVal0 x ∧
      ∃ (_ : Fact (q1At ε x).Prime) (_ : Fact (dAt ε x).Prime), EndFor c' ε A CVal0 x (q1At ε x) (dAt ε x)
def AnalyticConclusionCompatible : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∀ ε A C₄ x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → 0 < C₄ →
    WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ D : Formalism.BasicNotions.D7, FiltrationCocycleLiftCriterion.QDTied D x ε CVal0 →
      ∃ (_ : Fact D.host.q.Prime) (_ : Fact D.host.d.Prime), EndFor c' ε A CVal0 x D.host.q D.host.d
def Chain6AtFinal : Prop :=
  ∃ Cord : ℝ, 0 ≤ Cord ∧ ∀ eD eL A K cHH eK eW KW ε C₄ x₄ : ℝ, 0 < ε → ε < 1 / 4 → 0 < A → 0 < C₄ →
    WeakMeanSquareEstimates.MeanSquareHypW ε C₄ x₄ →
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∃ (_ : Fact (q1At ε x).Prime) (_ : Fact (dAt ε x).Prime),
      (CoreAt (q1At ε x) (dAt ε x) A Cord eD eL K cHH eK eW KW ε x →
        Formalism.Gz x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 6) * ε))
def AnalyticEndPNT : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ (PrimeNumberTheoremConsequences.PNTAPRelW → ∀ ε A : ℝ, 0 < ε → ε ≤ 1 → 0 < A →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → FiltrationCocycleLiftCriterion.QDExists ε CVal0 x ∧
      ∃ (_ : Fact (q1At ε x).Prime) (_ : Fact (dAt ε x).Prime), EndFor c' ε A CVal0 x (q1At ε x) (dAt ε x))
def AnalyticPrimeNumberTheoremCompatible : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ (PrimeNumberTheoremConsequences.PNTAPRelW → ∀ ε A : ℝ, 0 < ε → ε ≤ 1 → 0 < A →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ D : Formalism.BasicNotions.D7, FiltrationCocycleLiftCriterion.QDTied D x ε CVal0 →
      ∃ (_ : Fact D.host.q.Prime) (_ : Fact D.host.d.Prime), EndFor c' ε A CVal0 x D.host.q D.host.d)
def Chain6AtPNT : Prop :=
  ∃ Cord : ℝ, 0 ≤ Cord ∧ (PrimeNumberTheoremConsequences.PNTAPRelW → ∀ eD eL A K cHH eK eW KW ε : ℝ, 0 < ε → ε < 1 / 4 → 0 < A →
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∃ (_ : Fact (q1At ε x).Prime) (_ : Fact (dAt ε x).Prime),
      (CoreAt (q1At ε x) (dAt ε x) A Cord eD eL K cHH eK eW KW ε x →
        Formalism.Gz x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 6) * ε)))
theorem zeroDensityBox : ZeroDensityInBoxes.ZeroDensityBox := Ext.PrimitiveCharacterCasts.ZD.zero_density_box
theorem final_iff_closed : AnalyticEndFinal ↔ AnalyticEndClosed :=
  ⟨fun ⟨c', hc', h⟩ => ⟨c', hc', fun ε A C₄ x₄ hε hε1 hA hC₄ _ hM => h ε A C₄ x₄ hε hε1 hA hC₄ hM⟩,
   fun ⟨c', hc', h⟩ => ⟨c', hc', fun ε A C₄ x₄ hε hε1 hA hC₄ hM => h ε A C₄ x₄ hε hε1 hA hC₄ zeroDensityBox hM⟩⟩
theorem finalTied_iff_closedTied : AnalyticConclusionCompatible ↔ AnalyticEndClosedTied :=
  ⟨fun ⟨c', hc', h⟩ => ⟨c', hc', fun ε A C₄ x₄ hε hε1 hA hC₄ _ hM => h ε A C₄ x₄ hε hε1 hA hC₄ hM⟩,
   fun ⟨c', hc', h⟩ => ⟨c', hc', fun ε A C₄ x₄ hε hε1 hA hC₄ hM => h ε A C₄ x₄ hε hε1 hA hC₄ zeroDensityBox hM⟩⟩
theorem chain6AtFinal_iff_closed : Chain6AtFinal ↔ Chain6AtClosed :=
  ⟨fun ⟨Cord, hC, h⟩ => ⟨Cord, hC, fun eD eL A K cHH eK eW KW ε C₄ x₄ hε hε4 hA hC₄ _ hM =>
      h eD eL A K cHH eK eW KW ε C₄ x₄ hε hε4 hA hC₄ hM⟩,
   fun ⟨Cord, hC, h⟩ => ⟨Cord, hC, fun eD eL A K cHH eK eW KW ε C₄ x₄ hε hε4 hA hC₄ hM =>
      h eD eL A K cHH eK eW KW ε C₄ x₄ hε hε4 hA hC₄ zeroDensityBox hM⟩⟩
example : AnalyticEndFinal := final_iff_closed.2 analyticEndClosed
example : AnalyticConclusionCompatible := finalTied_iff_closedTied.2 analyticEndClosedTied
example : Chain6AtFinal := chain6AtFinal_iff_closed.2 chain6AtClosed
end Formalism.L2.GlobalTheoryTheory.MergeGL2b


