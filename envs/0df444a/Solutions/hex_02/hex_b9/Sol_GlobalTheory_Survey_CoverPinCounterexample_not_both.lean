-- Prove2me | solution 1 for GlobalTheory.Survey.CoverPinCounterexample.not_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:09:58.242841+00:00
-- url     : https://prove2.me/submissions/075adf70-944f-41c2-9e34-c6ae2f9091ca

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CoverPinCounterexample
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {n : ℕ}
variable {Xo c}
omit [IsCMField E]
namespace GlobalTheory.Survey.CoverPinCounterexample
theorem _root_.solution {a b : ℕ} (hab : Nat.Coprime a b) {P : Ideal (𝓞 E)} (hP : P ≠ ⊤) (ha : (a : 𝓞 E) ∈ P) :
    (b : 𝓞 E) ∉ P := by
  intro hb
  obtain ⟨u, v, huv⟩ : IsCoprime (a : 𝓞 E) (b : 𝓞 E) := Nat.Coprime.cast hab
  exact hP ((Ideal.eq_top_iff_one _).2 (huv ▸ P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hb)))
end GlobalTheory.Survey.CoverPinCounterexample
