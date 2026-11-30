-- Prove2me | solution 1 for Formalism.MainNotions.RadialRuleConsequences.family_statement_of_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:46.652795+00:00
-- url     : https://prove2.me/submissions/812e024c-30db-4a4b-b6ce-a5764af332f7

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Theorems.hex_94.hex_55.Thm_Formalism_MainNotions_RadialRuleConsequences_family_statement_of_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.RadialRuleConsequences
theorem _root_.solution (H : UniformExportStatement) (CB Co Cd Cv C1 C2 Cs c C₁ : ℝ) :
    ∃ Cg₀ CI₀ C0₀ CA₀ : ℝ, ∀ Cg ≥ Cg₀, ∀ CI ≥ CI₀, ∀ C0 ≥ C0₀, ∀ CA ≥ CA₀, ∀ {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps),
      KudlaFamilyStatement Fm CB Co Cd Cv C1 C2 Cs c C₁ Cg CI C0 CA := by
  obtain ⟨a, b, c', d, h⟩ := H CB Co Cd Cv C1 C2 Cs c C₁
  exact ⟨a, b, c', d, fun Cg hg CI hI C0 h0 CA h1 _ Fm => family_statement_of_parts Fm (h Cg hg CI hI C0 h0 CA h1)⟩
end Formalism.MainNotions.RadialRuleConsequences
