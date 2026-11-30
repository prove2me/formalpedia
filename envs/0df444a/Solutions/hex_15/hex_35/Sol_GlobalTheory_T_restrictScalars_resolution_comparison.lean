-- Prove2me | solution 1 for GlobalTheory.T.restrictScalars_resolution_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T01:33:56.865138+00:00
-- url     : https://prove2.me/submissions/bf3cab47-3684-4499-8f36-361f5ee1c888

import Mathlib
import Definitions.hex_75.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionComparison
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_94.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionComparisonStatement
import Theorems.hex_08.hex_89.Thm_GlobalTheory_EtC_restrRes_comparison


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (F : Shv S), ∃ ρ : SemiMap (res S F) (res R ((restr φ).obj F)), (∀ (U : Scheme.{0}) (a : Sec F U), ρ.app U 0 (Sec.map (resι S F) a) = Sec.map (resι R ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a)) ∧ ∀ (E : Spc) (n : ℤ), Function.Bijective (ρ.op.app E n) := by
  first
  | exact @GlobalTheory.EtC.restrRes_comparison
  | exact GlobalTheory.EtC.restrRes_comparison
  | (intros; apply GlobalTheory.EtC.restrRes_comparison <;> assumption)
end _root_.GlobalTheory.T
