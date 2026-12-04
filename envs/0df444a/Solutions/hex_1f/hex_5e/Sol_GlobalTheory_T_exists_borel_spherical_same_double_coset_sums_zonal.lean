-- Prove2me | solution 1 for GlobalTheory.T.exists_borel_spherical_same_double_coset_sums_zonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:20:34.909095+00:00
-- url     : https://prove2.me/submissions/31509e61-47aa-462f-b8ce-d4d10b8f2823

import Mathlib
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalSameDoubleCosetSumsZonal
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_1b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasBoundedSumsOne
import Definitions.hex_7f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalSameDoubleCosetSumsZonalStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_7a.hex_6e.Thm_GlobalTheory_ZonalBorel_exists_isBorelSph_hAct_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.GLDoubling
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (α : Fin n → ℂˣ), HasSatake π α → ∀ ω : GL (Fin n) k → ℂ, IsZonal π (KO k (Fin n)) ω → ∃ φ : GL (Fin n) k → ℂ, IsBorelSph k (fun i : Fin n => (α i : ℂ) * (((resCard k : ℝ) ^ (((i : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) : ℝ) : ℂ)) φ ∧ ∀ g, Formalism.UG.hAct (KO k (Fin n)) (Formalism.UG.dosetInd ℂ (KO k (Fin n)) g) ω 1 = Formalism.UG.hAct (KO k (Fin n)) (Formalism.UG.dosetInd ℂ (KO k (Fin n)) g) φ 1 := by
  first | exact @GlobalTheory.ZonalBorel.exists_isBorelSph_hAct_eq | exact GlobalTheory.ZonalBorel.exists_isBorelSph_hAct_eq | (intros; apply GlobalTheory.ZonalBorel.exists_isBorelSph_hAct_eq <;> assumption)
end _root_.GlobalTheory.T
