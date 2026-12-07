-- Prove2me | solution 1 for GlobalTheory.T.deltaRingHom_unique_of_adicTopologicalBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:19.61212+00:00
-- url     : https://prove2.me/submissions/404f77ec-0a26-48b7-9dd0-8d8197aabbcc

import Mathlib
import Definitions.hex_4c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaRingHomUniqueOfAdicTopologicalBasis
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_e0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaRingHomUniqueOfAdicTopologicalBasisStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ac.hex_3e.Thm_GlobalTheory_BSP_deltaHom_unique_of_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (Q : Type) [CommRing Q] (C : Type) [CommRing C] (DQ : Delta l Q) (DC : Delta l C) (J : Ideal A) (JC : Ideal C) (i : A →+* Q) (w : Q) (tb : TopBasis i J (Digits l)), (∀ α, tb.b α = α.1.prod fun k n => (DQ.δ^[k] w) ^ n) → IsHausdorff JC C → ∀ h h' : Q →+* C, IsδMap DQ DC h → IsδMap DQ DC h' → J.map (h.comp i) ≤ JC → h.comp i = h'.comp i → h w = h' w → h = h' := by
  first | exact @GlobalTheory.BSP.deltaHom_unique_of_base | exact GlobalTheory.BSP.deltaHom_unique_of_base | (intros; apply GlobalTheory.BSP.deltaHom_unique_of_base <;> assumption)
end _root_.GlobalTheory.T
