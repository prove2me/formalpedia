-- Prove2me | solution 1 for UpperTheory.V.Tower.genIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:56:08.583816+00:00
-- url     : https://prove2.me/submissions/44a1d0df-a9e1-4500-8ff8-7caf1dead0ab

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_6e.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenDual
import Definitions.hex_4b.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_DinfTors
import Definitions.hex_a8.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenIff
import Theorems.hex_5a.hex_d6.Thm_UpperTheory_V_Tower_dinfTors
import Theorems.hex_a5.hex_ce.Thm_UpperTheory_V_Tower_genDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
namespace UpperTheory.V.Tower
theorem _root_.solution :
    ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (l : ℕ) [Fact l.Prime] (N : ℕ) (U : Subgroup (G k Ω)) (R : ℕ), IsClosed (U : Set (G k Ω)) → (GenLE ℤ_[l] (Xinf l N U) R ↔ xRank l N U ≤ R) := by
  intro k Ω _ _ _ _ _ l _ N U R hU
  exact UpperTheory.V.Tower.genDual l (Dinf l N U) R ((UpperTheory.V.Tower.dinfTors k Ω l N U).1 hU)
end UpperTheory.V.Tower
