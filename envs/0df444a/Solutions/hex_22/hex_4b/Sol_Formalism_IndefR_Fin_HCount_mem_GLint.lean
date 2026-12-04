-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.mem_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:31:31.240154+00:00
-- url     : https://prove2.me/submissions/5844d045-079c-4319-bcf5-637bad013d06

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_12.hex_49.Thm_Formalism_IndefR_Fin_HCount_map_subtype_injective
import Theorems.hex_36.hex_99.Thm_Formalism_IndefR_Fin_HCount_liftM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (g : GL n L) :
    g ∈ Formalism.UG.GLint n O ↔ IntM O (g : Matrix n n L) ∧ IntM O ((g⁻¹ : GL n L) : Matrix n n L) := by
  constructor
  · rintro ⟨g', rfl⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · change (g' : Matrix n n O).map O.subtype i j ∈ O
      exact ((g' : Matrix n n O) i j).2
    · rw [← map_inv]
      change ((g'⁻¹ : GL n O) : Matrix n n O).map O.subtype i j ∈ O
      exact (((g'⁻¹ : GL n O) : Matrix n n O) i j).2
  · rintro ⟨h1, h2⟩
    have e1 : liftM O _ h1 * liftM O _ h2 = 1 := by
      apply map_subtype_injective O
      change (liftM O _ h1 * liftM O _ h2).map O.subtype = (1 : Matrix n n O).map O.subtype
      rw [liftM_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    have e2 : liftM O _ h2 * liftM O _ h1 = 1 := by
      apply map_subtype_injective O
      change (liftM O _ h2 * liftM O _ h1).map O.subtype = (1 : Matrix n n O).map O.subtype
      rw [liftM_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    refine ⟨⟨liftM O _ h1, liftM O _ h2, e1, e2⟩, ?_⟩
    ext i j
    rfl
end Formalism.IndefR.Fin.HCount
