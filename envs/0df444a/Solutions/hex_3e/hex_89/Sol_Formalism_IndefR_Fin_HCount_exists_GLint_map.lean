-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.exists_GLint_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:39.353306+00:00
-- url     : https://prove2.me/submissions/9088d379-f625-4812-afac-639a8e30e285

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_f0.hex_55.Thm_Formalism_IndefR_Fin_HCount_intM_of_GLint
import Theorems.hex_f1.hex_1a.Thm_Formalism_IndefR_Fin_HCount_redM_mul
import Theorems.hex_f9.hex_57.Thm_Formalism_IndefR_Fin_HCount_exists_GLint_lift
import Theorems.hex_e7.hex_b0.Thm_Formalism_IndefR_Fin_HCount_exists_linearEquiv_map
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
variable [IsDiscreteValuationRing O]
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n L} (hM : IntM O M)
    (U : Submodule (IsLocalRing.ResidueField O) (n → IsLocalRing.ResidueField O))
    (hU : finrank (IsLocalRing.ResidueField O) (LinearMap.range (redM O M).mulVecLin) =
      finrank (IsLocalRing.ResidueField O) U) :
    ∃ g : GL n L, g ∈ Formalism.UG.GLint n O ∧ LinearMap.range (redM O ((g : Matrix n n L) * M)).mulVecLin = U := by
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_map _ U hU
  have hdet : (LinearMap.toMatrix' (φ : (n → IsLocalRing.ResidueField O) →ₗ[_] _)).det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' φ).ne_zero
  obtain ⟨g, hg, hred⟩ := exists_GLint_lift O _ hdet
  refine ⟨g, hg, ?_⟩
  rw [redM_mul O (intM_of_GLint O hg) hM, hred, Matrix.mulVecLin_mul, LinearMap.range_comp, ← hφ]
  congr 1
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
end Formalism.IndefR.Fin.HCount
