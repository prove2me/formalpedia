-- Prove2me | solution 1 for GlobalTheory.GramHeight.rho_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:32:01.257563+00:00
-- url     : https://prove2.me/submissions/9df3ea15-4a0e-40ac-8041-9abf90e9a4fc

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_59.hex_6b.Thm_GlobalTheory_RealPlaces_one_le_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)
namespace GlobalTheory.GramHeight
theorem _root_.solution (a : Fin (D.R.rS + 1)) :
    0 < rhoF D a ∧ rhoF D a ≤ 1 ∧ (rhoF D a)⁻¹ ≤ D.host.rdE ^ (D.R.rS + 1) := by
  have h1 : 1 ≤ D.host.rdE := GlobalTheory.RealPlaces.one_le_rdE D
  have ha : (a : ℕ) ≤ D.R.rS := Nat.lt_succ_iff.mp a.2
  have ha' : ((a : ℕ) : ℝ) ≤ D.R.rS := by exact_mod_cast ha
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith), ?_⟩
  rw [rhoF, Real.rpow_neg (by linarith), inv_inv, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le h1
  push_cast
  have : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith
end GlobalTheory.GramHeight
