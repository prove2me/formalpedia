-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemV.classNumber_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:36.768476+00:00
-- url     : https://prove2.me/submissions/a72d1301-85fe-42a1-897b-7264c689c6d4

import Definitions.hex_fc.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVN
import Definitions.hex_8e.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVL
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_27.hex_55.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CovolumeIntegerLatticeEq
import Definitions.hex_c9.hex_07.Def_Formalism_FlagUnipotentLattices_ArithmeticIdentityEntries
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Theorems.hex_4d.hex_64.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_classNumberBound
import Theorems.hex_ba.hex_f5.Thm_Formalism_HermitianLattices_Ext_L3_discrTower
import Theorems.hex_39.hex_59.Thm_Formalism_HermitianLattices_Ext_L3_finrank_eq_two_fDeg
import Theorems.hex_66.hex_23.Thm_Formalism_HermitianLattices_Ext_L3_vInv_pos
import Theorems.hex_98.hex_f2.Thm_Formalism_MainNotions_BridgeLemVN_fixF
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemV
open NumberField Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.MainNotions.BridgeLemV
theorem _root_.solution (hK : IsCMUnram K) :
    (classNumber K : ℝ) ≤ (2 * vInv K) ^ fDeg K * (1 + (fDeg K : ℝ) * Real.log (2 * vInv K)) ^ (2 * fDeg K) := by
  have hc := Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.classNumberBound K (fun w => hK.1.isComplex w)
  have hsq : Real.sqrt |(discr K : ℝ)| = (2 * vInv K) ^ fDeg K := by
    obtain ⟨h1, -, h3⟩ := discrTower K (cmF K) hK (Formalism.MainNotions.BridgeLemVN.fixF K)
    rw [h1, Real.sqrt_sq_eq_abs, h3, abs_of_nonneg (pow_nonneg (by linarith [vInv_pos K]) _)]
  rw [hsq, finrank_eq_two_fDeg hK, Real.log_pow] at hc
  exact hc
end Formalism.MainNotions.BridgeLemV
