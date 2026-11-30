-- Prove2me | solution 1 for GlobalTheory.HeckeSplitRow.eq_one_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:35:19.234436+00:00
-- url     : https://prove2.me/submissions/3db911d7-7c80-407a-8492-be0c5217871e

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AgreementAtAlmostAllSplitPrimes
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharCmEqOneOfTrivialDegreeOneStatement
import Definitions.hex_21.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyResidueDegreeOnePrimeMovedByGaloisStatement
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharEqOfSplitOfTied
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_HeckeSplitRow_loc_eq_one
import Theorems.hex_41.hex_78.Thm_GlobalTheory_HeckeSplitRow_complexConj_eq
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_HeckeSplit_trivAt_iff
import Theorems.hex_48.hex_2b.Thm_GlobalTheory_T_eventually_residueDegreeOne_prime_moved_by_galois
import Theorems.hex_35.hex_57.Thm_GlobalTheory_T_heckeChar_cm_eq_one_of_trivial_degree_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitRow
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host
namespace GlobalTheory.HeckeSplitRow
theorem _root_.solution {R : Ranks} (H : Host R) (ν : HChar H.E)
    (h : ∀ᶠ w in Filter.cofinite, IsSplitPl H w → ν.UnrAt w ∧ ν.val w = 1) : ν = 1 := by
  have : IsCMField H.E := H.isCMField_hostE
  apply Subtype.ext
  refine GlobalTheory.T.heckeChar_cm_eq_one_of_trivial_degree_one (maximalRealSubfield H.E) H.E ν.1 ν.2 ?_
  filter_upwards [h, GlobalTheory.T.eventually_residueDegreeOne_prime_moved_by_galois (maximalRealSubfield H.E) H.E (IsCMField.complexConj H.E)
    (IsCMField.complexConj_ne_one H.E)] with w hw hs hd
  obtain ⟨x, hx, hy⟩ := hs hd
  have hsp : IsSplitPl H w := ⟨x, hx, fun y hyx => hy y (by rw [complexConj_eq]; exact hyx)⟩
  exact (GlobalTheory.HeckeSplit.trivAt_iff H.E ν w).2 (loc_eq_one ν w (hw hsp).1 (hw hsp).2)
end GlobalTheory.HeckeSplitRow
