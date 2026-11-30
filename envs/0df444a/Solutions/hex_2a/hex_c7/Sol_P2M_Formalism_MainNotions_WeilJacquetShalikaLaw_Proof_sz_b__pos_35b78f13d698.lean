-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_b__pos_35b78f13d698
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:12:46.648806+00:00
-- url     : https://prove2.me/submissions/1cc42395-d5f8-4d08-9dea-f6ae5525e794

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (s : Scale) : 0 < s.b' := by
  unfold Scale.b' Scale.a Scale.b Scale.X'
  exact div_pos (mul_pos (by linarith [s.one_lt_alt]) (Real.exp_pos _)) (Real.exp_pos _)
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
