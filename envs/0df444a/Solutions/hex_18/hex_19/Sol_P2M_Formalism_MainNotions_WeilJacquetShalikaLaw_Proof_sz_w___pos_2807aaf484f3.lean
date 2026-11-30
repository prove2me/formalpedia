-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_w___pos_2807aaf484f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:47.37678+00:00
-- url     : https://prove2.me/submissions/fa141490-8f99-48f4-abde-4aef765fb62c

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Theorems.hex_2a.hex_c7.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_b__pos_35b78f13d698
import Theorems.hex_a7.hex_d3.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_n_pos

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
theorem _root_.solution (s : Scale) (R : Ranks) : 0 < s.w'' R.n := by
  unfold Scale.w''
  have hn : (0 : ℝ) < R.n := by exact_mod_cast sz_n_pos R
  exact div_pos (sz_b'_pos s) (mul_pos (by linarith [s.one_lt_alt]) hn)
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
