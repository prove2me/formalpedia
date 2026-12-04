-- Prove2me | solution 1 for GroundTheory.Global.norm_absNorm_cpow_neg_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:52:25.18459+00:00
-- url     : https://prove2.me/submissions/925e3b96-df38-4202-bd86-e392cfcbdfdf

import Mathlib
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Global_absNorm_rpow_neg_le_half
import Theorems.hex_95.hex_1c.Thm_GroundTheory_Global_norm_absNorm_cpow_neg_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Polynomial
open GroundTheory GroundTheory.Global
variable {K L V : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
omit [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 :=
  ((norm_absNorm_cpow_neg_le v le_rfl).trans (absNorm_rpow_neg_le_half v hs.le)).trans_lt
    (by norm_num)
end GroundTheory.Global
