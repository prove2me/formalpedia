-- Prove2me | solution 1 for GroundTheory.Global.infiniteAdelicChar_apply_of_isReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:19.973587+00:00
-- url     : https://prove2.me/submissions/dfd6e30b-fc15-4540-8f1d-e4e7de45e0a9

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_1b.hex_f9.Thm_GroundTheory_Global_infiniteAdelicChar_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {w : InfinitePlace K} (hw : IsReal w)
    (z : w.Completion) : infiniteAdelicChar K w z = 𝐞 (-extensionEmbeddingOfIsReal hw z) := by
  rw [infiniteAdelicChar_apply, hw.mult_eq_one, ← extensionEmbeddingOfIsReal_apply hw,
    Complex.ofReal_re, Nat.cast_one, one_mul]
end GroundTheory.Global
