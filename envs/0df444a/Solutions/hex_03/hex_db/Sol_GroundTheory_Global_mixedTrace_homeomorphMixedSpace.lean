-- Prove2me | solution 1 for GroundTheory.Global.mixedTrace_homeomorphMixedSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:08.384643+00:00
-- url     : https://prove2.me/submissions/9ad27111-3cf5-4513-8a1e-053ad9b07b6f

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_homeomorphMixedSpace_apply
import Theorems.hex_4d.hex_f0.Thm_GroundTheory_Global_infiniteTrace_apply
import Theorems.hex_35.hex_1c.Thm_GroundTheory_Global_mixedTrace_apply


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
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (x : InfiniteAdeleRing K) :
    mixedTrace K (homeomorphMixedSpace K x) = infiniteTrace K x := by
  classical
  rw [mixedTrace_apply, homeomorphMixedSpace_apply, InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    infiniteTrace_apply, ← Fintype.sum_subtype_add_sum_subtype (fun w => IsReal w)]
  congr 1
  · refine Fintype.sum_congr _ _ fun w => ?_
    rw [w.2.mult_eq_one, Nat.cast_one, one_mul, ← extensionEmbeddingOfIsReal_apply w.2,
      Complex.ofReal_re]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex.symm) _ _
      fun w => ?_
    have hw : IsComplex w.1 := w.2
    show 2 * (extensionEmbedding w.1 (x w.1)).re = (w.1.mult : ℝ) * _
    rw [hw.mult_eq_two, Nat.cast_ofNat]
    rfl
end GroundTheory.Global
