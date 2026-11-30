-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:57:10.980499+00:00
-- url     : https://prove2.me/submissions/87443e00-c116-4aa0-ac34-3e870c78ceb1

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_6e.hex_2e.Thm_Formalism_L2_SG_Pf_LocVolPrim_isIntegral_iff_of_ringEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution (ι : K ≃+* L) (x : K) :
    (∃ o : 𝓞 L, algebraMap (𝓞 L) L o = ι x) ↔ ∃ o : 𝓞 K, algebraMap (𝓞 K) K o = x := by
  exact (IsIntegralClosure.isIntegral_iff (R := ℤ) (A := 𝓞 L)).symm.trans
    ((isIntegral_iff_of_ringEquiv ι x).trans (IsIntegralClosure.isIntegral_iff (R := ℤ) (A := 𝓞 K)))
end Formalism.L2.SG.Pf.LocVolPrim
