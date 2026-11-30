-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.mem_diff_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:42.639524+00:00
-- url     : https://prove2.me/submissions/86517601-1fa5-4e62-b5ce-0d239c071209

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_1b.hex_bc.Thm_Formalism_L2_SG_Pf_LocVolPrim_mem_dual_one_iff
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
variable (ι : K ≃+* L)
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution (x : 𝓞 K) : x ∈ differentIdeal ℤ (𝓞 K) ↔
    ∀ b : K, (∀ s : 𝓞 K, ∃ z : ℤ, Algebra.trace ℚ K (b * (s : K)) = z) →
      ∃ o : 𝓞 K, algebraMap (𝓞 K) K o = (x : K) * b := by
  have h1 : (x : K) ∈ ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ↔
      x ∈ differentIdeal ℤ (𝓞 K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨x', hx', hxx⟩
      have : x' = x := RingOfIntegers.ext hxx
      rwa [← this]
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [← h1, coeIdeal_differentIdeal ℤ ℚ K (𝓞 K),
    FractionalIdeal.mem_inv_iff (by first | exact FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero | exact FractionalIdeal.dual_ne_zero one_ne_zero)]
  constructor
  · intro H b hb
    have := H b ((mem_dual_one_iff b).2 hb)
    rw [FractionalIdeal.mem_one_iff] at this
    exact this
  · intro H b hb
    rw [FractionalIdeal.mem_one_iff]
    exact H b ((mem_dual_one_iff b).1 hb)
end Formalism.L2.SG.Pf.LocVolPrim
