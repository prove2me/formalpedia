-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:20:08.588689+00:00
-- url     : https://prove2.me/submissions/0f891e98-7868-475b-972e-f5bbeada5e22

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_c1.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mv
import Theorems.hex_6b.hex_d5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mv_mem
import Theorems.hex_55.hex_86.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset) (g : ℕ) (S : Set (VA I)) (N : Submodule (IntAf I.F I.E) (VA I))
    (hSN : S ⊆ N) (hS : ∀ s ∈ S, (I.fmat x - 1) *ᵥ s ∈ N) (hN : mL I g ≤ N) :
    ∀ v ∈ Mo I g S, I.fmat x *ᵥ v ∈ N := by
  refine mv_mem I (I.fmat x) g S N (fun s hs => ?_) (mL_mv I (fun y hy => K_mv I hx hy) g hN)
  have e : I.fmat x *ᵥ s = (I.fmat x - 1) *ᵥ s + s := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [e]
  exact N.add_mem (hS s hs) (hSN hs)
end Formalism.L2.SG.Pf.unitaryCongruence
