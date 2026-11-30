-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_Kg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:57:26.953834+00:00
-- url     : https://prove2.me/submissions/6698f3f1-06c0-4aa0-892f-68097d936112

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Theorems.hex_6d.hex_2a.Thm_PI_MassDataKppVolLemmas_LocB_eOf_natCast
import Theorems.hex_b9.hex_58.Thm_PI_MassDataKppVolLemmas_LocB_fmat
import Theorems.hex_63.hex_23.Thm_PI_MassDataKppVolLemmas_LocB_smul_mem
import Theorems.hex_85.hex_e6.Thm_PI_MassDataKppVolLemmas_LocB_Kset
import Theorems.hex_74.hex_3a.Thm_PI_MassDataKppVolLemmas_Loc_locM_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open Formalism.MainNotions.S (AutInst)
open Formalism.L2.SG.HidaSetting
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (g : ℕ) (a c : Af I.F) (ha : a * a = a) (hc : c ∈ Formalism.UG.intAd I.F)
    (hgc : (g : Af I.F) * c = 1 - a) (x : I.Gf) (hx : x ∈ I.Kset) : locG I (1 - a) x ∈ I.Kg g := by
  have h1a : (1 - a) * (1 - a) = 1 - a := by
    have : (1 - a) * (1 - a) = 1 - a - a + a * a := by ring
    rw [this, ha]
    ring
  have hi1a : 1 - a ∈ Formalism.UG.intAd I.F := by
    rw [← hgc]
    exact mul_mem (natCast_mem _ g) hc
  have hx' : ∀ y, y ∈ I.Lf ↔ I.fmat x *ᵥ y ∈ I.Lf := hx
  refine And.intro (LocB_Kset I (1 - a) h1a hi1a x hx) (fun y hy => ?_)
  refine ⟨eOf I c • ((I.fmat x - 1) *ᵥ y), LocB_smul_mem I _ c hc ?_, ?_⟩
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact I.Lf.sub_mem ((hx' y).mp hy) hy
  · rw [LocB_fmat I (1 - a) h1a, Loc_locM_sub_one, ← hgc, ← LocB_eOf_mul, LocB_eOf_natCast, mul_smul]
end PI.MassDataKppVolLemmas
