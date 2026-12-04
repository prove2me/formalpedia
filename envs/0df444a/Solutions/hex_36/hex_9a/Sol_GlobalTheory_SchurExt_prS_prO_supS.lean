-- Prove2me | solution 1 for GlobalTheory.SchurExt.prS_prO_supS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:55.49651+00:00
-- url     : https://prove2.me/submissions/d51f829b-22a0-4055-8c50-3fe9f205545a

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_87.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsOnSupportedAtPlaces
import Theorems.hex_5d.hex_61.Thm_GlobalTheory_SchurExt_prS_apply
import Theorems.hex_62.hex_95.Thm_GlobalTheory_SchurExt_prO_apply
import Theorems.hex_a9.hex_42.Thm_GlobalTheory_SchurExt_pLoc_pFin_idemS_of_not_mem
import Theorems.hex_88.hex_f5.Thm_GlobalTheory_SchurExt_pLoc_pFin_one_apply
import Theorems.hex_4d.hex_98.Thm_GlobalTheory_SchurExt_one_sub_idemS_mul_sub_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.SchurExt
theorem _root_.solution (E : Type) [Field E] [NumberField E] (a : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    (∀ g ∈ GlobalTheory.JSW.supS E a S, prS S a g = g ∧ prO S a g = 1) ∧ ∀ g, prS S a g ∈ GlobalTheory.JSW.supS E a S := by
  refine ⟨fun g hg => ⟨?_, ?_⟩, fun g w hw => ?_⟩
  · refine Units.ext (Matrix.ext fun i j => ?_)
    rw [prS_apply]
    linear_combination (-1 : Ad E) * one_sub_idemS_mul_sub_eq_zero hg i j
  · refine Units.ext (Matrix.ext fun i j => ?_)
    rw [prO_apply]
    change _ = (1 : Matrix (Fin a) (Fin a) (Ad E)) i j
    linear_combination (one_sub_idemS_mul_sub_eq_zero hg i j)
  · refine Units.ext (Matrix.ext fun i j => ?_)
    change pLoc E w (pFin E ((prS S a g : Matrix (Fin a) (Fin a) (Ad E)) i j)) = (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
    rw [prS_apply, map_add, map_sub, map_mul, map_mul, map_add, map_sub, map_mul, map_mul,
      pLoc_pFin_idemS_of_not_mem hw, pLoc_pFin_one_apply]
    ring
end GlobalTheory.SchurExt
