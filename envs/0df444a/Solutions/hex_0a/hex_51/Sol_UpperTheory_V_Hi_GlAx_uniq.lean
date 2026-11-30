-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:40:19.313792+00:00
-- url     : https://prove2.me/submissions/7aeb3446-f470-4bde-ae12-d7761167e391

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_e5.hex_5c.Thm_UpperTheory_V_Hi_GlAx_mem_low
import Theorems.hex_f7.hex_2e.Thm_UpperTheory_V_Hi_GlAx_up_sub_one
import Theorems.hex_75.hex_53.Thm_UpperTheory_V_Hi_GlAx_low_sub_one
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} {x y : GL (Fin n) R} (t : Fin n → Rˣ) (hx : x ∈ unipB R (Fin n))
    (hy : y ∈ (unipB R (Fin n)).comap (GlobalTheory.CuspRep.invT n R)) (h : x * diagT R (Fin n) t * y = 1) :
    x = 1 ∧ diagT R (Fin n) t = 1 := by
  have e : x * diagT R (Fin n) t = y⁻¹ := eq_inv_of_mul_eq_one_left h
  have hy' := inv_mem hy
  have ht : t = 1 := funext fun i => Units.ext (by
    have h1 := (mem_low.1 hy').2 i
    rw [← e, Units.val_mul, val_diagT, mul_diagonal, ((mem_unipB _).1 hx).2, one_mul] at h1
    exact h1)
  rw [ht, map_one, mul_one] at e
  refine ⟨Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_)), by rw [ht, map_one]⟩
  rcases le_total i j with hij | hij
  · exact low_sub_one (e ▸ hy') hij
  · exact up_sub_one hx hij
end UpperTheory.V.Hi.GlAx
