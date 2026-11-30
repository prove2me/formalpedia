-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.ANK_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:52:27.244367+00:00
-- url     : https://prove2.me/submissions/226d5af5-5125-4d51-96df-71ba8d8b0647

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
variable {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {a a' : diagPosSubgroup (Fin n) 𝕜} {u u' : upperUnipotentSubgroup (Fin n) 𝕜}
    {k k' : unitaryGroup (Fin n) 𝕜}
    (h : (a : GL (Fin n) 𝕜) * u * Unitary.toUnits k = (a' : GL (Fin n) 𝕜) * u' * Unitary.toUnits k') :
    a = a' ∧ u = u' := by
  set x : GL (Fin n) 𝕜 := ((a' : GL (Fin n) 𝕜) * u')⁻¹ * ((a : GL (Fin n) 𝕜) * u) with hx
  have hxB : x ∈ upperPosSubgroup (Fin n) 𝕜 :=
    mul_mem (inv_mem (mul_mem (diagPosSubgroup_le_upperPosSubgroup a'.2)
      (upperUnipotentSubgroup_le_upperPosSubgroup u'.2)))
      (mul_mem (diagPosSubgroup_le_upperPosSubgroup a.2)
        (upperUnipotentSubgroup_le_upperPosSubgroup u.2))
  have hxK : x = Unitary.toUnits k' * (Unitary.toUnits k)⁻¹ := by
    rw [hx, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have hxU : (x : Matrix (Fin n) (Fin n) 𝕜) ∈ unitaryGroup (Fin n) 𝕜 := by
    rw [hxK, ← map_inv, ← map_mul]
    exact (k' * k⁻¹).2
  have hx1 : x = 1 := Units.ext (eq_one_of_mem_unitaryGroup_of_isUpperTriangular hxU hxB.1 hxB.2)
  have hau : (a : GL (Fin n) 𝕜) * u = a' * u' := by
    rw [hx, inv_mul_eq_one] at hx1
    exact hx1.symm
  have hdiag : ∀ (c : diagPosSubgroup (Fin n) 𝕜) (v : upperUnipotentSubgroup (Fin n) 𝕜) (i : Fin n),
      (((c : GL (Fin n) 𝕜) * v : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i i =
        ((c : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i i := fun c v i => by
    rw [Units.val_mul, eq_diagonal_of_mem_diagPos c.2, diagonal_mul, v.2.2 i, mul_one,
      diagonal_apply_eq]
  have haa : a = a' := by
    apply Subtype.ext
    apply Units.ext
    rw [eq_diagonal_of_mem_diagPos a.2, eq_diagonal_of_mem_diagPos a'.2]
    congr 1
    funext i
    rw [← hdiag a u i, ← hdiag a' u' i, hau]
  refine ⟨haa, ?_⟩
  subst haa
  exact Subtype.ext (mul_left_cancel hau)
end GroundTheory.Automorphic.Reduction
