-- Prove2me | solution 1 for UnitaryThetaMoves.movHom_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:35:13.737059+00:00
-- url     : https://prove2.me/submissions/7236dc59-2e7b-4189-8eb0-0930e9490656

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
open scoped Matrix
namespace UnitaryThetaMoves
theorem _root_.solution {K : Type*} [Field K] {N N' : ℕ} (k : GL (Fin N) K) (k' : GL (Fin N') K)
    (x : Matrix (Fin N') (Fin N) K) : movHom K k⁻¹ k'⁻¹ (movHom K k k' x) = x := by
  simp only [movHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, inv_inv]
  first
  | (rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      Units.inv_mul, Matrix.mul_one])
  | (simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
     rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one])
  | simp [Matrix.mul_assoc]
end UnitaryThetaMoves
