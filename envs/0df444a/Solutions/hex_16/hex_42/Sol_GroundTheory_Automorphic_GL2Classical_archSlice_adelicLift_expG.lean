-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.archSlice_adelicLift_expG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:19.996507+00:00
-- url     : https://prove2.me/submissions/198667a3-af87-4e7f-9d99-62d27fd500d7

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_bf.hex_df.Thm_GroundTheory_Automorphic_GL2Classical_archLift_eq_entryLift
import Theorems.hex_0d.hex_64.Thm_GroundTheory_Automorphic_GL2Classical_det_archToReal_expG_pos
import Theorems.hex_a3.hex_dc.Thm_GroundTheory_Automorphic_GL2Classical_infEmb_eq_realEmb
import Theorems.hex_35.hex_b9.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_mul_finEmb_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (g : AdelicGL ℚ 2) (Y : archLie ℚ 2) :
    archSlice (adelicLift N k f) g (1 * (isExpLieAlgebra ℚ 2).expG Y) =
      entryLift k (f ∘ ofComplex) (fun i j =>
        ∑ a, (decompGL N g : Matrix (Fin 2) (Fin 2) ℝ) i a * archLin (NormedSpace.exp ((Y : ArchMatrix ℚ 2))) a j) := by
  obtain ⟨hpos, γ, u, hu, hg⟩ := decompGL_spec N g
  set h := decompGL N g
  have hPval : (fun i j => ∑ a, (h : Matrix (Fin 2) (Fin 2) ℝ) i a *
      archLin (NormedSpace.exp ((Y : ArchMatrix ℚ 2))) a j) =
      ((h * archToReal ((isExpLieAlgebra ℚ 2).expG Y) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext i j
    rw [Units.val_mul, Matrix.mul_apply]
    rfl
  have hdet : 0 < (h * archToReal ((isExpLieAlgebra ℚ 2).expG Y)).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos hpos (det_archToReal_expG_pos Y)
  rw [archSlice_apply, one_mul]
  conv_lhs => rw [hg]
  rw [infEmb_eq_realEmb, mul_assoc _ _ (realEmb _), ← realEmb_mul_finEmb_comm, ← mul_assoc,
    mul_assoc (diagonal ℚ 2 γ), ← map_mul, adelicLift_apply hf γ hdet hu, archLift_eq_entryLift k f hdet, hPval]
end GroundTheory.Automorphic.GL2Classical
