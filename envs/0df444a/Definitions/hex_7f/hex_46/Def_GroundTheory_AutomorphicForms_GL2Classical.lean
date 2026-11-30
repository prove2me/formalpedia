-- Prove2me | Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
-- name    : GroundTheory_AutomorphicForms_GL2Classical
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:57.464065+00:00
-- url     : https://prove2.me/theorems/7f46af48-4a61-5a9d-889d-6f4c91706bf2
-- title:
--   GL2 Classical
-- statement:
--   Definitions and structural lemmas for GL2 Classical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical.lean

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Theorems.hex_21.hex_79.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_isKFinite
import Theorems.hex_ff.hex_37.Thm_GroundTheory_Automorphic_GL2Classical_hasModerateGrowth_liftEquiv_cuspForm
import Theorems.hex_7e.hex_f0.Thm_GroundTheory_Automorphic_GL2Classical_isCuspidal_liftEquiv_cuspForm
import Theorems.hex_6a.hex_d1.Thm_GroundTheory_Automorphic_GL2Classical_isSmooth_adelicLift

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
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}
theorem liftEquiv_spec_of_mdifferentiable
    (f : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (hhol : MDiff (f : ℍ → ℂ)) :
    IsLeftInvariant (liftEquiv N k f : AdelicGL ℚ 2 → ℂ) ∧
      IsSmooth (liftEquiv N k f : AdelicGL ℚ 2 → ℂ) ∧ IsKFinite (liftEquiv N k f : AdelicGL ℚ 2 → ℂ) :=
  ⟨(liftEquiv N k f).2.isLeftInvariant,
    isSmooth_adelicLift (fun γ hγ => SlashInvariantForm.slash_action_eqn f γ hγ) hhol,
    (liftEquiv N k f).2.isKFinite⟩
theorem liftEquiv_cuspForm_spec (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    IsLeftInvariant (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ∧
      IsSmooth (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ∧
      IsKFinite (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ∧
      HasModerateGrowth (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ∧
      IsCuspidal (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) := by
  obtain ⟨h1, h2, h3⟩ := liftEquiv_spec_of_mdifferentiable f.toSlashInvariantForm f.holo'
  exact ⟨h1, h2, h3, hasModerateGrowth_liftEquiv_cuspForm f, isCuspidal_liftEquiv_cuspForm f⟩
end GL2Classical
end
end GroundTheory.Automorphic


