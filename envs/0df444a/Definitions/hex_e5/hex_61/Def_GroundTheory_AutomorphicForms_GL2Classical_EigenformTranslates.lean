-- Prove2me | Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
-- name    : GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T08:29:28.393093+00:00
-- url     : https://prove2.me/theorems/e56187e4-42d5-5f98-b221-57d0c84fedd0
-- title:
--   Eigenform Translates
-- statement:
--   Definitions and structural lemmas for Eigenform Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslates.lean

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Definitions.hex_66.hex_ce.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
import Definitions.hex_58.hex_30.Def_GroundTheory_AutomorphicForms_GL2Classical_UnitaryEigenSpan
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_12.hex_f3.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_mem_cuspForms
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace Manifold NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (k) in

def holoBddSpace : Submodule ℂ (ℍ → ℂ) where
  carrier := {F | MDiff F ∧ ∀ σ : SL(2, ℤ), IsBoundedAtImInfty (F ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ σ)}
  add_mem' {F G} hF hG := ⟨hF.1.add hG.1, fun σ => by
    rw [SlashAction.add_slash]
    exact (hF.2 σ).add (hG.2 σ)⟩
  zero_mem' := ⟨mdifferentiable_const, fun σ => by
    rw [SlashAction.zero_slash]
    exact zero_form_isBoundedAtImInfty⟩
  smul_mem' c F hF := ⟨hF.1.const_smul c, fun σ => by
    have hpos : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ σ).det.val := by
      rw [Matrix.SpecialLinearGroup.det_mapGL]; exact one_pos
    rw [ModularForm.smul_slash, σ_of_det_pos hpos]
    exact (hF.2 σ).const_smul_left c⟩
def liftCusp (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) : cuspForms ℚ 2 :=
  ⟨(liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ), liftEquiv_mem_cuspForms f⟩
def translateSpanCusp (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) : Submodule ℂ (cuspForms ℚ 2) :=
  Submodule.span ℂ (Set.range fun g : FiniteAdelicGL ℚ 2 => finRepCusp ℚ 2 g (liftCusp f))
end GL2Classical
end
end GroundTheory.Automorphic


