-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_level_conj__5b2f61e86c79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:46.858517+00:00
-- url     : https://prove2.me/submissions/cfc2e8f4-0209-4c74-8b19-f2bab6cc4d35

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
import Theorems.hex_6a.hex_95.Thm_GlobalTheory_CompanionTheory_LiftCusp_exists_nat_mul_mem
import Theorems.hex_64.hex_b5.Thm_GlobalTheory_CompanionTheory_LiftCusp_levelIdeal_mono
import Theorems.hex_7a.hex_c6.Thm_GroundTheory_Automorphic_GL2Classical_conj_unipFin_apply
import Theorems.hex_5d.hex_64.Thm_GroundTheory_Automorphic_GL2Classical_exists_level_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftCusp
open GroundTheory.Automorphic GroundTheory.Automorphic.GL2Classical GroundTheory.Automorphic.AutomorphicForm
open AdelicGLn GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (N)
namespace GlobalTheory.CompanionTheory.LiftCusp
theorem _root_.solution (w : FiniteAdelicGL ℚ 2) : ∃ M : ℕ, 0 < M ∧ ∀ y ∈ levelIdeal M,
    w⁻¹ * unipFin y * w ∈ Gamma0Level N ∧
      ((w⁻¹ * unipFin y * w : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) 1 1 - 1 ∈ levelIdeal N := by
  obtain ⟨M₀, hM₀, h₀⟩ := exists_level_conj N w
  obtain ⟨D, hD, hDe⟩ := exists_nat_mul_mem
    (((w⁻¹ : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) 1 0 * (w : Matrix (Fin 2) (Fin 2) 𝔸f) 1 1)
  refine ⟨M₀ * (N * D), Nat.mul_pos hM₀ (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne N)) hD),
    fun y hy => ⟨h₀ y (levelIdeal_mono (Dvd.intro _ rfl) hy), ?_⟩⟩
  obtain ⟨t, ht, rfl⟩ := hy
  rw [conj_unipFin_apply, Matrix.one_apply_eq, add_sub_cancel_left]
  exact ⟨(M₀ : 𝔸f) * t * _, mul_mem (mul_mem (natCast_mem _ M₀) ht) hDe, by push_cast; ring⟩
end GlobalTheory.CompanionTheory.LiftCusp
