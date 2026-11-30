-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.finiteDiagonal_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:48:19.145051+00:00
-- url     : https://prove2.me/submissions/90eb5e3f-90e0-4691-b491-8f9318262b37

import Mathlib
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_1c.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Periodic
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Theorems.hex_b5.hex_a4.Thm_GroundTheory_Automorphic_GL2Classical_finiteDiagonal_unipRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {w : FiniteAdelicGL ℚ 2} {M : ℕ}
    (hconj : ∀ y ∈ levelIdeal M, w⁻¹ * unipFin y * w ∈ Gamma0Level N) {γ : GL (Fin 2) ℚ}
    {u : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) (hw : w = finiteDiagonal ℚ 2 γ * u) {q : ℚ}
    (hq : algebraMap ℚ 𝔸f q ∈ levelIdeal M) :
    finiteDiagonal ℚ 2 (γ⁻¹ * unipRat q * γ) ∈ Gamma0Level N := by
  have hγ : finiteDiagonal ℚ 2 γ = w * u⁻¹ := by rw [hw, mul_inv_cancel_right]
  have : finiteDiagonal ℚ 2 (γ⁻¹ * unipRat q * γ) =
      u * (w⁻¹ * unipFin (algebraMap ℚ 𝔸f q) * w) * u⁻¹ := by
    rw [map_mul, map_mul, map_inv, finiteDiagonal_unipRat, hγ]
    group
  rw [this]
  exact mul_mem (mul_mem hu (hconj _ hq)) (inv_mem hu)
end GroundTheory.Automorphic.GL2Classical
