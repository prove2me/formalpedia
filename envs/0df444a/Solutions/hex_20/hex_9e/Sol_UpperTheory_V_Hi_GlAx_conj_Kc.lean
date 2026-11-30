-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.conj_Kc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:31:05.899871+00:00
-- url     : https://prove2.me/submissions/16173272-0e13-4dbe-a5b8-f32307191129

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution {c c' : ℤ} {S : Subgroup (GL (Fin n) k)} {g : GL (Fin n) k} (hS : g ∈ S) (h : Bd c g ∧ Bd c g⁻¹)
    (t : Fin n → kˣ) (a : Fin n → ℤ) (ht : ∀ i, valuation k (t i : k) = uniformizer k ^ a i)
    (H : ∀ i j, (∀ x ∈ S, (x.val - 1) i j = 0) ∨ c' + a j ≤ c + a i) :
    Bd c' (diagT k (Fin n) t * g * (diagT k (Fin n) t)⁻¹) ∧
      Bd c' (diagT k (Fin n) t * g * (diagT k (Fin n) t)⁻¹)⁻¹ := by
  refine ⟨h.1.conj t a ht fun i j => (H i j).imp_left fun H => H _ hS, ?_⟩
  rw [conj_inv]
  exact h.2.conj t a ht fun i j => (H i j).imp_left fun H => H _ (inv_mem hS)
end UpperTheory.V.Hi.GlAx
