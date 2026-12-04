-- Prove2me | solution 1 for GlobalTheory.LowTypeDetermined.word_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:58:05.607718+00:00
-- url     : https://prove2.me/submissions/851ab80c-822f-44fe-bc81-8c39c5d0c3fd

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Theorems.hex_41.hex_14.Thm_GlobalTheory_LowTypeDetermined_word_mem
import Theorems.hex_d2.hex_9b.Thm_GlobalTheory_LowTypeDetermined_isUnit_of_mem
import Theorems.hex_f4.hex_bc.Thm_GlobalTheory_LowTypeDetermined_conj_mem_lie
import Theorems.hex_fe.hex_93.Thm_GlobalTheory_LowTypeDetermined_exp_mul_eq
import Theorems.hex_a9.hex_f7.Thm_GlobalTheory_GardingVec_exp_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.LowTypeDetermined
theorem _root_.solution (hG : IsUnit G) (hρ : IsURepOn (Formalism.QuantumDeterminants.UH G) ρ) {h : Matrix (Fin n) (Fin n) ℂ}
    (hh : h ∈ Formalism.QuantumDeterminants.UH G) {w : H} (hw : w ∈ smooth G ρ) (l : List (Matrix (Fin n) (Fin n) ℂ))
    (hl : ∀ X ∈ l, X ∈ lie G) :
    l.foldr (dRep ρ) (ρ h w) = ρ h (l.foldr (fun X => dRep ρ (h⁻¹ * X * h)) w) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    have hX := hl X List.mem_cons_self
    have hl' := fun Y hY => hl Y (List.mem_cons_of_mem _ hY)
    have hX' := conj_mem_lie hG hh hX
    have hm : l.foldr (fun X => dRep ρ (h⁻¹ * X * h)) w ∈ smooth G ρ := by
      rw [← List.foldr_map (f := fun X => h⁻¹ * X * h) (g := dRep ρ)]
      refine word_mem hG hρ _ (fun Y hY => ?_) hw
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hY
      exact conj_mem_lie hG hh (hl' Z hZ)
    rw [List.foldr_cons, List.foldr_cons, ih hl', ← deriv_map _ (hasDerivAt_dRep hm hX')]
    unfold dRep
    congr 1
    funext t
    have e1 := hρ.1.2 _ (exp_mem hG hX t) _ hh
    have e2 := hρ.1.2 _ hh _ (exp_mem hG hX' t)
    rw [exp_mul_eq (isUnit_of_mem hG hh), e2] at e1
    exact (congrArg (fun A : H →L[ℂ] H => A _) e1).symm
end GlobalTheory.LowTypeDetermined
