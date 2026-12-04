-- Prove2me | Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:54.888155+00:00
-- url     : https://prove2.me/theorems/c90faeed-69cc-5f24-b132-58337cafe052
-- title:
--   Dual Weyl Levi Projection Denominators Of Hypotheses
-- statement:
--   Definitions and structural lemmas for Dual Weyl Levi Projection Denominators Of Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Theorems.hex_5f.hex_92.Thm_Formalism_CohomologicalDescent_LR_fock_add_left
import Theorems.hex_87.hex_0a.Thm_Formalism_CohomologicalDescent_LR_fock_add_right
import Theorems.hex_3e.hex_ad.Thm_Formalism_CohomologicalDescent_LR_fock_smul_left
import Theorems.hex_c8.hex_b4.Thm_Formalism_CohomologicalDescent_LR_fock_smul_right
import Theorems.hex_bb.hex_35.Thm_Formalism_CohomologicalDescent_LR_fock_symm
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
namespace GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
def lpFock (σ : Type) : LinearMap.BilinForm ℚ (MvPolynomial σ ℚ) :=
  LinearMap.mk₂ ℚ fockQ (fun f f' g => Formalism.CohomologicalDescent.LR.fock_add_left f f' g)
    (fun c f g => Formalism.CohomologicalDescent.LR.fock_smul_left c f g)
    (fun f g g' => Formalism.CohomologicalDescent.LR.fock_add_right f g g')
    (fun c f g => Formalism.CohomologicalDescent.LR.fock_smul_right c f g)
def lpTen (p q : ℕ) : LinearMap.BilinMap ℚ (MvPolynomial (Fin p × Fin p) ℚ ⊗[ℚ] MvPolynomial (Fin q × Fin q) ℚ) ℚ :=
  (lpFock (Fin p × Fin p)).tmul (lpFock (Fin q × Fin q))
def lpF (N : ℕ) (ν : Fin N → ℕ) : LinearMap.BilinForm ℚ (dualWeyl ℚ N N ν) :=
  (lpFock (Fin N × Fin N)).compl₁₂ (dualWeyl ℚ N N ν).subtype (dualWeyl ℚ N N ν).subtype
theorem lpF_eq_zero {N : ℕ} {ν : Fin N → ℕ} (z : dualWeyl ℚ N N ν)
    (h : ∀ x : dualWeyl ℚ N N ν, fockQ (x : MvPolynomial (Fin N × Fin N) ℚ) z = 0) : z = 0 := by
  by_contra hz
  have hz' : (z : MvPolynomial (Fin N × Fin N) ℚ) ≠ 0 := fun h0 => hz (Subtype.ext h0)
  exact absurd (h z) (ne_of_gt ((fockQPos _ (z : MvPolynomial (Fin N × Fin N) ℚ) z).2 hz'))
theorem lpF_nondeg (N : ℕ) (ν : Fin N → ℕ) : (lpF N ν).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · refine lpF_eq_zero x fun z => ?_
    rw [Formalism.CohomologicalDescent.LR.fock_symm]
    exact hx z
  · exact lpF_eq_zero y fun z => hy z
def lpRes (p q : ℕ) (ν : Fin (p + q) → ℕ) :
    dualWeyl ℚ (p + q) (p + q) ν →ₗ[ℚ] MvPolynomial (Fin p × Fin p) ℚ ⊗[ℚ] MvPolynomial (Fin q × Fin q) ℚ :=
  (resT ℚ p q).toLinearMap ∘ₗ (dualWeyl ℚ (p + q) (p + q) ν).subtype
def lpK (p q : ℕ) (ν : Fin (p + q) → ℕ) : ℚ :=
  fockQ (hw ℚ le_rfl ν) (hw ℚ le_rfl ν) /
    (fockQ (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) *
      fockQ (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j))) (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j))))
def lpBeta (p q : ℕ) (ν : Fin (p + q) → ℕ) : LinearMap.BilinForm ℚ (dualWeyl ℚ (p + q) (p + q) ν) :=
  lpK p q ν • (lpTen p q).compl₁₂ (lpRes p q ν) (lpRes p q ν)
def lpT (p q : ℕ) (ν : Fin (p + q) → ℕ) : Module.End ℚ (dualWeyl ℚ (p + q) (p + q) ν) :=
  ((lpF (p + q) ν).toDual (lpF_nondeg (p + q) ν)).symm.toLinearMap ∘ₗ (lpBeta p q ν).flip
end GlobalTheory.LeviCut


