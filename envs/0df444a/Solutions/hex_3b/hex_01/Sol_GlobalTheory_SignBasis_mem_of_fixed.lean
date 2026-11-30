-- Prove2me | solution 1 for GlobalTheory.SignBasis.mem_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:16:10.320126+00:00
-- url     : https://prove2.me/submissions/ea188f37-1cf9-4ef0-9481-984135bf41ec

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_f1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SignBasis
variable {E M ι : Type} [Field E] [StarRing E] [AddCommGroup M] [Module E M] [Fintype ι] [DecidableEq ι]
omit [StarRing E]
namespace GlobalTheory.SignBasis
theorem _root_.solution [CharZero E] {P N : Submodule E M} (hc : IsCompl P N) (s : Module.End E M)
    (hP : ∀ x ∈ P, s x = x) (hN : ∀ x ∈ N, s x = -x) (x : M) (hx : s x = x) : x ∈ P := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : x ∈ P ⊔ N)
  rw [map_add, hP y hy, hN z hz, add_right_inj] at hx
  have : (2 : E) • z = 0 := by rw [two_smul]; nth_rewrite 1 [← hx]; exact neg_add_cancel z
  rw [(smul_eq_zero.1 this).resolve_left two_ne_zero, add_zero]
  exact hy
end GlobalTheory.SignBasis
