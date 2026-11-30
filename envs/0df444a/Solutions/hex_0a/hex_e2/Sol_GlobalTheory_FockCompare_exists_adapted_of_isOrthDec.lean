-- Prove2me | solution 1 for GlobalTheory.FockCompare.exists_adapted_of_isOrthDec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:19:24.225132+00:00
-- url     : https://prove2.me/submissions/0301c3a8-9b9a-4dfd-b238-af46d03f8096

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonal
import Theorems.hex_64.hex_be.Thm_GlobalTheory_FockCompare_exists_orthogonal_basis_mem_or_mem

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
open GlobalTheory GlobalTheory.FockCompare
namespace GlobalTheory.FockCompare
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (s : InvFam V) (P N : Submodule D.host.E V.V) (τ₀ : D.what₂.Tau), IsOrthDec V τ₀ P N → (∀ τ, (∀ x ∈ P, s τ x = x) ∧ ∀ x ∈ N, s τ x = -x) → ∃ b : Module.Basis (Fin V.rank) D.host.E V.V, Adapted V b s := by
  intro D V s P N τ₀ h hs
  obtain ⟨b, hb, hm⟩ := exists_orthogonal_basis_mem_or_mem two_ne_zero V.hT.flip
    (fun x y => V.herm.eq y x) h.compl (fun x hx y hy => h.orth x hx y hy) V.rank_eq
  refine ⟨b, fun i j hij => hb j i hij.symm, fun τ i => ?_⟩
  exact (hm i).imp ((hs τ).1 _) ((hs τ).2 _)
end GlobalTheory.FockCompare
