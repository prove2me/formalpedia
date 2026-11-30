-- Prove2me | solution 1 for GlobalTheory.Proof.ColumnInclusionRenaming.fockS_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:23:29.655063+00:00
-- url     : https://prove2.me/submissions/b8320201-a853-4d46-b123-5c7d540d7f85

import Mathlib
import Definitions.hex_1b.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceSubstitution
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ExtensionSingularValues
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnInclusionRenaming
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.Proof.ColumnInclusionRenaming
theorem _root_.solution {σ τ : Type} {e : σ → τ} (he : Function.Injective e) (f g : MvPolynomial σ ℂ) :
    fockS (rename e f) (rename e g) = fockS f g := by
  classical
  unfold fockS
  rw [support_rename_of_injective he, Finset.sum_image (fun _ _ _ _ h => Finsupp.mapDomain_injective he h)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_rename_mapDomain e he, coeff_rename_mapDomain e he]
  congr 2
  unfold mfact
  rw [Finsupp.mapDomain_support_of_injective he, Finset.prod_image (fun _ _ _ _ h => he h)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finsupp.mapDomain_apply he]
end GlobalTheory.Proof.ColumnInclusionRenaming
