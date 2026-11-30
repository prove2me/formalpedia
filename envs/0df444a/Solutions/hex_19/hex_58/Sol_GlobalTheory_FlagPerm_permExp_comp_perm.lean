-- Prove2me | solution 1 for GlobalTheory.FlagPerm.permExp_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:01:09.205555+00:00
-- url     : https://prove2.me/submissions/0468809e-a946-4d34-b0e7-2f7321695252

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.FlagPerm
namespace GlobalTheory.FlagPerm
theorem _root_.solution {ι : Type} [Fintype ι] {N : ℕ} (σ : Equiv.Perm ι)
    (p : ι → Equiv.Perm (Fin N)) :
    permExp p = Finsupp.mapDomain (Prod.map σ id) (permExp (fun τ => p (σ τ))) := by
  have hinj : Function.Injective (Prod.map σ (id : Fin N → Fin N)) :=
    σ.injective.prodMap Function.injective_id
  ext ⟨a, i⟩
  obtain ⟨b, rfl⟩ := σ.surjective a
  have h := Finsupp.mapDomain_apply hinj (permExp (fun τ => p (σ τ))) (b, i)
  rw [show Prod.map σ (id : Fin N → Fin N) (b, i) = (σ b, i) from rfl] at h
  rw [h]
  rfl
end GlobalTheory.FlagPerm
