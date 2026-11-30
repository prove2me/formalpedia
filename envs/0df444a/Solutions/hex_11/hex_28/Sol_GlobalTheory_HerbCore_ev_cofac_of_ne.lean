-- Prove2me | solution 1 for GlobalTheory.HerbCore.ev_cofac_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:48:29.420474+00:00
-- url     : https://prove2.me/submissions/83111dea-e104-421a-8a09-0fa270fdacf0

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
import Theorems.hex_25.hex_37.Thm_GlobalTheory_HerbCore_ev_cofac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
namespace GlobalTheory.HerbCore
theorem _root_.solution {t s : S} (h : t ≠ s) : ev a t (cofac a s) = 0 := by
  rw [ev_cofac]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ t⟩) (sub_self _)
end GlobalTheory.HerbCore
