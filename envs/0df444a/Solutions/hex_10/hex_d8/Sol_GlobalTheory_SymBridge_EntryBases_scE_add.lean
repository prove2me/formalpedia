-- Prove2me | solution 1 for GlobalTheory.SymBridge.EntryBases.scE_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:46.269889+00:00
-- url     : https://prove2.me/submissions/0a81976c-fa39-439e-a27f-eedcd6aaf49f

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.EntryBases
theorem solution (n i : ℕ) (ex : ℕ → ℕ) : LocE.scE n ex (n + i) = ex i := by
  unfold LocE.scE; rw [if_neg (by omega), Nat.add_sub_cancel_left]
