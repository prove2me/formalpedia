-- Prove2me | solution 2 for GlobalTheory.T.identityCoset_entry_proportional_columnDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:01.470782+00:00
-- url     : https://prove2.me/submissions/0f53581d-130b-4b61-b882-d11c3ff0c888

import Mathlib
import Definitions.hex_60.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdentityCosetEntryProportionalColumnDatum
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_c8.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdentityCosetEntryProportionalColumnDatumStatement
import Theorems.hex_23.hex_17.Thm_GlobalTheory_EntryBridge_entry_agree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (S : SymData k s R.k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → AtType Ch sel mu cst σ₀ P ι S → EntryAgree Ch sel mu cst σ₀ P ι S ν := by
  first | exact @GlobalTheory.EntryBridge.entry_agree | exact GlobalTheory.EntryBridge.entry_agree | (intros; apply GlobalTheory.EntryBridge.entry_agree <;> assumption)
end _root_.GlobalTheory.T
