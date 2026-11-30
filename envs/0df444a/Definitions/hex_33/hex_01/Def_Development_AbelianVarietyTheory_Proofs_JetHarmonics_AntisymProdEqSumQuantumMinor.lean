-- Prove2me | Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinor
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:24:47.703412+00:00
-- url     : https://prove2.me/theorems/3301d985-dca4-408f-8a3e-8f5b428aedb0
-- title:
--   Antisym Prod Eq Sum Quantum Minor
-- statement:
--   Definitions and structural lemmas for Antisym Prod Eq Sum Quantum Minor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AntisymProdEqSumQuantumMinor.lean

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
namespace GlobalTheory.ScalarColsMinor
noncomputable def bord {p m : ℕ} (M : Matrix (Fin (p + m)) (Fin p) ℂ) (c : Fin m → Fin (p + m)) :
    Matrix (Fin (p + m)) (Fin (p + m)) ℂ :=
  Matrix.of fun a : Fin (p + m) => Fin.append (M a) (fun k : Fin m => if a = c k then (1 : ℂ) else 0)
end GlobalTheory.ScalarColsMinor


