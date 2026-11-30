-- Prove2me | Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:41:53.316954+00:00
-- url     : https://prove2.me/theorems/c7fabd23-7f1f-4ef3-bf94-9cc8ce8c95d1
-- title:
--   Exists Fraction Field
-- statement:
--   Definitions and structural lemmas for Exists Fraction Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace GlobalTheory.Reg.CellChart
noncomputable def genLower {V Ω : Type} [CommRing Ω] {r : ℕ} (X : ∀ i j : Fin r, j < i → V) (x : V → Ω) :
    Matrix (Fin r) (Fin r) Ω := fun i j => if h : j < i then x (X i j h) else if i = j then 1 else 0
end GlobalTheory.Reg.CellChart


