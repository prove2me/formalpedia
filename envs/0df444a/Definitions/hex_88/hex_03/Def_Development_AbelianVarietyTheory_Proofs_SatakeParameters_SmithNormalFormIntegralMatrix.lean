-- Prove2me | Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:57:25.192706+00:00
-- url     : https://prove2.me/theorems/88038a60-d157-5fa8-84da-3606f4c5170a
-- title:
--   Smith Normal Form Integral Matrix
-- statement:
--   Definitions and structural lemmas for Smith Normal Form Integral Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
def IsUnimod {k : ℕ} (P : Matrix (Fin k) (Fin k) L) : Prop :=
  (∀ i j, P i j ∈ Formalism.UG.intL L) ∧
    ∃ P' : Matrix (Fin k) (Fin k) L, (∀ i j, P' i j ∈ Formalism.UG.intL L) ∧ P * P' = 1
def blk {m n : ℕ} (a : L) (A : Matrix (Fin m) (Fin n) L) : Matrix (Fin (m+1)) (Fin (n+1)) L :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => A i' j') j) i
def IsDiagF {m n : ℕ} (z : Matrix (Fin m) (Fin n) L) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → z i j = 0
end GlobalTheory.Hk3.Smith


