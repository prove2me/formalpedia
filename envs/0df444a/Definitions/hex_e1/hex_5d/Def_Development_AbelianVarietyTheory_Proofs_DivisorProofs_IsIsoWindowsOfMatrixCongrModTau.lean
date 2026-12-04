-- Prove2me | Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:57:22.149467+00:00
-- url     : https://prove2.me/theorems/e15d5340-0980-5acd-84be-635cd7bc78a1
-- title:
--   Is Iso Windows Of Matrix Congr Mod Tau
-- statement:
--   Definitions and structural lemmas for Is Iso Windows Of Matrix Congr Mod Tau, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.WindowIso
section Gen
variable {B : Type} [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def lft (σ : B →+* B) (M : Matrix ι ι B) : ℕ → Matrix ι ι B
  | 0 => 1
  | n + 1 => M * (lft σ M n).map σ
noncomputable def rgt (σ : B →+* B) (N : Matrix ι ι B) : ℕ → Matrix ι ι B
  | 0 => 1
  | n + 1 => (rgt σ N n).map σ * N
noncomputable def kron (M N : Matrix ι ι B) : Matrix (ι × ι) (ι × ι) B :=
  Matrix.of fun x y => M x.1 y.1 * N y.2 x.2
end Gen
end GlobalTheory.WindowIso
namespace GlobalTheory.WindowIso
section Nil
end Nil
section Frame
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} (F : BFrame ε)
end Frame
end GlobalTheory.WindowIso
namespace GlobalTheory.WindowIso
end GlobalTheory.WindowIso


