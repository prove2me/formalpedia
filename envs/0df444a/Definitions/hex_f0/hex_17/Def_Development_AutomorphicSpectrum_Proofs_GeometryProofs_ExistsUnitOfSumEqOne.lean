-- Prove2me | Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:23:08.063922+00:00
-- url     : https://prove2.me/theorems/f0177ebc-d1b1-45fd-916d-2cb1e0ba00bc
-- title:
--   Exists Unit Of Sum Eq One
-- statement:
--   Definitions and structural lemmas for Exists Unit Of Sum Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
def kMinor {F : Type} [CommRing F] {n r : ℕ} (A : Matrix (Fin n) (Fin r) F) (k : ℕ) (hk : k ≤ r)
    (I : Fin k → Fin n) : F :=
  (A.submatrix I (Fin.castLE hk)).det
def NormAt {F : Type} [Field F] (O : Subring F) {n r : ℕ} (Y : Matrix (Fin n) (Fin r) F) (k : ℕ) (hk : k ≤ r)
    (I : Fin k → Fin n) : Prop :=
  kMinor Y k hk I ≠ 0 ∧ ∀ I' : Fin k → Fin n, kMinor Y k hk I' / kMinor Y k hk I ∈ O
def lastRow {r : ℕ} (k l : Fin r) : Fin ((k : ℕ) + 1) → Fin r := fun a =>
  if h : (a : ℕ) = k then l else ⟨a, by have := a.2; have := k.2; omega⟩
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell


