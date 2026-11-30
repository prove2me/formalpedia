-- Prove2me | Definitions.hex_80.hex_20.Def_Formalism_PeriodIntegrals_MirabIndex
-- name    : Formalism_PeriodIntegrals_MirabIndex
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T03:50:17.296024+00:00
-- url     : https://prove2.me/theorems/80204686-8782-4434-8713-84e782e0c035
-- title:
--   Mirab Index
-- statement:
--   Definitions and structural lemmas for Mirab Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/MirabIndex.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.MirabIndex
def IsMirab {k : Type} [Field k] {n : ℕ} (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : Prop :=
  ∀ j, h (Fin.last n) j = if j = Fin.last n then 1 else 0
def IsUniU {k : Type} [Field k] {n : ℕ} (u : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : Prop :=
  (∀ i, u i i = 1) ∧ ∀ i j, j < i → u i j = 0
def MirabIndex : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (n : ℕ),
    Nat.card {h : GL (Fin (n + 1)) k // IsMirab (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k)} =
      Nat.card {u : GL (Fin (n + 1)) k // IsUniU (u : Matrix (Fin (n + 1)) (Fin (n + 1)) k)} *
        ∏ i ∈ Finset.Ico 1 (n + 1), (Fintype.card k ^ i - 1)
end PI.MirabIndex


