-- Prove2me | Definitions.hex_c5.hex_f2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockConjugation
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockConjugation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:33.504826+00:00
-- url     : https://prove2.me/theorems/c5f26c1a-09a1-4d25-9049-9b6c11abb6ce
-- title:
--   Block Conjugation
-- statement:
--   Definitions and structural lemmas for Block Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BlockConjugation.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.BlockConjugation.HasFlag :
    {H k : Type} → [inst : Group H] → [inst_1 : CommRing k] → {n : ℕ} → (H →* GL (Fin n) k) → (Fin n → H →* kˣ) → Prop :=
    fun {H k : Type} [Group H] [CommRing k] {n : ℕ} (r : H →* GL (Fin n) k) (κ : Fin n → H →* kˣ) ↦
      ∃ (g : GL (Fin n) k),
        ∀ (s : H),
          (∀ (i j : Fin n), j < i → (↑(g * (r : H → GL (Fin n) k) s * g⁻¹) : Matrix (Fin n) (Fin n) k) i j = (0 : k)) ∧
            ∀ (i : Fin n),
              (↑(g * (r : H → GL (Fin n) k) s * g⁻¹) : Matrix (Fin n) (Fin n) k) i i = (↑((κ i : H → kˣ) s) : k)
def UpperTheory.Reformulated.B.BlockConjugation.blk {k : Type} [CommRing k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.of (Fin.cons (Fin.cons 1 0) (fun i => Fin.cons 0 (A i)))


