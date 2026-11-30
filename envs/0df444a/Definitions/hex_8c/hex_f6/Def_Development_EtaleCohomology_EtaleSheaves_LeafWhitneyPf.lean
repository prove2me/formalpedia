-- Prove2me | Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:40:58.97591+00:00
-- url     : https://prove2.me/theorems/8cf64fe2-c6fa-5cbe-949e-08b8d8d5b7ee
-- title:
--   Leaf Whitney Pf
-- statement:
--   Definitions and structural lemmas for Leaf Whitney Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.D2.WhitneyPf
variable {q : ℕ}
def ccup {E : Spc} {i j k : ℕ} (a : Ht q E (2 * i) i) (b : Ht q E (2 * j) j) (hk : i + j = k) : Ht q E (2 * k) k :=
  (cup q a b).cast (by subst hk; push_cast; ring) (by subst hk; push_cast; ring)
section
variable [NeZero q]
def yExpr {E E' : Spc} (g : E' ⟶ E) (L : E' ⟶ ofCat (glCat 1)) (c : ∀ j : ℕ, Ht q E (2 * j) j) (a : ℕ) :
    Ht q E' (2 * a) a :=
  ∑ j : Fin (a + 1), ccup (pull _ g _ _ (c j)) (cpow q (c1 q L) (a - j)) (by have := j.isLt; omega)
end
def eExpr {E : Spc} (c d : ∀ j : ℕ, Ht q E (2 * j) j) (k : ℕ) : Ht q E (2 * k) k :=
  ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).attach,
    ccup (c p.1.1) (d p.1.2) (Finset.HasAntidiagonal.mem_antidiagonal.1 p.2)
end LateralTheory.E.D2.WhitneyPf
namespace LateralTheory.E.D2
open WhitneyPf
end LateralTheory.E.D2


