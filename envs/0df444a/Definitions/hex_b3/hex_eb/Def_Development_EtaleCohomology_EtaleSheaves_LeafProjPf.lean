-- Prove2me | Definitions.hex_b3.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafProjPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:57.521858+00:00
-- url     : https://prove2.me/theorems/b3eb5065-919a-40b6-b076-5c16e991e47a
-- title:
--   Leaf Proj Pf
-- statement:
--   Definitions and structural lemmas for Leaf Proj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjPf.lean

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafProjPf
def Phi (q : ℕ) {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) (n i : ℤ) :
    (∀ j : Fin N, Ht q E (n - 2 * (j : ℕ)) (i - (j : ℕ))) → Ht q (pullback V (PGL.pr N)) n i := fun a =>
  ∑ j : Fin N, ((cup q (pull _ (pullback.fst V (PGL.pr N)) _ _ (a j))
      (cpow q (c1 q (pullback.snd V (PGL.pr N) ≫ PGL.line N)) j)).cast (by ring) (by ring) : Ht q _ n i)
end LateralTheory.E.LeafProjPf


