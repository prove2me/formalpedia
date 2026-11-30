-- Prove2me | Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:57.243677+00:00
-- url     : https://prove2.me/theorems/d786ae24-2727-5c39-a538-fa5a72993d40
-- title:
--   Leaf Gysin Pf
-- statement:
--   Definitions and structural lemmas for Leaf Gysin Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity
def LeafPur : Prop := Hyp → ∀ d, ∃ pur : ∀ (q : ℕ) (P : SP d) (n i : ℤ),
    Ht q (sch.obj P.Z) n i →+ Hs q (opn P.U) (n + 2 * d) (i + d),
  ∀ (q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) →
  (∀ n i : ℤ, Function.Bijective (pur q P n i)) ∧
  (∀ (P' : SP d) (φ : P'.Hom P) (n i : ℤ) (a : Ht q (sch.obj P.Z) n i),
    Hs.pull q (opnMap φ.f _ _ φ.le) _ _ (pur q P n i a) = pur q P' n i (pull _ (sch.map φ.g) _ _ a)) ∧
  (∀ (n m i j : ℤ) (a : Ht q (sch.obj P.X) n i) (b : Ht q (sch.obj P.Z) m j),
    (Hs.fgt q (opn P.U) (n + m + 2 * d) (i + j + d) (pur q P (n + m) (i + j) (cup q (pull _ (sch.map P.ι) _ _ a) b)) :
      Ht q (sch.obj P.X) (n + m + 2 * d) (i + j + d)) =
      (cup q a (Hs.fgt q (opn P.U) (m + 2 * d) (j + d) (pur q P m j b) : Ht q (sch.obj P.X) (m + 2 * d) (j + d))).cast
        (by ring) (by ring)) ∧
  ∀ r : ℕ, r ∣ q → ∀ (n i : ℤ) (a : Ht q (sch.obj P.Z) n i),
    (pur r P n i (red q r _ _ _ a)).1 = red q r _ _ _ (pur q P n i a).1
namespace GysinPf
def castHs {q : ℕ} {P : Arrow Spc} {a b : ℤ} (i : ℤ) (h : a = b) : Hs q P a i →+ Hs q P b i := by
  subst h; exact AddMonoidHom.id _
end GysinPf
end LateralTheory.CohomologicalPurity


