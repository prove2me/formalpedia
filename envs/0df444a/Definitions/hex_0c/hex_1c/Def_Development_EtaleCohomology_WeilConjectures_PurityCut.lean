-- Prove2me | Definitions.hex_0c.hex_1c.Def_Development_EtaleCohomology_WeilConjectures_PurityCut
-- name    : Development_EtaleCohomology_WeilConjectures_PurityCut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:24:29.77199+00:00
-- url     : https://prove2.me/theorems/0c1c7534-fc82-5951-940a-7fe0e62b30dc
-- title:
--   Purity Cut
-- statement:
--   Definitions and structural lemmas for Purity Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/PurityCut.lean

import Definitions.hex_9b.hex_ab.Def_Development_EtaleCohomology_WeilConjectures_GysinSeqCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
namespace LateralTheory.EWeil.Gys.PurityCut
open LateralTheory.EWeil.Gys
abbrev pullE {l r : ℕ} {P' P : SPair l r} (f : P'.Hom P) (q : ℕ) (i n : ℤ) :
    HZ q i (initial.to P.Z) n →+ HZ q i (initial.to P'.Z) n :=
  pullZ q i (j := initial.to P.Z) (j' := initial.to P'.Z) f.fZ (𝟙 _) (initial.hom_ext _ _) n
def EmptyVan : Prop := ∀ (q : ℕ) (n i : ℤ), Subsingleton (Ht q (sch.obj (⊥_ Scheme.{0})) n i)
def LocB : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (P : SPair l r) (c : ℕ) (i n : ℤ), n ≠ 0 →
  ∀ x : HZ (l ^ c) i (initial.to P.Z) n, ∃ (P' : SPair l r) (f : P'.Hom P), Function.Surjective f.fX ∧
    pullE f (l ^ c) i n x = 0
def Compare : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (r : ℕ),
  ∃ θ : ∀ (P : SPair l r) (c : ℕ) (i a b : ℤ), a + 2 * r = b →
      (HZ (l ^ c) i (initial.to P.Z) a ≃+ HZ (l ^ c) (i + r) P.j b),
    (∀ (P' P : SPair l r) (f : P'.Hom P) (c : ℕ) (i a b : ℤ) h x,
      θ P' c i a b h (pullE f (l ^ c) i a x) =
        pullZ _ _ f.fX f.fU f.sqU _ (θ P c i a b h x)) ∧
    ∀ (P : SPair l r) (c : ℕ) (i a b : ℤ) h x,
      θ P c i a b h (redZ (l ^ (c + 1)) (l ^ c) i (initial.to P.Z) a x) = redZ _ _ _ P.j _ (θ P (c + 1) i a b h x)
end LateralTheory.EWeil.Gys.PurityCut


