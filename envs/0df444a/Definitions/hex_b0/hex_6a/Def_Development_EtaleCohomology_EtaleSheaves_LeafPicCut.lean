-- Prove2me | Definitions.hex_b0.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafPicCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafPicCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:20:56.3152+00:00
-- url     : https://prove2.me/theorems/b06a470a-6bbc-5080-a3f6-c35f41e899ed
-- title:
--   Leaf Pic Cut
-- statement:
--   Definitions and structural lemmas for Leaf Pic Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPicCut.lean

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open nonZeroDivisors
namespace LateralTheory.E.LeafPicCut
def sel (B : Type) [CommRing B] [IsDomain B] (q : ℕ) : Subgroup (FractionRing B)ˣ :=
  (powMonoidHom q : (FractionalIdeal B⁰ (FractionRing B))ˣ →* _).range.comap (toPrincipalIdeal B (FractionRing B))
abbrev selPow (B : Type) [CommRing B] [IsDomain B] (q : ℕ) : Subgroup (sel B q) :=
  (powMonoidHom q : (FractionRing B)ˣ →* (FractionRing B)ˣ).range.subgroupOf (sel B q)
abbrev selQ (B : Type) [CommRing B] [IsDomain B] (q : ℕ) : Type := sel B q ⧸ selPow B q
def LeafTorsPrime : Prop := ∀ (G : Type) [CommGroup G] (q : ℕ), q ≠ 0 →
  (∀ p : ℕ, p.Prime → p ∣ q → Finite {x : G // x ^ p = 1}) → Finite {x : G // x ^ q = 1}
def LeafSelPic : Prop := ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (q : ℕ) [NeZero q],
  Finite (selQ B q) → Finite {c : ClassGroup B // c ^ q = 1}
def LeafBound : Prop := ∀ (q : ℕ) [NeZero q] (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B]
  [Algebra k B] [Algebra.FiniteType k B], ∃ V : Submodule k (FractionRing B), FiniteDimensional k V ∧
  ∀ f ∈ sel B q, ∃ g ∈ sel B q, (g : FractionRing B) ∈ V ∧ ∃ u : (FractionRing B)ˣ, f = g * u ^ q
def LeafRigid : Prop := LateralTheory.E.E4.Hyps → ∀ (q : ℕ) [NeZero q], q.Prime → ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B]
  [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B], IsUnit (q : k) →
  ∀ V : Submodule k (FractionRing B), FiniteDimensional k V →
  Set.Finite ((QuotientGroup.mk : sel B q → selQ B q) '' {f | ((f : (FractionRing B)ˣ) : FractionRing B) ∈ V})
end LateralTheory.E.LeafPicCut


