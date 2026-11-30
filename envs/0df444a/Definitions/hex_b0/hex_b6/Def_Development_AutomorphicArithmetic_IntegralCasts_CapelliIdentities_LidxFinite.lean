-- Prove2me | Definitions.hex_b0.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:00:18.364732+00:00
-- url     : https://prove2.me/theorems/b0b6d530-5604-5a53-9e0a-873794e5480f
-- title:
--   Lidx Finite
-- statement:
--   Definitions and structural lemmas for Lidx Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LidxFinite.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
private theorem UpperTheory.Reformulated.B.Yzb2.aux1.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) {x y : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → x + y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by
  rintro R _ W _ _ S L x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
  refine ⟨s * t, S.mul_mem hs ht, ?_⟩
  have e : (s * t) • (x + y) = t • (s • x) + s • (t • y) := by
    simp only [smul_add, smul_smul, mul_comm]
  rw [e]
  exact L.add_mem (L.smul_mem _ hx) (L.smul_mem _ hy)
#print axioms UpperTheory.Reformulated.B.Yzb2.aux1

private theorem UpperTheory.Reformulated.B.Yzb2.aux2.{u_1, u_2} :
    ∀ {R : Type u_1} [inst : CommRing R] {W : Type u_2} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W), ∃ s ∈ S, s • (0 : W) ∈ L := by
  intro R _ W _ _ S L
  exact ⟨1, S.one_mem, by simp⟩
#print axioms UpperTheory.Reformulated.B.Yzb2.aux2

private theorem UpperTheory.Reformulated.B.Yzb2.aux3.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) (r : R) {x : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → r • x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by
  rintro R _ W _ _ S L r x ⟨s, hs, hx⟩
  refine ⟨s, hs, ?_⟩
  rw [smul_comm]
  exact L.smul_mem _ hx
#print axioms UpperTheory.Reformulated.B.Yzb2.aux3

noncomputable def UpperTheory.Reformulated.B.Yzb2.locS.{u_1, u_4} :
    {R : Type u_1} →
      [inst : CommRing R] →
        {W : Type u_4} →
          [inst_1 : AddCommGroup W] → [inst_2 : _root_.Module R W] → Submonoid R → Submodule R W → Submodule R W :=
    fun {R : Type u_1} [inst : CommRing R] {W : Type u_4} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
        (S : Submonoid R) (L : Submodule R W) ↦
      { carrier := {x : W | ∃ s ∈ S, s • x ∈ L}, add_mem' := @UpperTheory.Reformulated.B.Yzb2.aux1 R inst W inst_1 inst_2 S L,
        zero_mem' := UpperTheory.Reformulated.B.Yzb2.aux2 S L, smul_mem' := UpperTheory.Reformulated.B.Yzb2.aux3 S L : Submodule R W }
noncomputable def UpperTheory.Reformulated.B.Yzb2.localization₂.{u_1, u_4} :
    {R : Type u_1} →
      [inst : CommRing R] →
        {W : Type u_4} →
          [inst_1 : AddCommGroup W] →
            [inst_2 : _root_.Module R W] → (p : Ideal R) → [p.IsPrime] → Submodule R W → Submodule R W :=
    fun {R : Type u_1} [CommRing R] {W : Type u_4} [AddCommGroup W] [_root_.Module R W] (p : Ideal R) [p.IsPrime]
        (L : Submodule R W) ↦
      UpperTheory.Reformulated.B.Yzb2.locS p.primeCompl L
noncomputable def UpperTheory.Reformulated.B.Yzb2.locLen.{u_1, u_3} :
    {R : Type u_1} →
      {V : Type u_3} →
        [inst : CommRing R] →
          [inst_1 : AddCommGroup V] →
            [inst_2 : _root_.Module R V] → (p : Ideal R) → [p.IsPrime] → Submodule R V → Submodule R V → ℕ :=
    fun {R : Type u_1} {V : Type u_3} [CommRing R] [AddCommGroup V] [_root_.Module R V] (p : Ideal R) [p.IsPrime]
        (A B : Submodule R V) ↦
      (Module.length R
          (↥(UpperTheory.Reformulated.B.Yzb2.localization₂ p A) ⧸
            Submodule.comap (UpperTheory.Reformulated.B.Yzb2.localization₂ p A).subtype (UpperTheory.Reformulated.B.Yzb2.localization₂ p B))).toNat
noncomputable def UpperTheory.Reformulated.B.Yzb2.lidx.{u_1, u_3} :
    {R : Type u_1} →
      {V : Type u_3} →
        [inst : CommRing R] →
          [inst_1 : AddCommGroup V] →
            [inst_2 : _root_.Module R V] → (p : Ideal R) → [p.IsPrime] → Submodule R V → Submodule R V → ℤ :=
    fun {R : Type u_1} {V : Type u_3} [CommRing R] [AddCommGroup V] [_root_.Module R V] (p : Ideal R) [p.IsPrime]
        (A B : Submodule R V) ↦
      (↑(UpperTheory.Reformulated.B.Yzb2.locLen p A (A ⊓ B)) : ℤ) - (↑(UpperTheory.Reformulated.B.Yzb2.locLen p B (A ⊓ B)) : ℤ)


