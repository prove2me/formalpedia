-- Prove2me | Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
-- name    : Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:33:09.743112+00:00
-- url     : https://prove2.me/theorems/f3c2161a-5bf9-54a5-b4d4-cb00c55fb7a1
-- title:
--   Pro Iso At
-- statement:
--   Definitions and structural lemmas for Pro Iso At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/ProIsoAt.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar
structure ProIso (O : Type) [CommRing O] {L L' : Type} [AddCommGroup L] [Module O L] [AddCommGroup L']
    [Module O L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L') where

  a : ℕ → (L →ₗ[O] L')
  inj : ∀ n, 0 < n → ∀ x, (∃ y, a n x = n • y) ↔ ∃ y, x = n • y
  surj : ∀ n, 0 < n → ∀ y, ∃ x e, y = a n x + n • e
  isom : ∀ n : ℕ, 0 < n → ∀ x y, (n : ℤ) ∣ B' (a n x) (a n y) - B x y
  compat : ∀ n m, 0 < n → 0 < m → ∀ x, ∃ e, a (n * m) x = a n x + n • e
structure ProIsoAt (p : ℕ) (O : Type) [CommRing O] {L L' : Type} [AddCommGroup L] [Module O L]
    [AddCommGroup L'] [Module O L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L') where

  a : ℕ → (L →ₗ[O] L')
  inj : ∀ k x, (∃ y, a k x = p ^ k • y) ↔ ∃ y, x = p ^ k • y
  surj : ∀ k y, ∃ x e, y = a k x + p ^ k • e
  isom : ∀ k x y, ((p : ℤ) ^ k) ∣ B' (a k x) (a k y) - B x y
  compat : ∀ k x, ∃ e, a (k + 1) x = a k x + p ^ k • e
variable {O : Type} [CommRing O] {L L' L'' : Type} [AddCommGroup L] [Module O L] [AddCommGroup L']
  [Module O L'] [AddCommGroup L''] [Module O L''] {B : LinearMap.BilinForm ℤ L}
  {B' : LinearMap.BilinForm ℤ L'} {B'' : LinearMap.BilinForm ℤ L''}
def ProIso.ofEquiv (e : L ≃ₗ[O] L') (h : ∀ x y, B' (e x) (e y) = B x y) : ProIso O B B' where
  a _ := e.toLinearMap
  inj n _ x := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      simpa [map_nsmul] using hy
    · rintro ⟨y, rfl⟩
      exact ⟨e y, by simp [map_nsmul]⟩
  surj n _ y := ⟨e.symm y, 0, by simp⟩
  isom n _ x y := by simp [h]
  compat n m _ _ x := ⟨0, by simp⟩
def ProIso.trans (f : ProIso O B B') (g : ProIso O B' B'') : ProIso O B B'' where
  a n := (g.a n).comp (f.a n)
  inj n hn x := by
    rw [← f.inj n hn, ← g.inj n hn]
    rfl
  surj n hn z := by
    obtain ⟨y, e, rfl⟩ := g.surj n hn z
    obtain ⟨x, e', rfl⟩ := f.surj n hn y
    exact ⟨x, g.a n e' + e, by simp [map_nsmul, add_assoc]⟩
  isom n hn x y := by
    have := dvd_add (g.isom n hn (f.a n x) (f.a n y)) (f.isom n hn x y)
    simpa using this
  compat n m hn hm x := by
    obtain ⟨e, he⟩ := f.compat n m hn hm x
    obtain ⟨e', he'⟩ := g.compat n m hn hm (f.a (n * m) x)
    refine ⟨g.a n e + e', ?_⟩
    simp only [LinearMap.comp_apply]
    rw [he', he]
    simp [map_nsmul, add_assoc]
def ProIso.IsInv (f : ProIso O B B') (g : ProIso O B' B) : Prop :=
  (∀ n, 0 < n → ∀ x, ∃ e, g.a n (f.a n x) = x + n • e) ∧ ∀ n, 0 < n → ∀ y, ∃ e, f.a n (g.a n y) = y + n • e
end GlobalTheory.CompanionTheory.Ar


