-- Prove2me | solution 1 for EquivariantHomogeneous.semidirect_h_function
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:37:52.956052+00:00
-- url     : https://prove2.me/submissions/43df5521-fa6b-47e0-8f8e-70a67703a43c

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
    (hNH : N ⊓ H = ⊥) (hNHG : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, g = n * h) :
    (∃ s : CosetSection H, ∀ x, s.toFun x ∈ N) ∧
    ∀ s : CosetSection H, (∀ x, s.toFun x ∈ N) →
      (∀ n ∈ N, s.toFun (QuotientGroup.mk n) = n) ∧
      (∀ n ∈ N, ∀ x : G ⧸ H, s.toFun (n • x) = n * s.toFun x) ∧
      (∀ (x : G ⧸ H) (g : G), hfun s x g = hElem s g) ∧
      (∀ n ∈ N, hElem s n = 1) := by
  classical
  have unique {a b : G} (ha : a ∈ N) (hb : b ∈ N)
      (eq : (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b) : a = b := by
    have hh : a⁻¹ * b ∈ H := QuotientGroup.eq.mp eq
    have hi : a⁻¹ * b ∈ N ⊓ H := ⟨N.mul_mem (N.inv_mem ha) hb, hh⟩
    rw [hNH] at hi
    have h1 : a⁻¹ * b = 1 := hi
    exact inv_mul_eq_one.mp h1
  have existsN (x : G ⧸ H) : ∃ n ∈ N, (QuotientGroup.mk n : G ⧸ H) = x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n,hn,h,hh,rfl⟩ := hNHG g
    exact ⟨n,hn,(QuotientGroup.mk_mul_of_mem n hh).symm⟩
  choose f hf hm using existsN
  refine ⟨⟨⟨f,hm,unique (hf _) N.one_mem (hm _)⟩,hf⟩,?_⟩
  intro s hs
  have rep {n : G} (hn : n ∈ N) : s.toFun (QuotientGroup.mk n) = n :=
    unique (hs _) hn (s.mk_toFun _)
  have act (g : G) (x : G ⧸ H) :
      (QuotientGroup.mk (g * s.toFun x) : G ⧸ H) = g • x := by
    change g • (QuotientGroup.mk (s.toFun x) : G ⧸ H) = _
    rw [s.mk_toFun]
  have coc (x : G ⧸ H) (n h : G) (hn : n ∈ N) (hh : h ∈ H) :
      (hfun s x (n*h) : G) = h := by
    let v := n * (h * s.toFun x * h⁻¹)
    have hv : v ∈ N := N.mul_mem hn ((inferInstance : N.Normal).conj_mem _ (hs x) _)
    have dec : v * h = n * h * s.toFun x := by dsimp [v]; group
    have hr : s.toFun ((n*h) • x) = v := by
      apply unique (hs _) hv
      rw [s.mk_toFun, ← act, ← dec, QuotientGroup.mk_mul_of_mem v hh]
    change (s.toFun ((n*h) • x))⁻¹ * (n*h) * s.toFun x = h
    rw [hr]
    calc
      _ = v⁻¹ * (n * h * s.toFun x) := by group
      _ = h := by rw [← dec, inv_mul_cancel_left]
  refine ⟨fun n hn => rep hn, ?_, ?_, ?_⟩
  · intro n hn x
    apply unique (hs _) (N.mul_mem hn (hs x))
    rw [s.mk_toFun, act]
  · intro x g
    obtain ⟨n,hn,h,hh,rfl⟩ := hNHG g
    apply Subtype.ext
    exact (coc x n h hn hh).trans (coc (QuotientGroup.mk 1) n h hn hh).symm
  · intro n hn
    apply Subtype.ext
    change (hfun s (QuotientGroup.mk 1) n : G) = 1
    simpa only [mul_one] using coc (QuotientGroup.mk 1) n 1 hn H.one_mem

end EquivariantHomogeneous
