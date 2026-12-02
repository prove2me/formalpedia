-- Prove2me | solution 1 for ErdosStraus242.block_certificate_progression
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T13:02:33.740307+00:00
-- url     : https://prove2.me/submissions/884b4b67-798a-4c83-9499-0a84d20664ba

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
import Theorems.hex_4d.hex_43.Thm_ErdosStraus242_one_congruence_layer_certificate

theorem solution (p x r s : ℕ) (hr : 2<r) (hp : r<p) (hx : 0<x)
    (hl : p+r=4*x) (hc : r.Coprime (p*x)) (hs : s ∣ x^2)
    (ht : r ∣ x+s ∨ r ∣ p*x+s) (t : ℕ) :
    let X := x*(1+r*t)
    let N := p+4*x*r*t
    ErdosStraus242.IsErdosStraus N := by
  dsimp only
  let X := x*(1+r*t)
  let N := p+4*x*r*t
  have hn : r<N := by dsimp [N];omega
  have hX : 0<X := Nat.mul_pos hx (by omega)
  have hlift : N+r=4*X := by dsimp [N,X]; nlinarith only [hl]
  have sameX : X ≡ x [MOD r] := by
    dsimp [X]; unfold Nat.ModEq; rw [show x*(1+r*t)=x+(x*t)*r by ring,Nat.add_mul_mod_self_right]
  have sameN : N ≡ p [MOD r] := by
    dsimp [N];unfold Nat.ModEq
    rw [show 4*x*r*t=(4*x*t)*r by ring,Nat.add_mul_mod_self_right]
  have sameB := sameN.mul sameX
  have hC : r.Coprime (N*X) := by
    change r.gcd (N*X)=1
    rw [Nat.gcd_comm,sameB.gcd_eq,Nat.gcd_comm]
    exact hc
  obtain ⟨v,hv⟩ := hs
  let w := v*(1+r*t)^2
  have hsw : s*w=X^2 := by dsimp [X,w]; rw [mul_pow,hv];ring
  rcases ht with h|h
  · have hd := ((sameX.add_right s).dvd_iff (dvd_refl r)).2 h
    apply ErdosStraus242.one_congruence_layer_certificate N X r (N*s) (N*w) hr hn hX hlift hC
    · rw [mul_pow,←hsw];ring
    · rw [←Nat.mul_add];exact dvd_mul_of_dvd_right hd N
  · apply ErdosStraus242.one_congruence_layer_certificate N X r s (N^2*w) hr hn hX hlift hC
    · rw [mul_pow,←hsw];ring
    · exact ((sameB.add_right s).dvd_iff (dvd_refl r)).2 h
