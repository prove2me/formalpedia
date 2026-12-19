-- Prove2me | solution 1 for PrimeGaps.screen
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:50:36.127688+00:00
-- url     : https://prove2.me/submissions/8b3f5cff-6fe3-4e5d-b451-dd36409b6c18

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics

set_option autoImplicit false
section
/-! Congruence construction. Each new exclusion refines an arithmetic
progression by a fresh prime. Bézout's identity supplies the refinement.
No primality-distribution hypothesis is used in this file. -/
namespace PrimeGaps
open Finset



private theorem proper_factor {x : ℤ} {p : ℕ} (h : 1 < p) (hlt : (p : ℤ) < x)
    (hd : (p : ℤ) ∣ x) : ¬ ZPrime x := by
  rintro ⟨_,hx⟩
  have hdiv : p ∣ x.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [show (x.toNat : ℤ) = x by omega]
    exact hd
  rcases (Nat.dvd_prime hx).mp hdiv with e|e <;> omega

private theorem res_eq_iff {p : ℕ} (hp : 0 < p) (x y : ℤ) :
    res p x = res p y ↔ (p : ℤ) ∣ x-y := by
  have h1 := Int.emod_nonneg x (by omega : (p:ℤ) ≠ 0)
  have h2 := Int.emod_nonneg y (by omega : (p:ℤ) ≠ 0)
  have hh : x % (p:ℤ) = y % (p:ℤ) ↔ (p:ℤ) ∣ x-y := by
    rw [eq_comm]; exact Int.modEq_iff_dvd
  rw [← hh]
  unfold res
  omega

private theorem res_of_lt {p r : ℕ} (hr : r < p) : res p (r : ℤ) = r := by
  unfold res
  rw [← Int.natCast_emod, Nat.mod_eq_of_lt hr, Int.toNat_natCast]

/-- Solve p | q*z + d, for coprime p and q. -/
private theorem solve_linear {p q : ℕ} (h : p.Coprime q) (d : ℤ) :
    ∃ z : ℤ, (p : ℤ) ∣ (q : ℤ) * z + d := by
  have he := Nat.gcd_eq_gcd_ab p q
  rw [show p.gcd q = 1 from h, Int.natCast_one] at he
  refine ⟨-(p.gcdB q)*d, p.gcdA q*d, ?_⟩
  linear_combination d * he



private theorem clear_start {s : Finset ℤ} (ha : Admissible s) : Clear s 1 0 := by
  intro p hp
  obtain ⟨r, hr, hm⟩ := ha p hp
  refine ⟨-(r:ℤ),fun h hh hd => hm h hh ?_⟩
  rw [← res_of_lt hr, res_eq_iff hp.pos]
  convert hd using 1
  ring

private theorem clear_refine {s : Finset ℤ} {q l : ℕ} {b z e : ℤ} (hc : Clear s q b)
    (hl : l.Prime) (he : e ∉ s) (hlarge : ∀ h ∈ s, (h-e).natAbs < l)
    (hz : (l:ℤ) ∣ (q:ℤ)*z + (b+e)) :
    Clear s (q*l) ((q:ℤ)*z+b) := by
  intro p hp
  by_cases eq : p = l
  · subst p
    refine ⟨0,fun h hh hd => ?_⟩
    have dd := dvd_sub hd hz
    rw [show ((q*l:ℕ):ℤ)*0 + ((q:ℤ)*z+b) + h - ((q:ℤ)*z+(b+e)) = h-e by ring] at dd
    have dd' := Int.natAbs_dvd_natAbs.mpr dd
    rw [Int.natAbs_natCast] at dd'
    have hne : h ≠ e := fun hu => he (hu ▸ hh)
    exact not_le_of_gt (hlarge h hh) (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) dd')
  · obtain ⟨t,ht⟩ := hc p hp
    have hco : p.Coprime l := hp.coprime_iff_not_dvd.mpr (by
      intro hd
      exact eq ((Nat.dvd_prime hl).mp hd |>.resolve_left hp.ne_one))
    obtain ⟨w,hw⟩ := solve_linear hco (z-t)
    refine ⟨w,fun h hh hd => ht h hh ?_⟩
    have dd := dvd_sub hd (dvd_mul_of_dvd_right hw (q:ℤ))
    rw [show ((q*l:ℕ):ℤ)*w + ((q:ℤ)*z+b)+h -
        (q:ℤ)*((l:ℤ)*w+(z-t)) = (q:ℤ)*t+b+h by push_cast; ring] at dd
    exact dd

/-- All forbidden offsets have a fixed proper divisor for large translations. -/
theorem screen {s : Finset ℤ} (ha : Admissible s) (F : Finset ℤ)
    (disj : ∀ e ∈ F, e ∉ s) :
    ∃ (q : ℕ) (b L : ℤ), 0 < q ∧ Clear s q b ∧
      ∀ t : ℤ, L ≤ (q:ℤ)*t+b → ∀ e ∈ F, ¬ ZPrime ((q:ℤ)*t+b+e) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1,0,0,by decide,clear_start ha,by simp⟩
  | @insert e F _ ih =>
    obtain ⟨q,b,L,hq,hc,hold⟩ := ih (fun f hf => disj f (mem_insert_of_mem hf))
    obtain ⟨l,hbig,hl⟩ := Nat.exists_infinite_primes (q + s.sup (fun h => (h-e).natAbs) + 1)
    have hco : l.Coprime q := hl.coprime_iff_not_dvd.mpr (by
      intro h
      have := Nat.le_of_dvd hq h
      omega)
    obtain ⟨z,hz⟩ := solve_linear hco (b+e)
    have hlarge (h : ℤ) (hh : h ∈ s) : (h-e).natAbs < l := by
      have := le_sup (f := fun h : ℤ => (h-e).natAbs) hh
      change (h-e).natAbs ≤ s.sup (fun u => (u-e).natAbs) at this
      omega
    refine ⟨q*l,(q:ℤ)*z+b,max L ((l:ℤ)-e+1),Nat.mul_pos hq hl.pos,
      clear_refine hc hl (disj e (mem_insert_self _ _)) hlarge hz, ?_⟩
    intro w hw f hf
    rcases mem_insert.mp hf with rfl | hf
    · apply proper_factor hl.one_lt (by omega)
      have hd := dvd_add (dvd_mul_of_dvd_left
        (show (l:ℤ) ∣ ((q*l:ℕ):ℤ) by rw [Int.natCast_mul]; exact dvd_mul_left _ _) w) hz
      simpa only [add_assoc] using hd
    · rw [show ((q*l:ℕ):ℤ)*w + ((q:ℤ)*z+b) = (q:ℤ)*((l:ℤ)*w+z)+b by push_cast; ring] at hw ⊢
      exact hold _ (by omega) f hf
end PrimeGaps
end

theorem solution : ∀ {s : Finset ℤ},
  PrimeGaps.Admissible s →
    ∀ (F : Finset ℤ),
      (∀ e ∈ F, e ∉ s) →
        ∃ q b L, 0 < q ∧ PrimeGaps.Clear s q b ∧ ∀ (t : ℤ), L ≤ ↑q * t + b → ∀ e ∈ F, ¬PrimeGaps.ZPrime (↑q * t + b + e) := @PrimeGaps.screen
