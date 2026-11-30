-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.coverF_m5F9s0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:42:13.200502+00:00
-- url     : https://prove2.me/submissions/42bb388f-7aa5-4639-b4c8-e0156a9f9783

import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_53.hex_12.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound_gen
import Definitions.hex_7e.hex_85.Def_PinwheelDensity_ExactRange_Cert_m5F9s0


section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.FS

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover

/-- The predicate certified by mixed trees: if the density vector satisfies the half-maximum bound
`∑ d ≤ B + d₁/2`, then the periods are schedulable. -/
def SF (Bn Bd : ℕ) (r : List ℚ) : Prop :=
  (r.map fun x => 1 / x).sum ≤ (Bn : ℚ) / Bd + (r.map fun x => 1 / x).headD 0 / 2 →
    RatSchedulable r

/-- The density domain used for a hole `H`: bound `B + h/2` with `h` the first upper bound of `H`. -/
def dom2 (n Bn Bd : ℕ) (H : Region) : Dom :=
  ⟨n, Nat.add (Nat.mul (Nat.mul 2 Bn) (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.den)
      (Nat.mul Bd (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.num),
    Nat.mul (Nat.mul 2 Bd) (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.den, false⟩

/-- Every hole is certified by a tree under its own density domain. -/
noncomputable def holesOK (n Bn Bd : ℕ) (bt : BT) (hs : List (Region × CTree)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p _ ih => checkTree (dom2 n Bn Bd p.1) bt [] p.2 p.1 && ih) hs

theorem map_recip_recip (d : List ℚ) : ((d.map fun x => 1 / x).map fun x => 1 / x) = d := by
  simp [List.map_map]

theorem holesOK_mem (n Bn Bd : ℕ) (bt : BT) (hs : List (Region × CTree))
    (h : holesOK n Bn Bd bt hs = true) :
    ∀ p ∈ hs, checkTree (dom2 n Bn Bd p.1) bt [] p.2 p.1 = true := by
  induction hs with
  | nil => intro p hp; simp at hp
  | cons q t ih =>
    have h' : (checkTree (dom2 n Bn Bd q.1) bt [] q.2 q.1 && holesOK n Bn Bd bt t) = true := h
    simp only [Bool.and_eq_true] at h'
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h'.1
    · exact ih h'.2 p hp

theorem dom2_mem (n Bn Bd : ℕ) (hBd : 0 < Bd) (H : Region) (d : List ℚ)
    (hm : Dom.Mem ⟨n, Bn, Bd, true⟩ d) (hr : InRegion H d)
    (hh : d.sum ≤ (Bn : ℚ) / Bd + d.headD 0 / 2) : (dom2 n Bn Bd H).Mem d := by
  obtain ⟨hl, hs, hpos, _⟩ := hm
  refine ⟨hl, hs, hpos, ?_⟩
  simp only [dom2, Bool.false_eq_true, if_false]
  cases H with
  | nil =>
    have := hr.length_eq
    simp at this
    have hd : d = [] := List.length_eq_zero_iff.1 this.symm
    subst hd
    simp only [List.sum_nil]
    positivity
  | cons p H' =>
    cases d with
    | nil => exact absurd hr.length_eq (by simp)
    | cons x d' =>
      have hp := (List.forall₂_cons.1 hr).1.2
      have hx : 0 < x := hpos x (by simp)
      simp only [List.headD_cons] at hh ⊢
      set u := p.2 with hu
      unfold QB.Up at hp
      have hxu : x ≤ (u.num : ℚ) / u.den := by
        split_ifs at hp with hs'
        · exact hp.le
        · exact hp
      have hden : 0 < u.den := by
        rcases Nat.eq_zero_or_pos u.den with h0 | h0
        · rw [h0] at hxu; simp at hxu; linarith
        · exact h0
      have hdenQ : (0 : ℚ) < u.den := by exact_mod_cast hden
      have hBdQ : (0 : ℚ) < Bd := by exact_mod_cast hBd
      have e : ((Nat.add (Nat.mul (Nat.mul 2 Bn) u.den) (Nat.mul Bd u.num) : ℕ) : ℚ) /
          ((Nat.mul (Nat.mul 2 Bd) u.den : ℕ) : ℚ) = (Bn : ℚ) / Bd + ((u.num : ℚ) / u.den) / 2 := by
        simp only [Nat.add_eq, Nat.mul_eq]
        push_cast
        field_simp
      rw [e]
      linarith

/-- Holes certified under their density domains are `SF`-covered in the potential domain. -/
theorem holes_cov (n Bn Bd : ℕ) (hBd : 0 < Bd) (bt : BT) (hbt : btOK bt = true)
    (hs : List (Region × CTree)) (h : holesOK n Bn Bd bt hs = true) :
    ∀ H ∈ hs.map Prod.fst, Covered (SF Bn Bd) ⟨n, Bn, Bd, true⟩ H := by
  intro H hH
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hH
  have hc := chunk_sound _ bt hbt [] (by simp) p.2 p.1 (holesOK_mem n Bn Bd bt hs h p hp)
  intro d hm hr hh
  rw [map_recip_recip] at hh
  exact hc d (dom2_mem n Bn Bd hBd p.1 d hm hr hh) hr

end PinwheelDensity.ExactRange.Cover.FS
end


set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5F9s0 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5F9s0 = true := by decide +kernel

namespace PinwheelDensity.ExactRange.Cover.FS

def holesm5F9s0 : List (Region × CTree) :=
  []

end PinwheelDensity.ExactRange.Cover.FS

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) + (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r)
    ⟨9, 13, 15, true⟩
    [(⟨0, 1, true⟩, ⟨1, 10, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] := by
  have hbt : btOK certM5F9s0 = true := certOK_m5F9s0
  exact chunk_sound_gen (FS.SF 13 15) (fun r h _ => h) _ certM5F9s0 hbt (FS.holesm5F9s0.map Prod.fst)
    (FS.holes_cov 9 13 15 (by norm_num) certM5F9s0 hbt FS.holesm5F9s0 (by decide +kernel))
    (.box 0)
    _ (by decide +kernel)
