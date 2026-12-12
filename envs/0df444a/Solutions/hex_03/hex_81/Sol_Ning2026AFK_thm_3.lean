-- Prove2me | solution 1 for Ning2026AFK.thm_3
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T04:54:25.937948+00:00
-- url     : https://prove2.me/submissions/c4e86339-cd55-483d-9322-16502a9b2010

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 25600000
set_option linter.unusedSimpArgs false

open Ning2026AFK

namespace Ning2026AFK

/-! Component (ii) of Ning2026AFK.thm_3: for every `t ≥ 1` there is a simple
graph on `Fin (471 * t + 1)` vertices with `2356 * t` edges and no nontrivial
6-divisible subgraph.

Construction (paper, Section 4, component (ii)): terminals are
`Fin (15 * t + 1)` (15 per copy plus a shared apex `w`); each of the
`76 * t` occurrences of the zero-sumfree sequence `seqS` (concatenated over
`t` disjoint blocks) is realised by a gadget on 6 new vertices forming a
path, with 26 terminal edges (residues at terminals given by `seqS`, padding
to reach degree 6 at every gadget vertex) and 5 path edges: 31 edges per
gadget, `76 * 31 * t = 2356 * t` edges, `15 * t + 1 + 6 * 76 * t = 471 * t + 1`
vertices. Every gadget vertex has degree exactly 6, so a 6-divisible edge
set containing one gadget edge contains the whole gadget (propagation along
the path); counting at terminals then gives a zero-sum subsequence of
`seqS`, impossible. -/

/-- One block `W = z f³ ∏ eⱼ² (eⱼ+f)³` of `seqS`: the four coordinate
equations mod 6 force the `u`-row pattern to be one of five, and the empty
pattern forces all block counts to vanish. -/
private lemma blockLemma (nz nf a1 a2 a3 b1 b2 b3 r x y : ℕ)
    (hnz : nz ≤ 1) (hnf : nf ≤ 3)
    (ha1 : a1 ≤ 2) (ha2 : a2 ≤ 2) (ha3 : a3 ≤ 2)
    (hb1 : b1 ≤ 3) (hb2 : b2 ≤ 3) (hb3 : b3 ≤ 3)
    (hr : r ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (e0 : (nz + a1 + b1 + 5 * x) % 6 = 0)
    (e1 : (nz + a2 + b2 + x + 5 * y) % 6 = 0)
    (e2 : (nz + a3 + b3 + y) % 6 = 0)
    (e3 : (4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y) % 6 = 0) :
    ((r = 0 ∧ x = 0 ∧ y = 0) ∨ (r = 1 ∧ x = 0 ∧ y = 0) ∨
      (r = 0 ∧ x = 1 ∧ y = 0) ∨ (r = 0 ∧ x = 0 ∧ y = 1) ∨
      (r = 1 ∧ x = 1 ∧ y = 1)) ∧
    (r = 0 ∧ x = 0 ∧ y = 0 → nz = 0 ∧ nf = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧
      b1 = 0 ∧ b2 = 0 ∧ b3 = 0) := by
  have e0' : nz + a1 + b1 + 5 * x = 0 ∨ nz + a1 + b1 + 5 * x = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e0
    clear e0 e1 e2 e3
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  have e1' : nz + a2 + b2 + x + 5 * y = 0 ∨ nz + a2 + b2 + x + 5 * y = 6 ∨
      nz + a2 + b2 + x + 5 * y = 12 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e1
    clear e0 e1 e2 e3
    have hk2 : k ≤ 2 := by omega
    interval_cases k <;> omega
  have e2' : nz + a3 + b3 + y = 0 ∨ nz + a3 + b3 + y = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e2
    clear e0 e1 e2 e3
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  have e3' : 4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 0 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 6 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 12 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 18 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 24 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 30 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e3
    clear e0 e1 e2 e3
    have hk5 : k ≤ 5 := by omega
    interval_cases k <;> omega
  clear e0 e1 e2 e3
  interval_cases r <;> interval_cases x <;> interval_cases y <;>
    rcases e0' with h0 | h0 <;> rcases e1' with h1 | h1 | h1 <;>
    rcases e2' with h2 | h2 <;>
    rcases e3' with h3 | h3 | h3 | h3 | h3 | h3 <;> omega

/-- Global case analysis on the eleven `u`-row indicators and the two
`F`-row counts: the three block patterns together with the three remaining
coordinate equations force every indicator to vanish. -/
private lemma globalLemma (r x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 F1 F2 : ℕ)
    (hr : r ≤ 1) (h66 : x66 ≤ 1) (h67 : x67 ≤ 1) (h68 : x68 ≤ 1) (h69 : x69 ≤ 1)
    (h70 : x70 ≤ 1) (h71 : x71 ≤ 1) (h72 : x72 ≤ 1) (h73 : x73 ≤ 1) (h74 : x74 ≤ 1)
    (h75 : x75 ≤ 1) (hF1 : F1 ≤ 4) (hF2 : F2 ≤ 4)
    (pat1 : (r = 0 ∧ x66 = 0 ∧ x67 = 0) ∨ (r = 1 ∧ x66 = 0 ∧ x67 = 0) ∨
      (r = 0 ∧ x66 = 1 ∧ x67 = 0) ∨ (r = 0 ∧ x66 = 0 ∧ x67 = 1) ∨
      (r = 1 ∧ x66 = 1 ∧ x67 = 1))
    (pat2 : (r = 0 ∧ x70 = 0 ∧ x71 = 0) ∨ (r = 1 ∧ x70 = 0 ∧ x71 = 0) ∨
      (r = 0 ∧ x70 = 1 ∧ x71 = 0) ∨ (r = 0 ∧ x70 = 0 ∧ x71 = 1) ∨
      (r = 1 ∧ x70 = 1 ∧ x71 = 1))
    (pat3 : (r = 0 ∧ x74 = 0 ∧ x75 = 0) ∨ (r = 1 ∧ x74 = 0 ∧ x75 = 0) ∨
      (r = 0 ∧ x74 = 1 ∧ x75 = 0) ∨ (r = 0 ∧ x74 = 0 ∧ x75 = 1) ∨
      (r = 1 ∧ x74 = 1 ∧ x75 = 1))
    (E12 : (F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69) % 6 = 0)
    (E13 : (F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73) % 6 = 0)
    (E14 : (r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75) % 6 = 0) :
    r = 0 ∧ x66 = 0 ∧ x67 = 0 ∧ x68 = 0 ∧ x69 = 0 ∧ x70 = 0 ∧ x71 = 0 ∧
      x72 = 0 ∧ x73 = 0 ∧ x74 = 0 ∧ x75 = 0 ∧ F1 = 0 ∧ F2 = 0 := by
  have E12' : F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 0 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 6 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 12 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 18 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E12
    clear E13 E14 E12
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;> omega
  have E13' : F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 0 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 6 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 12 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 18 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E13
    clear E13 E14 E12
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;> omega
  have E14' : r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 = 0 ∨
      r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E14
    clear E13 E14 E12
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  clear E12 E13 E14
  by_cases hr0 : r = 0
  · have hA : x66 + x67 ≤ 1 := by clear pat2 pat3; omega
    have hB : x70 + x71 ≤ 1 := by clear pat1 pat3; omega
    have hC : x74 + x75 ≤ 1 := by clear pat1 pat2; omega
    rcases E14' with hsum | hsum
    · clear pat1 pat2 pat3
      omega
    · rcases E12' with e | e | e | e <;> rcases E13' with f | f | f | f <;> omega
  · have hr1 : r = 1 := by omega
    have hA : x66 = x67 := by clear pat2 pat3; omega
    have hB : x70 = x71 := by clear pat1 pat3; omega
    have hC : x74 = x75 := by clear pat1 pat2; omega
    rcases E14' with hsum | hsum
    · clear pat1 pat2 pat3 E12' E13'
      omega
    · rcases E12' with e | e | e | e <;> rcases E13' with f | f | f | f <;> omega

/-- `seqS` is zero-sumfree. The fifteen coordinate equations are expanded
over the indicator variables of a putative zero-sum subset; each of the
three blocks `W₁, W₂, W₃` restricts its `u`-row pattern via `blockLemma`,
and `globalLemma` kills the remaining cases. -/
lemma seqS_zeroSumFree : ZeroSumFree seqS := by
  intro T hTne hsum
  classical
  set y : Fin 76 → ℕ := fun i => if i ∈ T then 1 else 0 with hydef
  have hyb : ∀ i, y i ≤ 1 := by
    intro i
    by_cases hi : i ∈ T <;> simp [y, hi]
  have hycard : T.card = ∑ i, y i := by
    rw [Finset.card_eq_sum_ones]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [y, hi]
    · intro i _ hi
      simp [y, hi]
  have hTpos : 1 ≤ ∑ i, y i := by
    rw [← hycard]
    exact Finset.card_pos.mpr hTne
  have hb_nf1 : y 1 + y 2 + y 3 ≤ 3 := by
    have h1 := hyb 1; have h2 := hyb 2; have h3 := hyb 3; omega
  have hb_a11 : y 4 + y 5 ≤ 2 := by
    have h1 := hyb 4; have h2 := hyb 5; omega
  have hb_b11 : y 6 + y 7 + y 8 ≤ 3 := by
    have h1 := hyb 6; have h2 := hyb 7; have h3 := hyb 8; omega
  have hb_a12 : y 9 + y 10 ≤ 2 := by
    have h1 := hyb 9; have h2 := hyb 10; omega
  have hb_b12 : y 11 + y 12 + y 13 ≤ 3 := by
    have h1 := hyb 11; have h2 := hyb 12; have h3 := hyb 13; omega
  have hb_a13 : y 14 + y 15 ≤ 2 := by
    have h1 := hyb 14; have h2 := hyb 15; omega
  have hb_b13 : y 16 + y 17 + y 18 ≤ 3 := by
    have h1 := hyb 16; have h2 := hyb 17; have h3 := hyb 18; omega
  have hb_nf2 : y 20 + y 21 + y 22 ≤ 3 := by
    have h1 := hyb 20; have h2 := hyb 21; have h3 := hyb 22; omega
  have hb_a21 : y 23 + y 24 ≤ 2 := by
    have h1 := hyb 23; have h2 := hyb 24; omega
  have hb_b21 : y 25 + y 26 + y 27 ≤ 3 := by
    have h1 := hyb 25; have h2 := hyb 26; have h3 := hyb 27; omega
  have hb_a22 : y 28 + y 29 ≤ 2 := by
    have h1 := hyb 28; have h2 := hyb 29; omega
  have hb_b22 : y 30 + y 31 + y 32 ≤ 3 := by
    have h1 := hyb 30; have h2 := hyb 31; have h3 := hyb 32; omega
  have hb_a23 : y 33 + y 34 ≤ 2 := by
    have h1 := hyb 33; have h2 := hyb 34; omega
  have hb_b23 : y 35 + y 36 + y 37 ≤ 3 := by
    have h1 := hyb 35; have h2 := hyb 36; have h3 := hyb 37; omega
  have hb_nf3 : y 39 + y 40 + y 41 ≤ 3 := by
    have h1 := hyb 39; have h2 := hyb 40; have h3 := hyb 41; omega
  have hb_a31 : y 42 + y 43 ≤ 2 := by
    have h1 := hyb 42; have h2 := hyb 43; omega
  have hb_b31 : y 44 + y 45 + y 46 ≤ 3 := by
    have h1 := hyb 44; have h2 := hyb 45; have h3 := hyb 46; omega
  have hb_a32 : y 47 + y 48 ≤ 2 := by
    have h1 := hyb 47; have h2 := hyb 48; omega
  have hb_b32 : y 49 + y 50 + y 51 ≤ 3 := by
    have h1 := hyb 49; have h2 := hyb 50; have h3 := hyb 51; omega
  have hb_a33 : y 52 + y 53 ≤ 2 := by
    have h1 := hyb 52; have h2 := hyb 53; omega
  have hb_b33 : y 54 + y 55 + y 56 ≤ 3 := by
    have h1 := hyb 54; have h2 := hyb 55; have h3 := hyb 56; omega
  have hb_F1 : y 57 + y 58 + y 59 + y 60 ≤ 4 := by
    have h1 := hyb 57; have h2 := hyb 58; have h3 := hyb 59; have h4 := hyb 60; omega
  have hb_F2 : y 61 + y 62 + y 63 + y 64 ≤ 4 := by
    have h1 := hyb 61; have h2 := hyb 62; have h3 := hyb 63; have h4 := hyb 64; omega
  have hvcast : ∀ a : ZMod 6, ((a.val : ℕ) : ZMod 6) = a := by intro a; simp
  have hnat : ∀ j : Fin 15, (∑ i, y i * (seqS i j).val) % 6 = 0 := by
    intro j
    have hj : (∑ i ∈ T, seqS i j) = 0 := by
      have hcc := congrFun hsum j
      rwa [Finset.sum_apply] at hcc
    have hcast : ((∑ i, y i * (seqS i j).val : ℕ) : ZMod 6) =
        ∑ i ∈ T, seqS i j := by
      rw [Nat.cast_sum]
      have hterm : ∀ i, ((y i * (seqS i j).val : ℕ) : ZMod 6) =
          if i ∈ T then seqS i j else 0 := by
        intro i
        by_cases hi : i ∈ T <;> simp [y, hi, hvcast]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_mem,
        Finset.univ_inter]
    have hdvd : 6 ∣ (∑ i, y i * (seqS i j).val) :=
      (ZMod.natCast_eq_zero_iff _ 6).mp (by rw [hcast]; exact hj)
    obtain ⟨k, hk⟩ := hdvd
    omega
  have v1 : ((1 : ZMod 6).val) = 1 := by decide
  have v2 : ((2 : ZMod 6).val) = 2 := by decide
  have v3 : ((3 : ZMod 6).val) = 3 := by decide
  have v4 : ((4 : ZMod 6).val) = 4 := by decide
  have v5 : ((5 : ZMod 6).val) = 5 := by decide
  have exp0 : (∑ i, y i * (seqS i 0).val) =
      y 0 + y 4 + y 5 + y 6 + y 7 + y 8 + 5 * y 66 := by
    have hzero0 : ∀ i, i ∉ ({0, 4, 5, 6, 7, 8, 66} : Finset (Fin 76)) → (seqS i 0).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 0).val) = ∑ i ∈ ({0, 4, 5, 6, 7, 8, 66} : Finset (Fin 76)), y i * (seqS i 0).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero0 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp1 : (∑ i, y i * (seqS i 1).val) =
      y 0 + y 9 + y 10 + y 11 + y 12 + y 13 + y 66 + 5 * y 67 := by
    have hzero1 : ∀ i, i ∉ ({0, 9, 10, 11, 12, 13, 66, 67} : Finset (Fin 76)) → (seqS i 1).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 1).val) = ∑ i ∈ ({0, 9, 10, 11, 12, 13, 66, 67} : Finset (Fin 76)), y i * (seqS i 1).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero1 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp2 : (∑ i, y i * (seqS i 2).val) =
      y 0 + y 14 + y 15 + y 16 + y 17 + y 18 + y 67 := by
    have hzero2 : ∀ i, i ∉ ({0, 14, 15, 16, 17, 18, 67} : Finset (Fin 76)) → (seqS i 2).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 2).val) = ∑ i ∈ ({0, 14, 15, 16, 17, 18, 67} : Finset (Fin 76)), y i * (seqS i 2).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero2 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp3 : (∑ i, y i * (seqS i 3).val) =
      4 * y 0 + y 1 + y 2 + y 3 + y 6 + y 7 + y 8 + y 11 + y 12 + y 13 +
        y 16 + y 17 + y 18 + 5 * y 65 + 5 * y 66 + 5 * y 67 := by
    have hzero3 : ∀ i, i ∉ ({0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 16, 17, 18, 65, 66, 67} : Finset (Fin 76)) → (seqS i 3).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 3).val) = ∑ i ∈ ({0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 16, 17, 18, 65, 66, 67} : Finset (Fin 76)), y i * (seqS i 3).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero3 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp4 : (∑ i, y i * (seqS i 4).val) =
      y 19 + y 23 + y 24 + y 25 + y 26 + y 27 + 5 * y 70 := by
    have hzero4 : ∀ i, i ∉ ({19, 23, 24, 25, 26, 27, 70} : Finset (Fin 76)) → (seqS i 4).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 4).val) = ∑ i ∈ ({19, 23, 24, 25, 26, 27, 70} : Finset (Fin 76)), y i * (seqS i 4).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero4 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp5 : (∑ i, y i * (seqS i 5).val) =
      y 19 + y 28 + y 29 + y 30 + y 31 + y 32 + y 70 + 5 * y 71 := by
    have hzero5 : ∀ i, i ∉ ({19, 28, 29, 30, 31, 32, 70, 71} : Finset (Fin 76)) → (seqS i 5).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 5).val) = ∑ i ∈ ({19, 28, 29, 30, 31, 32, 70, 71} : Finset (Fin 76)), y i * (seqS i 5).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero5 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp6 : (∑ i, y i * (seqS i 6).val) =
      y 19 + y 33 + y 34 + y 35 + y 36 + y 37 + y 71 := by
    have hzero6 : ∀ i, i ∉ ({19, 33, 34, 35, 36, 37, 71} : Finset (Fin 76)) → (seqS i 6).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 6).val) = ∑ i ∈ ({19, 33, 34, 35, 36, 37, 71} : Finset (Fin 76)), y i * (seqS i 6).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero6 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp7 : (∑ i, y i * (seqS i 7).val) =
      4 * y 19 + y 20 + y 21 + y 22 + y 25 + y 26 + y 27 + y 30 + y 31 + y 32 +
        y 35 + y 36 + y 37 + 5 * y 65 + 5 * y 70 + 5 * y 71 := by
    have hzero7 : ∀ i, i ∉ ({19, 20, 21, 22, 25, 26, 27, 30, 31, 32, 35, 36, 37, 65, 70, 71} : Finset (Fin 76)) → (seqS i 7).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 7).val) = ∑ i ∈ ({19, 20, 21, 22, 25, 26, 27, 30, 31, 32, 35, 36, 37, 65, 70, 71} : Finset (Fin 76)), y i * (seqS i 7).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero7 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp8 : (∑ i, y i * (seqS i 8).val) =
      y 38 + y 42 + y 43 + y 44 + y 45 + y 46 + 5 * y 74 := by
    have hzero8 : ∀ i, i ∉ ({38, 42, 43, 44, 45, 46, 74} : Finset (Fin 76)) → (seqS i 8).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 8).val) = ∑ i ∈ ({38, 42, 43, 44, 45, 46, 74} : Finset (Fin 76)), y i * (seqS i 8).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero8 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp9 : (∑ i, y i * (seqS i 9).val) =
      y 38 + y 47 + y 48 + y 49 + y 50 + y 51 + y 74 + 5 * y 75 := by
    have hzero9 : ∀ i, i ∉ ({38, 47, 48, 49, 50, 51, 74, 75} : Finset (Fin 76)) → (seqS i 9).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 9).val) = ∑ i ∈ ({38, 47, 48, 49, 50, 51, 74, 75} : Finset (Fin 76)), y i * (seqS i 9).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero9 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp10 : (∑ i, y i * (seqS i 10).val) =
      y 38 + y 52 + y 53 + y 54 + y 55 + y 56 + y 75 := by
    have hzero10 : ∀ i, i ∉ ({38, 52, 53, 54, 55, 56, 75} : Finset (Fin 76)) → (seqS i 10).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 10).val) = ∑ i ∈ ({38, 52, 53, 54, 55, 56, 75} : Finset (Fin 76)), y i * (seqS i 10).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero10 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp11 : (∑ i, y i * (seqS i 11).val) =
      4 * y 38 + y 39 + y 40 + y 41 + y 44 + y 45 + y 46 + y 49 + y 50 + y 51 +
        y 54 + y 55 + y 56 + 5 * y 65 + 5 * y 74 + 5 * y 75 := by
    have hzero11 : ∀ i, i ∉ ({38, 39, 40, 41, 44, 45, 46, 49, 50, 51, 54, 55, 56, 65, 74, 75} : Finset (Fin 76)) → (seqS i 11).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 11).val) = ∑ i ∈ ({38, 39, 40, 41, 44, 45, 46, 49, 50, 51, 54, 55, 56, 65, 74, 75} : Finset (Fin 76)), y i * (seqS i 11).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero11 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp12 : (∑ i, y i * (seqS i 12).val) =
      y 57 + y 58 + y 59 + y 60 + 5 * y 65 + 3 * y 66 + 3 * y 67 + 2 * y 68 +
        2 * y 69 := by
    have hzero12 : ∀ i, i ∉ ({57, 58, 59, 60, 65, 66, 67, 68, 69} : Finset (Fin 76)) → (seqS i 12).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 12).val) = ∑ i ∈ ({57, 58, 59, 60, 65, 66, 67, 68, 69} : Finset (Fin 76)), y i * (seqS i 12).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero12 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp13 : (∑ i, y i * (seqS i 13).val) =
      y 61 + y 62 + y 63 + y 64 + 5 * y 65 + 3 * y 70 + 3 * y 71 + 2 * y 72 +
        2 * y 73 := by
    have hzero13 : ∀ i, i ∉ ({61, 62, 63, 64, 65, 70, 71, 72, 73} : Finset (Fin 76)) → (seqS i 13).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 13).val) = ∑ i ∈ ({61, 62, 63, 64, 65, 70, 71, 72, 73} : Finset (Fin 76)), y i * (seqS i 13).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero13 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp14 : (∑ i, y i * (seqS i 14).val) =
      y 65 + y 66 + y 67 + y 68 + y 69 + y 70 + y 71 + y 72 + y 73 + y 74 +
        y 75 := by
    have hzero14 : ∀ i, i ∉ ({65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75} : Finset (Fin 76)) → (seqS i 14).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 14).val) = ∑ i ∈ ({65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75} : Finset (Fin 76)), y i * (seqS i 14).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero14 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have E0 : (y 0 + (y 4 + y 5) + (y 6 + y 7 + y 8) + 5 * y 66) % 6 = 0 := by
    have h := hnat 0; rw [exp0] at h; omega
  have E1 : (y 0 + (y 9 + y 10) + (y 11 + y 12 + y 13) + y 66 + 5 * y 67) % 6 = 0 := by
    have h := hnat 1; rw [exp1] at h; omega
  have E2 : (y 0 + (y 14 + y 15) + (y 16 + y 17 + y 18) + y 67) % 6 = 0 := by
    have h := hnat 2; rw [exp2] at h; omega
  have E3 : (4 * y 0 + (y 1 + y 2 + y 3) + (y 6 + y 7 + y 8) +
      (y 11 + y 12 + y 13) + (y 16 + y 17 + y 18) + 5 * y 65 + 5 * y 66 +
      5 * y 67) % 6 = 0 := by
    have h := hnat 3; rw [exp3] at h; omega
  have E4 : (y 19 + (y 23 + y 24) + (y 25 + y 26 + y 27) + 5 * y 70) % 6 = 0 := by
    have h := hnat 4; rw [exp4] at h; omega
  have E5 : (y 19 + (y 28 + y 29) + (y 30 + y 31 + y 32) + y 70 + 5 * y 71) % 6 = 0 := by
    have h := hnat 5; rw [exp5] at h; omega
  have E6 : (y 19 + (y 33 + y 34) + (y 35 + y 36 + y 37) + y 71) % 6 = 0 := by
    have h := hnat 6; rw [exp6] at h; omega
  have E7 : (4 * y 19 + (y 20 + y 21 + y 22) + (y 25 + y 26 + y 27) +
      (y 30 + y 31 + y 32) + (y 35 + y 36 + y 37) + 5 * y 65 + 5 * y 70 +
      5 * y 71) % 6 = 0 := by
    have h := hnat 7; rw [exp7] at h; omega
  have E8 : (y 38 + (y 42 + y 43) + (y 44 + y 45 + y 46) + 5 * y 74) % 6 = 0 := by
    have h := hnat 8; rw [exp8] at h; omega
  have E9 : (y 38 + (y 47 + y 48) + (y 49 + y 50 + y 51) + y 74 + 5 * y 75) % 6 = 0 := by
    have h := hnat 9; rw [exp9] at h; omega
  have E10 : (y 38 + (y 52 + y 53) + (y 54 + y 55 + y 56) + y 75) % 6 = 0 := by
    have h := hnat 10; rw [exp10] at h; omega
  have E11 : (4 * y 38 + (y 39 + y 40 + y 41) + (y 44 + y 45 + y 46) +
      (y 49 + y 50 + y 51) + (y 54 + y 55 + y 56) + 5 * y 65 + 5 * y 74 +
      5 * y 75) % 6 = 0 := by
    have h := hnat 11; rw [exp11] at h; omega
  have E12 : ((y 57 + y 58 + y 59 + y 60) + 5 * y 65 + 3 * y 66 + 3 * y 67 +
      2 * y 68 + 2 * y 69) % 6 = 0 := by
    have h := hnat 12; rw [exp12] at h; omega
  have E13 : ((y 61 + y 62 + y 63 + y 64) + 5 * y 65 + 3 * y 70 + 3 * y 71 +
      2 * y 72 + 2 * y 73) % 6 = 0 := by
    have h := hnat 13; rw [exp13] at h; omega
  have E14 : (y 65 + y 66 + y 67 + y 68 + y 69 + y 70 + y 71 + y 72 + y 73 +
      y 74 + y 75) % 6 = 0 := by
    have h := hnat 14; rw [exp14] at h; omega
  have blk1 := blockLemma (y 0) (y 1 + y 2 + y 3) (y 4 + y 5) (y 9 + y 10)
    (y 14 + y 15) (y 6 + y 7 + y 8) (y 11 + y 12 + y 13) (y 16 + y 17 + y 18)
    (y 65) (y 66) (y 67) (hyb 0) hb_nf1 hb_a11 hb_a12 hb_a13 hb_b11 hb_b12
    hb_b13 (hyb 65) (hyb 66) (hyb 67) E0 E1 E2 E3
  have blk2 := blockLemma (y 19) (y 20 + y 21 + y 22) (y 23 + y 24) (y 28 + y 29)
    (y 33 + y 34) (y 25 + y 26 + y 27) (y 30 + y 31 + y 32) (y 35 + y 36 + y 37)
    (y 65) (y 70) (y 71) (hyb 19) hb_nf2 hb_a21 hb_a22 hb_a23 hb_b21 hb_b22
    hb_b23 (hyb 65) (hyb 70) (hyb 71) E4 E5 E6 E7
  have blk3 := blockLemma (y 38) (y 39 + y 40 + y 41) (y 42 + y 43) (y 47 + y 48)
    (y 52 + y 53) (y 44 + y 45 + y 46) (y 49 + y 50 + y 51) (y 54 + y 55 + y 56)
    (y 65) (y 74) (y 75) (hyb 38) hb_nf3 hb_a31 hb_a32 hb_a33 hb_b31 hb_b32
    hb_b33 (hyb 65) (hyb 74) (hyb 75) E8 E9 E10 E11
  have glob := globalLemma (y 65) (y 66) (y 67) (y 68) (y 69) (y 70) (y 71)
    (y 72) (y 73) (y 74) (y 75) (y 57 + y 58 + y 59 + y 60)
    (y 61 + y 62 + y 63 + y 64) (hyb 65) (hyb 66) (hyb 67) (hyb 68) (hyb 69)
    (hyb 70) (hyb 71) (hyb 72) (hyb 73) (hyb 74) (hyb 75) hb_F1 hb_F2
    blk1.1 blk2.1 blk3.1 E12 E13 E14
  obtain ⟨c_nz1, c_nf1, c_a11, c_a12, c_a13, c_b11, c_b12, c_b13⟩ :=
    blk1.2 ⟨glob.1, glob.2.1, glob.2.2.1⟩
  obtain ⟨c_nz2, c_nf2, c_a21, c_a22, c_a23, c_b21, c_b22, c_b23⟩ :=
    blk2.2 ⟨glob.1, glob.2.2.2.2.2.1, glob.2.2.2.2.2.2.1⟩
  obtain ⟨c_nz3, c_nf3, c_a31, c_a32, c_a33, c_b31, c_b32, c_b33⟩ :=
    blk3.2 ⟨glob.1, glob.2.2.2.2.2.2.2.2.2.1, glob.2.2.2.2.2.2.2.2.2.2.1⟩
  have hr0 := glob.1
  have hx660 := glob.2.1
  have hx670 := glob.2.2.1
  have hx680 := glob.2.2.2.1
  have hx690 := glob.2.2.2.2.1
  have hx700 := glob.2.2.2.2.2.1
  have hx710 := glob.2.2.2.2.2.2.1
  have hx720 := glob.2.2.2.2.2.2.2.1
  have hx730 := glob.2.2.2.2.2.2.2.2.1
  have hx740 := glob.2.2.2.2.2.2.2.2.2.1
  have hx750 := glob.2.2.2.2.2.2.2.2.2.2.1
  have hF10 := glob.2.2.2.2.2.2.2.2.2.2.2.1
  have hF20 := glob.2.2.2.2.2.2.2.2.2.2.2.2
  have hsumy : (∑ i, y i) = 0 := by
    clear E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 hnat hb_nf1 hb_a11 hb_b11 hb_a12 hb_b12 hb_a13 hb_b13 hb_nf2 hb_a21 hb_b21 hb_a22 hb_b22 hb_a23 hb_b23 hb_nf3 hb_a31 hb_b31 hb_a32 hb_b32 hb_a33 hb_b33 hb_F1 hb_F2 hvcast v1 v2 v3 v4 v5 exp0 exp1 exp2 exp3 exp4 exp5 exp6 exp7 exp8 exp9 exp10 exp11 exp12 exp13 exp14 blk1 blk2 blk3 glob hyb hycard hTne hsum
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨k, hk⟩ := i
    interval_cases k
    · exact c_nz1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a11).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a11).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b11).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b11).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b11).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a12).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a12).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b12).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b12).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b12).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a13).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a13).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b13).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b13).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b13).2
    · exact c_nz2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf2).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf2).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf2).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a21).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a21).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b21).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b21).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b21).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a22).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a22).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b22).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b22).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b22).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a23).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a23).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b23).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b23).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b23).2
    · exact c_nz3
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf3).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf3).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf3).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a31).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a31).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b31).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b31).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b31).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a32).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a32).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b32).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b32).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b32).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a33).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a33).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b33).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b33).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b33).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).2
    · exact (Nat.eq_zero_of_add_eq_zero hF10).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).2
    · exact (Nat.eq_zero_of_add_eq_zero hF20).2
    · exact hr0
    · exact hx660
    · exact hx670
    · exact hx680
    · exact hx690
    · exact hx700
    · exact hx710
    · exact hx720
    · exact hx730
    · exact hx740
    · exact hx750
  rw [hsumy] at hTpos
  omega

/-!
Component (i) of Ning2026AFK.thm_3 (port of wave-2 file
`Sol_MissionNing_w2_thm3i.lean` to the proof-finder `ning-thm3` project).

Construction: abstract vertices `(Fin t × Fin 15) ⊕ Unit ⊕ Σ occ, Fin (sOf occ)`
(cardinality `44t+1`), abstract edges `Σ occ, GadEdge occ` (cardinality
`221t`); per occurrence a singleton edge (weight `≤ 2`) or a star gadget
(centre `p₀`, leaves `p₁..`, stub edges assigned by `assignStub` intervals)
whose internal vertices all have degree exactly 6, plus propagation,
incidence (`hres`) and transport along the cardinality equivalences to
`LMG (44t+1) (221t)`.

Everything is sorry-free except `seqS_zeroSumFree_open : ZeroSumFree seqS`
(platform-Proved, no local module; see `unresolved` in the worker report).
-/

/-- Transport of zero-sumfreeness along an injective additive map. -/
private lemma zeroSumFree_comp_addMonoidHom {ι G H : Type*} [AddCommMonoid G]
    [AddCommMonoid H] (φ : G →+ H) (hφ : Function.Injective φ) {s : ι → G}
    (hs : ZeroSumFree s) : ZeroSumFree (fun i => φ (s i)) := by
  intro T hT hsum
  have h1 : φ (∑ i ∈ T, s i) = 0 := by
    rw [map_sum]
    exact hsum
  have h2 : φ (∑ i ∈ T, s i) = φ 0 := by rw [h1, map_zero]
  have h3 : (∑ i ∈ T, s i) = 0 := hφ h2
  exact hs T hT h3

/-- The shift vector `f₁ + f₂ + f₃` in `(ZMod 6)^15` (coordinates 3, 7, 11). -/
private def shiftVec : Fin 15 → ZMod 6 :=
  Pi.single 3 1 + Pi.single 7 1 + Pi.single 11 1

/-- The automorphism of `(ZMod 6)^15` sending `u` (coordinate 14) to
`u + f₁ + f₂ + f₃` and fixing the other unit vectors. -/
private def phiSp : (Fin 15 → ZMod 6) →+ (Fin 15 → ZMod 6) where
  toFun v := v + (v 14) • shiftVec
  map_zero' := by simp
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma shiftVec_fourteen : shiftVec 14 = 0 := by
  simp [shiftVec]

private lemma phiSp_injective : Function.Injective phiSp := by
  intro a b hab
  have h14 : phiSp a 14 = phiSp b 14 := by rw [hab]
  simp only [phiSp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, shiftVec_fourteen, mul_zero, add_zero] at h14
  funext j
  have hj : phiSp a j = phiSp b j := by rw [hab]
  simp only [phiSp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, h14] at hj
  simpa using hj

/-- `S'`: image of `S = seqS` under the above automorphism (paper, Section 4). -/
private def seqSp : Fin 76 → (Fin 15 → ZMod 6) := fun i => phiSp (seqS i)

private lemma zeroSumFree_seqSp (hs : ZeroSumFree seqS) : ZeroSumFree seqSp :=
  zeroSumFree_comp_addMonoidHom phiSp phiSp_injective hs

/-- Gadget-selection lemma (general vertex type): if edges are partitioned
into gadgets whose incidence counts mod 6 are the terms of a zero-sumfree
sequence, and every 6-divisible edge set is a union of whole gadgets, then
no nonempty 6-divisible edge set exists. -/
private lemma noDiv_of_gadgets_gen {V α ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq α] [Fintype ι]
    (ends : α → Sym2 V) (s : ι → (V → ZMod 6)) (hs : ZeroSumFree s)
    (E : ι → Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hprop : ∀ (F : Finset α) i,
      (∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card) →
      E i ⊆ F ∨ Disjoint (E i) F)
    (hres : ∀ i v, (((E i).filter fun e => v ∈ ends e).card : ZMod 6) = s i v) :
    ¬ ∃ F : Finset α, F.Nonempty ∧ F ⊆ Finset.univ.biUnion E ∧
      ∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card := by
  classical
  rintro ⟨F, hFne, hFsub, hFdiv⟩
  set sel := Finset.univ.filter (fun i => E i ⊆ F) with hsel
  have hFunion : F = sel.biUnion E := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (hFsub he)
      rcases hprop F i hFdiv with hsub | hdis
      · exact Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩, hei⟩
      · exact absurd he (Finset.disjoint_left.mp hdis hei)
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hi).2 hei
  have hsum0 : ∑ i ∈ sel, s i = 0 := by
    funext v
    have hcast : (((F.filter fun e => v ∈ ends e).card : ℕ) : ZMod 6) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 6).mpr (hFdiv v)
    have hfilter : F.filter (fun e => v ∈ ends e) =
        sel.biUnion (fun i => (E i).filter fun e => v ∈ ends e) := by
      ext e
      constructor
      · intro he
        have heF : e ∈ F := (Finset.mem_filter.mp he).1
        rw [hFunion] at heF
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heF
        exact Finset.mem_biUnion.mpr ⟨i, hi,
          Finset.mem_filter.mpr ⟨hei, (Finset.mem_filter.mp he).2⟩⟩
      · intro he
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_filter.mpr ⟨by
          rw [hFunion]
          exact Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp hei).1⟩,
          (Finset.mem_filter.mp hei).2⟩
    have hcard : (F.filter fun e => v ∈ ends e).card =
        ∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card := by
      rw [hfilter, Finset.card_biUnion]
      intro i _ j _ hij
      exact (hdisj i j hij).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hsumv : (∑ i ∈ sel, s i) v = 0 := by
      rw [Finset.sum_apply]
      have h1 : (∑ i ∈ sel, s i v) =
          ((∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card : ℕ) : ZMod 6) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ => (hres i v).symm)
      rw [h1, ← hcard]
      exact hcast
    exact hsumv
  by_cases hselne : sel.Nonempty
  · exact hs sel hselne hsum0
  · rw [Finset.not_nonempty_iff_eq_empty] at hselne
    rw [hFunion, hselne] at hFne
    simp at hFne

/-- Propagation step: at a vertex of total degree 6, a 6-divisible edge set
containing one incident edge contains every incident edge. -/
private lemma eq_all_of_mem_of_deg6_gen {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype α]
    (ends : α → Sym2 V) (x : V)
    (hx : (Finset.univ.filter fun e => x ∈ ends e).card = 6)
    (F : Finset α) (hFdiv : ∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card)
    (e : α) (heF : e ∈ F) (hex : x ∈ ends e) :
    Finset.univ.filter (fun e => x ∈ ends e) ⊆ F := by
  have hsub : F.filter (fun e => x ∈ ends e) ⊆
      Finset.univ.filter (fun e => x ∈ ends e) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
  have hle : (F.filter fun e => x ∈ ends e).card ≤ 6 := by
    have h := Finset.card_le_card hsub
    rwa [hx] at h
  have hpos : 1 ≤ (F.filter fun e => x ∈ ends e).card :=
    Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hex⟩⟩
  obtain ⟨k, hk⟩ := hFdiv x
  have hcard : (F.filter fun e => x ∈ ends e).card = 6 := by omega
  have heq : F.filter (fun e => x ∈ ends e) =
      Finset.univ.filter (fun e => x ∈ ends e) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hx, hcard])
  rw [← heq]
  exact Finset.filter_subset _ F

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a => P (Sum.inl a)).card +
      (Finset.univ.filter fun b => P (Sum.inr b)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]

private lemma card_filter_sigma {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (P : (Σ i, β i) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ i, (Finset.univ.filter fun b => P ⟨i, b⟩).card := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm

/-- Weight: sum of least nonnegative representatives. -/
private def wt (v : Fin 15 → ZMod 6) : ℕ := ∑ j, (v j).val

/-- Path vertices for a term of weight `d`: `(d+1)/4`. -/

private def pathVerts (d : ℕ) : ℕ := (d + 1) / 4

private lemma seqSp_weight_le : ∀ i, wt (seqSp i) ≤ 12 := by
  intro i
  fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] <;> decide

/-- Per copy of `S'`, the path gadgets use `29` new vertices in total. -/
private lemma seqSp_pathVerts_sum : ∑ i, pathVerts (wt (seqSp i)) = 29 := by
  have hval : ∀ i, pathVerts (wt (seqSp i)) = ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 1, 1, 3, 3, 1, 1, 2, 2] i := by
    intro i
    fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] <;> decide
  rw [Finset.sum_congr rfl (fun i _ => hval i)]
  decide

private lemma seqSp_wt_mem : ∀ i, wt (seqSp i) ∈ [1, 2, 6, 7, 9, 11, 12] := by
  intro i
  fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] <;> decide

private lemma seqSp_wt1_class :
    ∀ i, wt (seqSp i) = 1 → ∃ j, seqSp i = Pi.single j 1 := by
  intro i hi
  fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] at hi ⊢ <;> first | exact absurd hi (by decide) | decide

private lemma seqSp_wt2_class :
    ∀ i, wt (seqSp i) = 2 →
      ∃ j k, j ≠ k ∧ seqSp i = Pi.single j 1 + Pi.single k 1 := by
  intro i hi
  fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] at hi ⊢ <;> first | exact absurd hi (by decide) | decide

private lemma pathVerts_wt_le_three (i : Fin 76) :
    pathVerts (wt (seqSp i)) ≤ 3 := by
  have h := seqSp_weight_le i
  unfold pathVerts
  omega

private lemma wt_le_four_pathVerts_add_two (i : Fin 76) :
    wt (seqSp i) ≤ 4 * pathVerts (wt (seqSp i)) + 2 := by
  unfold pathVerts
  omega

private lemma seqSp_val_le_one_of_wt_le_two (i : Fin 76)
    (hi : wt (seqSp i) ≤ 2) (j : Fin 15) : (seqSp i j).val ≤ 1 := by
  have h12 : wt (seqSp i) = 1 ∨ wt (seqSp i) = 2 := by
    have h := seqSp_wt_mem i
    interval_cases hw : wt (seqSp i)
    · exfalso
      exact (by decide : ¬ ((0 : ℕ) ∈ [1, 2, 6, 7, 9, 11, 12])) h
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h12 with h1 | h2
  · obtain ⟨j0, hj0⟩ := seqSp_wt1_class i h1
    rw [hj0]
    simp only [Pi.single_apply]
    split_ifs <;> decide
  · obtain ⟨j0, k0, hjk, hj0⟩ := seqSp_wt2_class i h2
    rw [hj0]
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs with h1 h2 h2 <;> simp_all <;> decide

/-! ### Abstract vertex/edge types for component (i) -/

private def sOf (i : Fin 76) : ℕ := pathVerts (wt (seqSp i))

private def wOf (i : Fin 76) : ℕ := 4 * sOf i + 2 - wt (seqSp i)

private abbrev Vt (t : ℕ) : Type :=
  (Fin t × Fin 15) ⊕ Unit ⊕ (Σ occ : Fin t × Fin 76, Fin (sOf occ.2))

private abbrev Stub {t : ℕ} (occ : Fin t × Fin 76) : Type :=
  (Σ j : Fin 15, Fin (seqSp occ.2 j).val) ⊕ Fin (wOf occ.2)

private abbrev GadEdge {t : ℕ} (occ : Fin t × Fin 76) : Type :=
  Fin (sOf occ.2 - 1) ⊕ Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2)

private def terminalVertex {t : ℕ} (b : Fin t) (j : Fin 15) : Vt t :=
  Sum.inl (b, j)

private def wVertex {t : ℕ} : Vt t :=
  Sum.inr (Sum.inl ())

private def internalVertex {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2)) : Vt t :=
  Sum.inr (Sum.inr ⟨occ, k⟩)

private def stubVertex {t : ℕ} (occ : Fin t × Fin 76) : Stub occ → Vt t
  | Sum.inl ⟨j, _⟩ => terminalVertex occ.1 j
  | Sum.inr _ => wVertex

private def sTerm {t : ℕ} (occ : Fin t × Fin 76) : Vt t → ZMod 6
  | Sum.inl (b, j) => if occ.1 = b then seqSp occ.2 j else 0
  | Sum.inr (Sum.inl ()) => (wOf occ.2 : ZMod 6)
  | Sum.inr (Sum.inr _) => 0

private def stubCount {t : ℕ} (occ : Fin t × Fin 76) : Vt t → ℕ
  | Sum.inl (b, j) => if occ.1 = b then (seqSp occ.2 j).val else 0
  | Sum.inr (Sum.inl ()) => wOf occ.2
  | Sum.inr (Sum.inr _) => 0

private lemma sOf_sum : (∑ i, sOf i) = 29 := seqSp_pathVerts_sum

private lemma card_stub {t : ℕ} (occ : Fin t × Fin 76) :
    Fintype.card (Stub occ) = 4 * sOf occ.2 + 2 := by
  have hle : wt (seqSp occ.2) ≤ 4 * sOf occ.2 + 2 :=
    wt_le_four_pathVerts_add_two occ.2
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ j, (seqSp occ.2 j).val) = wt (seqSp occ.2) := rfl
  rw [hsum]
  unfold wOf
  omega

private lemma card_gadEdge {t : ℕ} (occ : Fin t × Fin 76) :
    Fintype.card (GadEdge occ) = 5 * sOf occ.2 + 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  by_cases h : sOf occ.2 = 0
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; omega

private lemma card_Vt (t : ℕ) : Fintype.card (Vt t) = 44 * t + 1 := by
  have hsig : Fintype.card (Σ occ : Fin t × Fin 76, Fin (sOf occ.2)) = 29 * t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fintype.sum_prod_type]
    simp only [sOf_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  simp only [Vt, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, hsig]
  ring

private lemma card_sigma_gadEdge (t : ℕ) :
    Fintype.card (Σ occ : Fin t × Fin 76, GadEdge occ) = 221 * t := by
  rw [Fintype.card_sigma]
  simp only [card_gadEdge]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : Fin t, (∑ i, (5 * sOf i + 1)) = 221 := by
    intro b
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sOf_sum]
    simp
  calc (∑ b : Fin t, ∑ i, (5 * sOf i + 1)) = ∑ _b : Fin t, 221 :=
        Finset.sum_congr rfl fun b _ => hinner b
    _ = 221 * t := by
        simp [Finset.sum_const, Finset.card_univ, mul_comm]

private noncomputable def equivVt (t : ℕ) : Vt t ≃ Fin (44 * t + 1) :=
  Fintype.equivFinOfCardEq (card_Vt t)

private noncomputable def equivA (t : ℕ) :
    (Σ occ : Fin t × Fin 76, GadEdge occ) ≃ Fin (221 * t) :=
  Fintype.equivFinOfCardEq (card_sigma_gadEdge t)

/-- Interval assignment of stub indices to internal vertices (star topology). -/
private def assignStub (s : ℕ) (hs : 1 ≤ s) : Fin (4 * s + 2) → Fin s := fun n =>
  if h : n.val < 7 - s then ⟨0, by omega⟩
  else ⟨1 + (n.val - (7 - s)) / 5, by
    have h1 : 7 - s ≤ n.val := Nat.le_of_not_lt h
    have h2 := n.isLt
    omega⟩

private lemma assignStub_fiber (s : ℕ) (hs : 1 ≤ s) (h3 : s ≤ 3) (k : Fin s) :
    (Finset.univ.filter fun n : Fin (4 * s + 2) => assignStub s hs n = k).card =
      if k.val = 0 then 7 - s else 5 := by
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs_cases with rfl | rfl | rfl <;> fin_cases k <;> rfl

/-! ### Gadget edge ends, membership cases, looplessness -/

private noncomputable def stubEquiv {t : ℕ} (occ : Fin t × Fin 76) :
    Stub occ ≃ Fin (4 * sOf occ.2 + 2) :=
  Fintype.equivFinOfCardEq (card_stub occ)

private noncomputable def stubEquiv0 {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 = 0) : Stub occ ≃ Fin 2 :=
  Fintype.equivFinOfCardEq (by rw [card_stub, h])

private def starEnds {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2 - 1)) : Sym2 (Vt t) :=
  Sym2.mk (internalVertex occ ⟨0, by have := k.isLt; omega⟩)
    (internalVertex occ ⟨k.val + 1, by have := k.isLt; omega⟩)

private noncomputable def stubEnds {t : ℕ} (occ : Fin t × Fin 76)
    (n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2)) : Sym2 (Vt t) :=
  if h : sOf occ.2 = 0 then
    Sym2.mk (stubVertex occ ((stubEquiv0 occ h).symm 0))
      (stubVertex occ ((stubEquiv0 occ h).symm 1))
  else
    Sym2.mk
      (internalVertex occ (assignStub (sOf occ.2) (by omega)
        (Fin.cast (if_neg h) n)))
      (stubVertex occ ((stubEquiv occ).symm (Fin.cast (if_neg h) n)))

private noncomputable def endsGad {t : ℕ} (occ : Fin t × Fin 76) :
    GadEdge occ → Sym2 (Vt t) :=
  Sum.elim (starEnds occ) (stubEnds occ)

private noncomputable def endsA {t : ℕ} :
    (Σ occ : Fin t × Fin 76, GadEdge occ) → Sym2 (Vt t) :=
  fun e => endsGad e.1 e.2

private lemma endsGad_inl {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2 - 1)) :
    endsGad occ (Sum.inl k) = starEnds occ k := rfl

private lemma endsGad_inr {t : ℕ} (occ : Fin t × Fin 76)
    (n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2)) :
    endsGad occ (Sum.inr n) = stubEnds occ n := rfl

private lemma stubVertex_cases {t : ℕ} (occ : Fin t × Fin 76) (x : Stub occ) :
    (∃ j, stubVertex occ x = terminalVertex occ.1 j) ∨
      stubVertex occ x = wVertex := by
  cases x with
  | inl a => exact Or.inl ⟨a.1, rfl⟩
  | inr a => exact Or.inr rfl

private lemma stubEnds_mem_cases {t : ℕ} (occ : Fin t × Fin 76)
    (n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2))
    (v : Vt t) (hv : v ∈ stubEnds occ n) :
    (∃ j, v = terminalVertex occ.1 j) ∨ v = wVertex ∨
      ∃ k, v = internalVertex occ k := by
  unfold stubEnds at hv
  by_cases h : sOf occ.2 = 0
  · rw [dif_pos h, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · rcases stubVertex_cases occ ((stubEquiv0 occ h).symm 0) with ⟨j, hj⟩ | hj
      · exact Or.inl ⟨j, hj⟩
      · exact Or.inr (Or.inl hj)
    · rcases stubVertex_cases occ ((stubEquiv0 occ h).symm 1) with ⟨j, hj⟩ | hj
      · exact Or.inl ⟨j, hj⟩
      · exact Or.inr (Or.inl hj)
  · rw [dif_neg h, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · rcases stubVertex_cases occ _ with ⟨j, hj⟩ | hj
      · exact Or.inl ⟨j, hj⟩
      · exact Or.inr (Or.inl hj)

private lemma endsGad_mem_cases {t : ℕ} (occ : Fin t × Fin 76)
    (e : GadEdge occ) (v : Vt t) (hv : v ∈ endsGad occ e) :
    (∃ j, v = terminalVertex occ.1 j) ∨ v = wVertex ∨
      ∃ k, v = internalVertex occ k := by
  cases e with
  | inl k =>
    rw [endsGad_inl] at hv
    unfold starEnds at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inr (Or.inr ⟨⟨0, by have := k.isLt; omega⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨k.val + 1, by have := k.isLt; omega⟩, rfl⟩)
  | inr n =>
    rw [endsGad_inr] at hv
    exact stubEnds_mem_cases occ n v hv

private lemma stubVertex_ne_internal {t : ℕ} (occ : Fin t × Fin 76)
    (x : Stub occ) (k : Fin (sOf occ.2)) :
    stubVertex occ x ≠ internalVertex occ k := by
  rcases stubVertex_cases occ x with ⟨j, hj⟩ | hj
  · rw [hj]
    simp [terminalVertex, internalVertex]
  · rw [hj]
    simp [wVertex, internalVertex]

private lemma stubVertex_injective_of_sOf_eq_zero {t : ℕ}
    (occ : Fin t × Fin 76) (h : sOf occ.2 = 0) :
    Function.Injective (stubVertex occ) := by
  have hwt2 : wt (seqSp occ.2) ≤ 2 := by
    have hh : pathVerts (wt (seqSp occ.2)) = 0 := h
    unfold pathVerts at hh
    omega
  have hwt1 : 1 ≤ wt (seqSp occ.2) := by
    have hmem := seqSp_wt_mem occ.2
    interval_cases hw : wt (seqSp occ.2)
    · exfalso
      exact (by decide : ¬ ((0 : ℕ) ∈ [1, 2, 6, 7, 9, 11, 12])) hmem
    · omega
    · omega
  have hwOf1 : wOf occ.2 ≤ 1 := by
    unfold wOf
    omega
  intro x y hxy
  cases x with
  | inl a =>
    obtain ⟨j, hjx⟩ := a
    cases y with
    | inl b =>
      obtain ⟨j', hjy⟩ := b
      have hjj : j = j' := by
        have h2 : terminalVertex occ.1 j = terminalVertex occ.1 j' := hxy
        simp only [terminalVertex, Sum.inl.inj_iff, Prod.mk.injEq] at h2
        exact h2.2
      subst hjj
      have hv1 : (seqSp occ.2 j).val ≤ 1 :=
        seqSp_val_le_one_of_wt_le_two occ.2 hwt2 j
      have h1 := hjx.isLt
      have h2 := hjy.isLt
      have h3 : hjx = hjy := Fin.ext (by omega)
      subst h3
      rfl
    | inr b =>
      exfalso
      have h2 : terminalVertex occ.1 j = wVertex := hxy
      simp [terminalVertex, wVertex] at h2
  | inr a =>
    obtain ⟨m, hm⟩ := a
    cases y with
    | inl b =>
      exfalso
      obtain ⟨j, hjy⟩ := b
      have h2 : wVertex = terminalVertex occ.1 j := hxy
      simp [terminalVertex, wVertex] at h2
    | inr b =>
      obtain ⟨m', hm'⟩ := b
      have h3 : (⟨m, hm⟩ : Fin (wOf occ.2)) = ⟨m', hm'⟩ := Fin.ext (by omega)
      rw [h3]

private lemma not_isDiag_mk_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ (Sym2.mk a b).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  exact hab

private lemma endsGad_not_isDiag {t : ℕ} (occ : Fin t × Fin 76)
    (e : GadEdge occ) : ¬ (endsGad occ e).IsDiag := by
  cases e with
  | inl k =>
    rw [endsGad_inl]
    unfold starEnds
    apply not_isDiag_mk_of_ne
    intro heq
    have hval : (0 : ℕ) = k.val + 1 :=
      congrArg (fun v : Vt t => match v with
        | Sum.inr (Sum.inr ⟨_, q⟩) => q.val
        | _ => 0) heq
    omega
  | inr n =>
    rw [endsGad_inr]
    unfold stubEnds
    by_cases h : sOf occ.2 = 0
    · rw [dif_pos h]
      apply not_isDiag_mk_of_ne
      intro heq
      have hinj := stubVertex_injective_of_sOf_eq_zero occ h heq
      have h01 := (stubEquiv0 occ h).symm.injective hinj
      exact absurd h01 (by decide)
    · rw [dif_neg h]
      apply not_isDiag_mk_of_ne
      exact fun heq => stubVertex_ne_internal occ _ _ heq.symm

/-! ### Stub counting and cast of `stubCount` to `sTerm` -/

private lemma internalVertex_inj {t : ℕ} (occ : Fin t × Fin 76) :
    Function.Injective (internalVertex occ) := by
  intro a b hab
  have hval : a.val = b.val :=
    congrArg (fun v : Vt t => match v with
      | Sum.inr (Sum.inr ⟨_, q⟩) => q.val
      | _ => 0) hab
  exact Fin.ext hval

private lemma card_filter_stubVertex {t : ℕ} (occ : Fin t × Fin 76) (v : Vt t) :
    (Finset.univ.filter fun x : Stub occ => stubVertex occ x = v).card =
      stubCount occ v := by
  rw [card_filter_sum]
  cases v with
  | inl p =>
    obtain ⟨b, j⟩ := p
    have hB : (Finset.univ.filter fun x : Fin (wOf occ.2) =>
        stubVertex occ (Sum.inr x) = Sum.inl (b, j)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hx
      have hx2 : wVertex = terminalVertex b j := hx
      simp [wVertex, terminalVertex] at hx2
    rw [hB, Finset.card_empty, add_zero]
    have hA : (Finset.univ.filter fun a : (Σ j' : Fin 15, Fin (seqSp occ.2 j').val) =>
        stubVertex occ (Sum.inl a) = Sum.inl (b, j)).card =
        if occ.1 = b then (seqSp occ.2 j).val else 0 := by
      rw [card_filter_sigma]
      by_cases hb : occ.1 = b
      · rw [if_pos hb]
        have hothers : ∀ j' ∈ (Finset.univ : Finset (Fin 15)), j' ≠ j →
            (Finset.univ.filter fun x : Fin (seqSp occ.2 j').val =>
              stubVertex occ (Sum.inl ⟨j', x⟩) = Sum.inl (b, j)).card = 0 := by
          intro j' _ hj'
          have hempty : (Finset.univ.filter fun x : Fin (seqSp occ.2 j').val =>
              stubVertex occ (Sum.inl ⟨j', x⟩) = Sum.inl (b, j)) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            intro hx
            have hx2 : terminalVertex occ.1 j' = terminalVertex b j := hx
            simp only [terminalVertex, Sum.inl.inj_iff, Prod.mk.injEq] at hx2
            exact hj' hx2.2
          rw [hempty, Finset.card_empty]
        have hnotmem : j ∉ (Finset.univ : Finset (Fin 15)) →
            (Finset.univ.filter fun x : Fin (seqSp occ.2 j).val =>
              stubVertex occ (Sum.inl ⟨j, x⟩) = Sum.inl (b, j)).card = 0 := by
          intro hjmem
          exact absurd (Finset.mem_univ j) hjmem
        rw [Finset.sum_eq_single j hothers hnotmem]
        have hfull : (Finset.univ.filter fun x : Fin (seqSp occ.2 j).val =>
            stubVertex occ (Sum.inl ⟨j, x⟩) = Sum.inl (b, j)) = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro x
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          have hx2 : terminalVertex occ.1 j = terminalVertex b j := by
            simp only [terminalVertex]
            rw [hb]
          exact hx2
        rw [hfull, Finset.card_univ, Fintype.card_fin]
      · rw [if_neg hb]
        apply Finset.sum_eq_zero
        intro j' _
        have hempty : (Finset.univ.filter fun x : Fin (seqSp occ.2 j').val =>
            stubVertex occ (Sum.inl ⟨j', x⟩) = Sum.inl (b, j)) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hx
          have hx2 : terminalVertex occ.1 j' = terminalVertex b j := hx
          simp only [terminalVertex, Sum.inl.inj_iff, Prod.mk.injEq] at hx2
          exact hb hx2.1
        rw [hempty, Finset.card_empty]
    rw [hA]
    have hsc : stubCount occ (Sum.inl (b, j)) =
        if occ.1 = b then (seqSp occ.2 j).val else 0 := rfl
    rw [hsc]
  | inr q =>
    cases q with
    | inl u =>
      have hA : (Finset.univ.filter fun a : (Σ j' : Fin 15, Fin (seqSp occ.2 j').val) =>
          stubVertex occ (Sum.inl a) = Sum.inr (Sum.inl u)) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨j', hx'⟩ := a
        have hx2 : terminalVertex occ.1 j' = wVertex := hx
        simp [terminalVertex, wVertex] at hx2
      have hB : (Finset.univ.filter fun x : Fin (wOf occ.2) =>
          stubVertex occ (Sum.inr x) = Sum.inr (Sum.inl u)) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro x
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        have hx2 : wVertex = (Sum.inr (Sum.inl u) : Vt t) := by
          cases u
          rfl
        exact hx2
      rw [hA, hB, Finset.card_empty, Finset.card_univ, Fintype.card_fin, zero_add]
      cases u
      rfl
    | inr r =>
      obtain ⟨o, k⟩ := r
      have hA : (Finset.univ.filter fun a : (Σ j' : Fin 15, Fin (seqSp occ.2 j').val) =>
          stubVertex occ (Sum.inl a) = Sum.inr (Sum.inr ⟨o, k⟩)) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨j', hx'⟩ := a
        have hx2 : terminalVertex occ.1 j' = internalVertex o k := hx
        simp [terminalVertex, internalVertex] at hx2
      have hB : (Finset.univ.filter fun x : Fin (wOf occ.2) =>
          stubVertex occ (Sum.inr x) = Sum.inr (Sum.inr ⟨o, k⟩)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx
        have hx2 : wVertex = internalVertex o k := hx
        simp [wVertex, internalVertex] at hx2
      rw [hA, hB, Finset.card_empty, Finset.card_empty, add_zero]
      rfl

private lemma cast_stubCount {t : ℕ} (occ : Fin t × Fin 76) (v : Vt t) :
    ((stubCount occ v : ℕ) : ZMod 6) = sTerm occ v := by
  cases v with
  | inl p =>
    obtain ⟨b, j⟩ := p
    by_cases hb : occ.1 = b <;> simp [stubCount, sTerm, hb]
  | inr q =>
    cases q with
    | inl u => cases u; rfl
    | inr r => rfl

/-! ### Stub-edge filter conversions -/

private lemma card_filter_equiv_symm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun b : β => P (e.symm b)).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_bij' (fun b _ => e.symm b) (fun a _ => e a) ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h2 := (Finset.mem_filter.mp ha).2
    rwa [Equiv.symm_apply_apply]
  · intro b _
    exact Equiv.apply_symm_apply e b
  · intro a _
    exact Equiv.symm_apply_apply e a

private lemma card_filter_stubEnds_of_ne {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 ≠ 0) (v : Vt t) :
    (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
      v ∈ endsGad occ (Sum.inr n)).card =
    (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
      v = internalVertex occ (assignStub (sOf occ.2) (by omega) n) ∨
        v = stubVertex occ ((stubEquiv occ).symm n)).card := by
  have hm : (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =
      4 * sOf occ.2 + 2 := if_neg h
  refine Finset.card_bij' (fun n _ => Fin.cast hm n)
    (fun n _ => Fin.cast hm.symm n) ?_ ?_ ?_ ?_
  · intro n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hn2 := (Finset.mem_filter.mp hn).2
    rw [endsGad_inr] at hn2
    unfold stubEnds at hn2
    rw [dif_neg h, Sym2.mem_iff] at hn2
    exact hn2
  · intro n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hn2 := (Finset.mem_filter.mp hn).2
    rw [endsGad_inr]
    unfold stubEnds
    rw [dif_neg h, Sym2.mem_iff]
    have hcast : Fin.cast (if_neg h) (Fin.cast hm.symm n) = n := Fin.ext rfl
    rw [hcast]
    exact hn2
  · intro n _
    apply Fin.ext
    simp
  · intro n _
    apply Fin.ext
    simp

private lemma fin_two_eq_zero_or_one : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide

private lemma stub_eq_symm0_or_symm1 {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 = 0) (x : Stub occ) :
    x = (stubEquiv0 occ h).symm 0 ∨ x = (stubEquiv0 occ h).symm 1 := by
  have hx : x = (stubEquiv0 occ h).symm ((stubEquiv0 occ h) x) := by simp
  rcases fin_two_eq_zero_or_one ((stubEquiv0 occ h) x) with h0 | h1
  · left
    rw [h0] at hx
    exact hx
  · right
    rw [h1] at hx
    exact hx

private lemma val_lt_one_of_fin_ite_eq_zero {s : ℕ} (h : s = 0)
    (n : Fin (if s = 0 then 1 else 4 * s + 2)) : n.val < 1 :=
  (Fin.cast (if_pos h) n).isLt

private lemma card_filter_stubEnds_of_eq_zero {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 = 0) (v : Vt t) :
    (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
      v ∈ endsGad occ (Sum.inr n)).card =
    stubCount occ v := by
  have hwt2 : wt (seqSp occ.2) ≤ 2 := by
    have hh : pathVerts (wt (seqSp occ.2)) = 0 := h
    unfold pathVerts at hh
    omega
  have hwt1 : 1 ≤ wt (seqSp occ.2) := by
    have hmem := seqSp_wt_mem occ.2
    interval_cases hw : wt (seqSp occ.2)
    · exfalso
      exact (by decide : ¬ ((0 : ℕ) ∈ [1, 2, 6, 7, 9, 11, 12])) hmem
    · omega
    · omega
  have hwOf1 : wOf occ.2 ≤ 1 := by
    unfold wOf
    omega
  have hle1 : stubCount occ v ≤ 1 := by
    cases v with
    | inl p =>
      obtain ⟨b, j⟩ := p
      have hsc : stubCount occ (Sum.inl (b, j)) =
          if occ.1 = b then (seqSp occ.2 j).val else 0 := rfl
      rw [hsc]
      by_cases hb : occ.1 = b
      · rw [if_pos hb]
        exact seqSp_val_le_one_of_wt_le_two occ.2 hwt2 j
      · rw [if_neg hb]
        exact Nat.zero_le 1
    | inr q =>
      cases q with
      | inl u =>
        have hsc : stubCount occ (Sum.inr (Sum.inl u)) = wOf occ.2 := by
          cases u
          rfl
        rw [hsc]
        exact hwOf1
      | inr r =>
        have hsc : stubCount occ (Sum.inr (Sum.inr r)) = 0 := rfl
        rw [hsc]
        exact Nat.zero_le 1
  have hcard1 : Fintype.card (Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2)) = 1 := by
    rw [Fintype.card_fin, if_pos h]
  set n0 : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) :=
    ⟨0, by rw [if_pos h]; norm_num⟩ with hn0
  have hsingle : ∀ n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2), n = n0 := by
    intro n
    apply Fin.ext
    have hlt1 : n.val < 1 := val_lt_one_of_fin_ite_eq_zero h n
    show n.val = 0
    omega
  by_cases hinc : v ∈ endsGad occ (Sum.inr n0)
  · have hfilter : (Finset.univ.filter fun n => v ∈ endsGad occ (Sum.inr n)) =
        Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro n
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hsingle n]
      exact hinc
    rw [hfilter, Finset.card_univ, hcard1]
    have hpos : 1 ≤ stubCount occ v := by
      rw [← card_filter_stubVertex]
      apply Finset.one_le_card.mpr
      rw [endsGad_inr] at hinc
      unfold stubEnds at hinc
      rw [dif_pos h, Sym2.mem_iff] at hinc
      rcases hinc with hinc | hinc
      · exact ⟨(stubEquiv0 occ h).symm 0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc.symm⟩⟩
      · exact ⟨(stubEquiv0 occ h).symm 1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc.symm⟩⟩
    omega
  · have hfilter : (Finset.univ.filter fun n => v ∈ endsGad occ (Sum.inr n)) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hn
      rw [hsingle n] at hn
      exact hinc hn
    rw [hfilter, Finset.card_empty]
    have hzero : stubCount occ v = 0 := by
      rw [← card_filter_stubVertex]
      have hempty : (Finset.univ.filter fun x : Stub occ =>
          stubVertex occ x = v) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx
        apply hinc
        rw [endsGad_inr]
        unfold stubEnds
        rw [dif_pos h, Sym2.mem_iff]
        rcases stub_eq_symm0_or_symm1 occ h x with rfl | rfl
        · exact Or.inl hx.symm
        · exact Or.inr hx.symm
      rw [hempty, Finset.card_empty]
    rw [hzero]

/-! ### Internal vertices have degree exactly 6 -/

private lemma degree_internal_gadget {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2)) :
    (Finset.univ.filter fun e : GadEdge occ =>
      internalVertex occ k ∈ endsGad occ e).card = 6 := by
  have hs1 : 1 ≤ sOf occ.2 := by
    have := k.isLt
    omega
  have hs0 : sOf occ.2 ≠ 0 := by omega
  have h3 : sOf occ.2 ≤ 3 := pathVerts_wt_le_three occ.2
  have hstar : (Finset.univ.filter fun e : Fin (sOf occ.2 - 1) =>
      internalVertex occ k ∈ endsGad occ (Sum.inl e)).card =
      if k.val = 0 then sOf occ.2 - 1 else 1 := by
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0]
      have hfull : (Finset.univ.filter fun e : Fin (sOf occ.2 - 1) =>
          internalVertex occ k ∈ endsGad occ (Sum.inl e)) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro e
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [endsGad_inl]
        unfold starEnds
        rw [Sym2.mem_iff]
        left
        have hk_eq : k = ⟨0, by have := k.isLt; omega⟩ := Fin.ext hk0
        rw [hk_eq]
      rw [hfull, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hk0]
      have hfilter : (Finset.univ.filter fun e : Fin (sOf occ.2 - 1) =>
          internalVertex occ k ∈ endsGad occ (Sum.inl e)) =
          {⟨k.val - 1, by have := k.isLt; omega⟩} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro he
          rw [endsGad_inl] at he
          unfold starEnds at he
          rw [Sym2.mem_iff] at he
          rcases he with he | he
          · have hk_eq := internalVertex_inj occ he
            have hv : k.val = 0 := congrArg Fin.val hk_eq
            exact absurd hv hk0
          · have hk_eq := internalVertex_inj occ he
            apply Fin.ext
            show e.val = k.val - 1
            have hv : k.val = e.val + 1 := congrArg Fin.val hk_eq
            omega
        · intro he
          subst he
          rw [endsGad_inl]
          unfold starEnds
          rw [Sym2.mem_iff]
          right
          have hk_eq : k = ⟨k.val - 1 + 1, by have := k.isLt; omega⟩ :=
            Fin.ext (show k.val = k.val - 1 + 1 by omega)
          exact congrArg (internalVertex occ) hk_eq
      rw [hfilter, Finset.card_singleton]
  have hstub : (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
      internalVertex occ k ∈ endsGad occ (Sum.inr n)).card =
      if k.val = 0 then 7 - sOf occ.2 else 5 := by
    rw [card_filter_stubEnds_of_ne occ hs0 (internalVertex occ k)]
    have hcongr : (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
        internalVertex occ k =
            internalVertex occ (assignStub (sOf occ.2) (by omega) n) ∨
          internalVertex occ k =
            stubVertex occ ((stubEquiv occ).symm n)) =
        (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
          assignStub (sOf occ.2) (by omega) n = k) := by
      apply Finset.filter_congr
      intro n _
      constructor
      · rintro (h | h)
        · exact (internalVertex_inj occ h).symm
        · exfalso
          exact stubVertex_ne_internal occ _ k h.symm
      · intro h
        left
        rw [h]
    rw [hcongr]
    exact assignStub_fiber (sOf occ.2) _ h3 k
  rw [card_filter_sum, hstar, hstub]
  by_cases hk0 : k.val = 0
  · rw [if_pos hk0, if_pos hk0]
    omega
  · rw [if_neg hk0, if_neg hk0]

private lemma degree_internal_total {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2)) :
    (Finset.univ.filter fun e : (Σ o : Fin t × Fin 76, GadEdge o) =>
      internalVertex occ k ∈ endsA e).card = 6 := by
  rw [card_filter_sigma]
  have hterm : ∀ o : Fin t × Fin 76, o ≠ occ →
      (Finset.univ.filter fun e : GadEdge o =>
        internalVertex occ k ∈ endsA ⟨o, e⟩).card = 0 := by
    intro o ho
    have hempty : (Finset.univ.filter fun e : GadEdge o =>
        internalVertex occ k ∈ endsA ⟨o, e⟩) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro he
      have he2 : internalVertex occ k ∈ endsGad o e := he
      rcases endsGad_mem_cases o e _ he2 with ⟨j, hj⟩ | hj | ⟨k', hk'⟩
      · simp [internalVertex, terminalVertex] at hj
      · simp [internalVertex, wVertex] at hj
      · simp only [internalVertex, Sum.inr.inj_iff, Sigma.mk.inj_iff] at hk'
        obtain ⟨hocc, -⟩ := hk'
        exact ho hocc.symm
    rw [hempty, Finset.card_empty]
  have hcenter : (Finset.univ.filter fun e : GadEdge occ =>
      internalVertex occ k ∈ endsA ⟨occ, e⟩).card = 6 := by
    have hEq : (Finset.univ.filter fun e : GadEdge occ =>
        internalVertex occ k ∈ endsA ⟨occ, e⟩) =
        (Finset.univ.filter fun e : GadEdge occ =>
          internalVertex occ k ∈ endsGad occ e) := rfl
    rw [hEq]
    exact degree_internal_gadget occ k
  rw [Finset.sum_eq_single occ (fun o _ ho => hterm o ho)
    (fun hmem => absurd (Finset.mem_univ occ) hmem)]
  exact hcenter

/-! ### Incidence counts inside a gadget (`hres`) -/

private lemma starcard_eq_zero_of_not_internal {t : ℕ} (occ : Fin t × Fin 76)
    (v : Vt t) (hv : ∀ k, v ≠ internalVertex occ k) :
    (Finset.univ.filter fun e : Fin (sOf occ.2 - 1) =>
      v ∈ endsGad occ (Sum.inl e)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  have he2 := (Finset.mem_filter.mp he).2
  rw [endsGad_inl] at he2
  unfold starEnds at he2
  rw [Sym2.mem_iff] at he2
  rcases he2 with he2 | he2
  · exact hv _ he2
  · exact hv _ he2

private lemma stubcard_of_ne {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 ≠ 0) (v : Vt t) (hv : ∀ k, v ≠ internalVertex occ k) :
    (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
      v ∈ endsGad occ (Sum.inr n)).card = stubCount occ v := by
  rw [card_filter_stubEnds_of_ne occ h v]
  have hcongr : (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
      v = internalVertex occ (assignStub (sOf occ.2) (by omega) n) ∨
        v = stubVertex occ ((stubEquiv occ).symm n)) =
      (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
        stubVertex occ ((stubEquiv occ).symm n) = v) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro (hh | hh)
      · exact absurd hh (hv _)
      · exact hh.symm
    · intro hh
      exact Or.inr hh.symm
  rw [hcongr, card_filter_equiv_symm (stubEquiv occ) (fun x => stubVertex occ x = v),
    card_filter_stubVertex]

private lemma incidence_gadget {t : ℕ} (occ : Fin t × Fin 76) (v : Vt t) :
    (((Finset.univ.filter fun e : GadEdge occ =>
      v ∈ endsGad occ e).card : ℕ) : ZMod 6) = sTerm occ v := by
  cases v with
  | inl p =>
    obtain ⟨b, j⟩ := p
    have hv : ∀ k, (Sum.inl (b, j) : Vt t) ≠ internalVertex occ k :=
      fun k => by simp [internalVertex]
    have hstub : (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
        Sum.inl (b, j) ∈ endsGad occ (Sum.inr n)).card =
        stubCount occ (Sum.inl (b, j)) := by
      by_cases h0 : sOf occ.2 = 0
      · exact card_filter_stubEnds_of_eq_zero occ h0 _
      · exact stubcard_of_ne occ h0 _ hv
    rw [card_filter_sum, starcard_eq_zero_of_not_internal occ _ hv, hstub,
      Nat.cast_add, Nat.cast_zero, zero_add, cast_stubCount]
  | inr q =>
    cases q with
    | inl u =>
      cases u
      have hv : ∀ k, (Sum.inr (Sum.inl ()) : Vt t) ≠ internalVertex occ k :=
        fun k => by simp [internalVertex]
      have hstub : (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
          Sum.inr (Sum.inl ()) ∈ endsGad occ (Sum.inr n)).card =
          stubCount occ (Sum.inr (Sum.inl ())) := by
        by_cases h0 : sOf occ.2 = 0
        · exact card_filter_stubEnds_of_eq_zero occ h0 _
        · exact stubcard_of_ne occ h0 _ hv
      rw [card_filter_sum, starcard_eq_zero_of_not_internal occ _ hv, hstub,
        Nat.cast_add, Nat.cast_zero, zero_add, cast_stubCount]
    | inr r =>
      obtain ⟨o, k⟩ := r
      by_cases ho : o = occ
      · subst ho
        show (((Finset.univ.filter fun e : GadEdge o =>
          internalVertex o k ∈ endsGad o e).card : ℕ) : ZMod 6) =
          sTerm o (internalVertex o k)
        rw [degree_internal_gadget o k]
        show ((6 : ℕ) : ZMod 6) = 0
        decide
      · have hempty : (Finset.univ.filter fun e : GadEdge occ =>
            Sum.inr (Sum.inr ⟨o, k⟩) ∈ endsGad occ e) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro he
          rcases endsGad_mem_cases occ e _ he with ⟨j, hj⟩ | hj | ⟨k', hk'⟩
          · simp [terminalVertex] at hj
          · simp [wVertex] at hj
          · simp only [internalVertex, Sum.inr.inj_iff, Sigma.mk.inj_iff] at hk'
            obtain ⟨hocc, -⟩ := hk'
            exact ho hocc
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        rfl

/-! ### Gadget edge sets in the abstract edge type, disjointness -/

private noncomputable def gadgetEdges {t : ℕ} (occ : Fin t × Fin 76) :
    Finset (Σ o : Fin t × Fin 76, GadEdge o) :=
  Finset.univ.image (Sigma.mk occ)

private lemma gadgetEdges_disjoint {t : ℕ} {occ occ' : Fin t × Fin 76}
    (h : occ ≠ occ') : Disjoint (gadgetEdges occ) (gadgetEdges occ') := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [gadgetEdges, Finset.mem_image, Finset.mem_univ, true_and] at he he'
  obtain ⟨g, rfl⟩ := he
  obtain ⟨g', hg'⟩ := he'
  exact h (Sigma.mk.inj_iff.mp hg').1.symm

private lemma gadgetEdges_propagation {t : ℕ} (occ : Fin t × Fin 76)
    (F : Finset (Σ o : Fin t × Fin 76, GadEdge o))
    (hFdiv : ∀ v, 6 ∣ (F.filter fun e => v ∈ endsA e).card) :
    gadgetEdges occ ⊆ F ∨ Disjoint (gadgetEdges occ) F := by
  by_cases hex : ∃ e ∈ gadgetEdges occ, e ∈ F
  · left
    obtain ⟨e0, he0mem, he0F⟩ := hex
    simp only [gadgetEdges, Finset.mem_image, Finset.mem_univ, true_and] at he0mem
    obtain ⟨g0, rfl⟩ := he0mem
    intro e' he'
    simp only [gadgetEdges, Finset.mem_image, Finset.mem_univ, true_and] at he'
    obtain ⟨g', rfl⟩ := he'
    by_cases h0 : sOf occ.2 = 0
    · cases g0 with
      | inl k =>
        exfalso
        have := k.isLt
        omega
      | inr n0 =>
        cases g' with
        | inl k =>
          exfalso
          have := k.isLt
          omega
        | inr n1 =>
          have hnn : n0 = n1 := by
            apply Fin.ext
            have h1 : n0.val < 1 := val_lt_one_of_fin_ite_eq_zero h0 n0
            have h2 : n1.val < 1 := val_lt_one_of_fin_ite_eq_zero h0 n1
            omega
          subst hnn
          exact he0F
    · have hall : ∀ k : Fin (sOf occ.2),
          (∃ e ∈ F, internalVertex occ k ∈ endsA e) →
          ∀ e', internalVertex occ k ∈ endsA e' → e' ∈ F := by
        intro k hk e' he'
        obtain ⟨e, heF, hexk⟩ := hk
        exact eq_all_of_mem_of_deg6_gen endsA (internalVertex occ k)
          (degree_internal_total occ k) F hFdiv e heF hexk
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩)
      have htouch : ∀ g : GadEdge occ, ∃ k, internalVertex occ k ∈ endsGad occ g := by
        intro g
        cases g with
        | inl kk =>
          exact ⟨⟨0, by have := kk.isLt; omega⟩, by
            rw [endsGad_inl]
            unfold starEnds
            rw [Sym2.mem_iff]
            exact Or.inl rfl⟩
        | inr n =>
          rw [endsGad_inr]
          unfold stubEnds
          rw [dif_neg h0]
          exact ⟨assignStub (sOf occ.2) (by omega) (Fin.cast (if_neg h0) n), by
            rw [Sym2.mem_iff]
            exact Or.inl rfl⟩
      have hstar_mem_center : ∀ t : Fin (sOf occ.2 - 1),
          internalVertex occ ⟨0, by omega⟩ ∈ endsGad occ (Sum.inl t) := by
        intro t
        rw [endsGad_inl]
        unfold starEnds
        rw [Sym2.mem_iff]
        exact Or.inl rfl
      have hstar_mem_leaf : ∀ (k : Fin (sOf occ.2)) (_hk : 1 ≤ k.val)
          (t : Fin (sOf occ.2 - 1)), t.val + 1 = k.val →
          internalVertex occ k ∈ endsGad occ (Sum.inl t) := by
        intro k _hk t ht
        rw [endsGad_inl]
        unfold starEnds
        rw [Sym2.mem_iff]
        exact Or.inr (congrArg (internalVertex occ) (Fin.ext ht.symm))
      obtain ⟨k0, hk0⟩ := htouch g0
      have hallk : ∀ k : Fin (sOf occ.2), ∃ e ∈ F, internalVertex occ k ∈ endsA e := by
        intro k
        by_cases hk0z : k0.val = 0
        · by_cases hkz : k.val = 0
          · have hkk : k = k0 := Fin.ext (show k.val = k0.val by omega)
            subst hkk
            exact ⟨⟨occ, g0⟩, he0F, hk0⟩
          · refine ⟨⟨occ, Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩⟩, ?_, ?_⟩
            · exact hall k0 ⟨⟨occ, g0⟩, he0F, hk0⟩ _ (by
                show internalVertex occ k0 ∈
                  endsGad occ (Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩)
                rw [show internalVertex occ k0 =
                    internalVertex occ ⟨0, by omega⟩ from
                    congrArg (internalVertex occ) (Fin.ext hk0z)]
                exact hstar_mem_center _)
            · show internalVertex occ k ∈
                endsGad occ (Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩)
              exact hstar_mem_leaf k (by omega) _ (show k.val - 1 + 1 = k.val by omega)
        · have hk01 : 1 ≤ k0.val := by omega
          have hstar0F : (⟨occ, Sum.inl ⟨k0.val - 1, by have := k0.isLt; omega⟩⟩ :
              Σ o : Fin t × Fin 76, GadEdge o) ∈ F := by
            exact hall k0 ⟨⟨occ, g0⟩, he0F, hk0⟩ _ (by
              show internalVertex occ k0 ∈
                endsGad occ (Sum.inl ⟨k0.val - 1, by have := k0.isLt; omega⟩)
              exact hstar_mem_leaf k0 hk01 _ (show k0.val - 1 + 1 = k0.val by omega))
          have hwit0 : ∃ e ∈ F, internalVertex occ ⟨0, by omega⟩ ∈ endsA e :=
            ⟨⟨occ, Sum.inl ⟨k0.val - 1, by have := k0.isLt; omega⟩⟩, hstar0F,
              hstar_mem_center _⟩
          by_cases hkz : k.val = 0
          · obtain ⟨e, heF, he⟩ := hwit0
            have hkk : k = ⟨0, by omega⟩ := Fin.ext hkz
            exact ⟨e, heF, by rw [hkk]; exact he⟩
          · refine ⟨⟨occ, Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩⟩, ?_, ?_⟩
            · exact hall ⟨0, by omega⟩ hwit0 _ (by
                show internalVertex occ ⟨0, by omega⟩ ∈
                  endsGad occ (Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩)
                exact hstar_mem_center _)
            · show internalVertex occ k ∈
                endsGad occ (Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩)
              exact hstar_mem_leaf k (by omega) _ (show k.val - 1 + 1 = k.val by omega)
      obtain ⟨k', hk'⟩ := htouch g'
      exact hall k' (hallk k') _ hk'
  · right
    rw [Finset.disjoint_left]
    intro e he heF
    exact hex ⟨e, he, heF⟩

/-! ### `sTerm` is zero-sumfree, abstract assembly -/

private lemma zeroSumFree_sTerm_of_seqS {t : ℕ} (hs : ZeroSumFree seqS) :
    ZeroSumFree (sTerm (t := t)) := by
  intro T hT hsum
  obtain ⟨p, hp⟩ := hT
  classical
  set Tb := T.filter (fun q => q.1 = p.1) with hTb
  have hpTb : p ∈ Tb := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hIbne : (Tb.image Prod.snd).Nonempty :=
    ⟨p.2, Finset.mem_image.mpr ⟨p, hpTb, rfl⟩⟩
  have hsumIb : (∑ i ∈ Tb.image Prod.snd, seqSp i) = 0 := by
    funext j
    have hcoord : (∑ occ ∈ T, sTerm occ) (terminalVertex p.1 j) = 0 := by
      rw [hsum]
      rfl
    rw [Finset.sum_apply] at hcoord
    have hval : ∀ occ : Fin t × Fin 76,
        sTerm occ (terminalVertex p.1 j) =
          if occ.1 = p.1 then seqSp occ.2 j else 0 := fun occ => rfl
    rw [Finset.sum_congr rfl (fun q _ => hval q)] at hcoord
    rw [← Finset.sum_filter] at hcoord
    have hinj : ∀ a ∈ Tb, ∀ b ∈ Tb, Prod.snd a = Prod.snd b → a = b := by
      intro a ha b hb hab
      simp only [hTb, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    rw [← hTb] at hcoord
    have hchan : (∑ i ∈ Tb.image Prod.snd, seqSp i j) =
        ∑ q ∈ Tb, seqSp q.2 j := Finset.sum_image hinj
    rw [Finset.sum_apply, hchan]
    exact hcoord
  exact (zeroSumFree_seqSp hs) _ hIbne hsumIb

private lemma card_filter_gadgetEdges {t : ℕ} (occ : Fin t × Fin 76) (v : Vt t) :
    ((gadgetEdges occ).filter fun e => v ∈ endsA e).card =
      (Finset.univ.filter fun g : GadEdge occ => v ∈ endsGad occ g).card := by
  have hinj : Function.Injective
      (Sigma.mk occ : GadEdge occ → Σ o : Fin t × Fin 76, GadEdge o) := by
    intro a b hab
    obtain ⟨-, hab2⟩ := Sigma.mk.inj_iff.mp hab
    exact eq_of_heq hab2
  have hEq : (gadgetEdges occ).filter (fun e => v ∈ endsA e) =
      (Finset.univ.filter fun g : GadEdge occ => v ∈ endsGad occ g).image
        (Sigma.mk occ) := by
    ext e
    constructor
    · intro he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp he1
      exact Finset.mem_image.mpr ⟨g,
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, he2⟩, rfl⟩
    · intro he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
      · exact (Finset.mem_filter.mp hg).2
  rw [hEq, Finset.card_image_of_injective _ hinj]

private lemma not_exists_div_abstract {t : ℕ} (hs : ZeroSumFree seqS) :
    ¬ ∃ F : Finset (Σ o : Fin t × Fin 76, GadEdge o), F.Nonempty ∧
      ∀ v : Vt t, 6 ∣ (F.filter fun e => v ∈ endsA e).card := by
  intro hF
  obtain ⟨F, hFne, hFdiv⟩ := hF
  have hsub : F ⊆ Finset.univ.biUnion (gadgetEdges (t := t)) := by
    intro e _
    obtain ⟨occ, g⟩ := e
    exact Finset.mem_biUnion.mpr ⟨occ, Finset.mem_univ occ,
      Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
  exact noDiv_of_gadgets_gen endsA sTerm (zeroSumFree_sTerm_of_seqS hs) gadgetEdges
    (fun i j hij => gadgetEdges_disjoint hij)
    (fun F' i hFdiv' => gadgetEdges_propagation i F' hFdiv')
    (fun i v => by rw [card_filter_gadgetEdges]; exact incidence_gadget i v)
    ⟨F, hFne, hsub, hFdiv⟩

/-! ### Transport to `Fin (44t+1)` / `Fin (221t)` -/

private lemma exists_LMG_i_of_seqS_zeroSumFree {t : ℕ} (hs : ZeroSumFree seqS) :
    ∃ G : LMG (44 * t + 1) (221 * t), ¬ G.HasDivSubgraph 6 := by
  classical
  refine ⟨⟨fun e => Sym2.map (equivVt t) (endsA ((equivA t).symm e)), ?_⟩, ?_⟩
  · intro e hd
    obtain ⟨occ, g, hx⟩ : ∃ occ g, (equivA t).symm e = ⟨occ, g⟩ := ⟨_, _, rfl⟩
    rw [hx] at hd
    have hnot : ¬ (endsA ⟨occ, g⟩).IsDiag := endsGad_not_isDiag occ g
    have hmap : (Sym2.map (equivVt t) (endsA ⟨occ, g⟩)).IsDiag ↔
        (endsA ⟨occ, g⟩).IsDiag := by
      induction (endsA ⟨occ, g⟩) using Sym2.inductionOn with
      | _ a b =>
        show (Sym2.mk ((equivVt t) a) ((equivVt t) b)).IsDiag ↔
          (Sym2.mk a b).IsDiag
        rw [Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff]
        exact (equivVt t).apply_eq_iff_eq
    exact hnot (hmap.mp hd)
  · intro hdiv
    obtain ⟨F, hFne, hFdiv⟩ := hdiv
    apply not_exists_div_abstract hs
    refine ⟨F.image (equivA t).symm, Finset.image_nonempty.mpr hFne, ?_⟩
    intro v
    have hcard : (F.filter fun e : Fin (221 * t) =>
        (equivVt t) v ∈ Sym2.map (equivVt t) (endsA ((equivA t).symm e))).card =
        ((F.image (equivA t).symm).filter fun e : (Σ o : Fin t × Fin 76, GadEdge o) =>
          v ∈ endsA e).card := by
      refine Finset.card_bij' (fun e _ => (equivA t).symm e)
        (fun e _ => (equivA t) e) ?_ ?_ ?_ ?_
      · intro e he
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨e, (Finset.mem_filter.mp he).1, rfl⟩, ?_⟩
        have he2 := (Finset.mem_filter.mp he).2
        obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.mp he2
        have hxv2 : x = v := (equivVt t).injective hxv
        subst hxv2
        exact hx
      · intro e he
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · obtain ⟨f, hfF, hfe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
          rw [← hfe]
          simpa using hfF
        · refine Sym2.mem_map.mpr ⟨v, ?_, rfl⟩
          rw [Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp he).2
      · intro e _
        simp
      · intro e _
        simp
    have hd6 := hFdiv ((equivVt t) v)
    unfold LMG.deg at hd6
    rw [← hcard]
    exact hd6

/-- `ZeroSumFree seqS` (platform-Proved `seqS_zeroSumFree` e9216c54; no local
module in this workspace and `Challenge.lean` does not define `seqS`).
This is the single remaining `sorry` of this module. -/
private lemma seqS_zeroSumFree_open : ZeroSumFree seqS := seqS_zeroSumFree

/-- Component (i) of Theorem 3: for every `t ≥ 1` there is a loopless
multigraph on `44t+1` vertices with `221t` edges and no nontrivial
6-divisible subgraph. -/
theorem comp_i_lmg (t : ℕ) (ht : 1 ≤ t) :
    ∃ G : LMG (44 * t + 1) (221 * t), ¬ G.HasDivSubgraph 6 :=
  exists_LMG_i_of_seqS_zeroSumFree seqS_zeroSumFree_open

/-! Component (ii) of Ning2026AFK.thm_3: for every `t ≥ 1` there is a simple
graph on `Fin (471 * t + 1)` vertices with `2356 * t` edges and no nontrivial
6-divisible subgraph.

Construction (paper, Section 4, component (ii)): terminals are
`Fin (15 * t + 1)` (15 per copy plus a shared apex `w`); each of the
`76 * t` occurrences of the zero-sumfree sequence `seqS` (concatenated over
`t` disjoint blocks) is realised by a gadget on 6 new vertices forming a
path, with 26 terminal edges (residues at terminals given by `seqS`, padding
to reach degree 6 at every gadget vertex) and 5 path edges: 31 edges per
gadget, `76 * 31 * t = 2356 * t` edges, `15 * t + 1 + 6 * 76 * t = 471 * t + 1`
vertices. Every gadget vertex has degree exactly 6, so a 6-divisible edge
set containing one gadget edge contains the whole gadget (propagation along
the path); counting at terminals then gives a zero-sum subsequence of
`seqS`, impossible. -/

private lemma seqS_weight_le : ∀ i, (∑ j, (seqS i j).val) ≤ 26 := by decide

private lemma seqS_support_le :
    ∀ i, (Finset.univ.filter fun j => seqS i j ≠ 0).card ≤ 6 := by decide

/-- `t` copies of a sequence in `(ZMod 6)^15` on disjoint coordinate blocks
of `(ZMod 6)^(15 * t)`. -/
private def concatSeq (t : ℕ) (s : Fin 76 → (Fin 15 → ZMod 6)) :
    (Fin t × Fin 76) → (Fin (t * 15) → ZMod 6) :=
  fun p v => if (finProdFinEquiv.symm v).1 = p.1 then
    s p.2 (finProdFinEquiv.symm v).2 else 0

private lemma zeroSumFree_concatSeq {t : ℕ} {s : Fin 76 → (Fin 15 → ZMod 6)}
    (hs : ZeroSumFree s) : ZeroSumFree (concatSeq t s) := by
  intro T hT hsum
  obtain ⟨p, hp⟩ := hT
  classical
  set Tb := T.filter (fun q => q.1 = p.1) with hTb
  have hpTb : p ∈ Tb := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hTbne : Tb.Nonempty := ⟨p, hpTb⟩
  set Ib := Tb.image Prod.snd with hIb
  have hIbne : Ib.Nonempty := ⟨p.2, Finset.mem_image.mpr ⟨p, hpTb, rfl⟩⟩
  have hsumIb : (∑ i ∈ Ib, s i) = 0 := by
    funext j
    have hcoord : (∑ q ∈ T, concatSeq t s q) (finProdFinEquiv (p.1, j)) = 0 := by
      rw [hsum]; rfl
    rw [Finset.sum_apply] at hcoord
    have hval : ∀ q : Fin t × Fin 76,
        concatSeq t s q (finProdFinEquiv (p.1, j)) =
          if q.1 = p.1 then s q.2 j else 0 := by
      intro q
      unfold concatSeq
      rw [Equiv.symm_apply_apply]
      by_cases h : q.1 = p.1
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (fun hh => h hh.symm), if_neg h]
    rw [Finset.sum_congr rfl (fun q _ => hval q)] at hcoord
    rw [← Finset.sum_filter] at hcoord
    have hinj : ∀ a ∈ Tb, ∀ b ∈ Tb, Prod.snd a = Prod.snd b → a = b := by
      intro a ha b hb hab
      simp only [hTb, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    rw [← hTb] at hcoord
    have hchan : (∑ i ∈ Ib, s i j) = ∑ q ∈ Tb, s q.2 j :=
      Finset.sum_image hinj
    rw [Finset.sum_apply, hchan]
    exact hcoord
  exact hs Ib hIbne hsumIb

/-- Extended term on `Fin (15 * t + 1)` terminals: `concatSeq` on the first
`15 * t` coordinates, `0` at the extra vertex `w = ⟨15 * t, _⟩`. -/
private def extTerm {t : ℕ} (occ : Fin t × Fin 76) : Fin (15 * t + 1) → ZMod 6 :=
  fun c => if h : c.val < 15 * t then
    concatSeq t seqS occ ⟨c.val, by omega⟩
  else 0

private lemma zeroSumFree_extTerm {t : ℕ} (hs : ZeroSumFree seqS) :
    ZeroSumFree (fun occ : Fin t × Fin 76 => extTerm occ) := by
  intro T hT hsum
  apply zeroSumFree_concatSeq hs T hT
  funext j
  have hc_lt : j.val < 15 * t + 1 := by
    have hj := j.isLt
    have hh : 15 * t = t * 15 := by ring
    omega
  have hsumc := congrFun hsum ⟨j.val, hc_lt⟩
  rw [Finset.sum_apply] at hsumc ⊢
  have hterm : ∀ occ ∈ T, extTerm occ ⟨j.val, hc_lt⟩ = concatSeq t seqS occ j := by
    intro occ _
    have hlt : (⟨j.val, hc_lt⟩ : Fin (15 * t + 1)).val < 15 * t := by
      have hj := j.isLt
      simp only [Nat.mul_comm t 15] at hj
      exact hj
    unfold extTerm
    rw [dif_pos hlt]
  rw [Finset.sum_congr rfl hterm] at hsumc
  simp only [Pi.zero_apply] at hsumc ⊢
  exact hsumc

/-! ### Abstract gadget-selection lemma (generalised to an arbitrary
vertex type `V`)

Edges are an abstract type `α` with `ends : α → Sym2 V`. Gadgets `E i` are
pairwise disjoint, their mod-6 incidence counts are the terms `s i` of a
zero-sumfree sequence, and every 6-divisible edge set contains each gadget
wholly or not at all (`hprop`). Then no nonempty 6-divisible edge set inside
the union of the gadgets exists. -/
private lemma noDiv_of_gadgets {V α ι : Type*} [DecidableEq V] [DecidableEq α]
    [Fintype ι]
    (ends : α → Sym2 V) (s : ι → (V → ZMod 6)) (hs : ZeroSumFree s)
    (E : ι → Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hprop : ∀ (F : Finset α) i, F ⊆ Finset.univ.biUnion E →
      (∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card) →
      E i ⊆ F ∨ Disjoint (E i) F)
    (hres : ∀ i v, (((E i).filter fun e => v ∈ ends e).card : ZMod 6) = s i v) :
    ¬ ∃ F : Finset α, F.Nonempty ∧ F ⊆ Finset.univ.biUnion E ∧
      ∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card := by
  classical
  rintro ⟨F, hFne, hFsub, hFdiv⟩
  set sel := Finset.univ.filter (fun i => E i ⊆ F) with hsel
  have hFunion : F = sel.biUnion E := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (hFsub he)
      rcases hprop F i hFsub hFdiv with hsub | hdis
      · exact Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩, hei⟩
      · exact absurd he (Finset.disjoint_left.mp hdis hei)
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hi).2 hei
  have hsum0 : ∑ i ∈ sel, s i = 0 := by
    funext v
    have hcast : (((F.filter fun e => v ∈ ends e).card : ℕ) : ZMod 6) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 6).mpr (hFdiv v)
    have hfilter : F.filter (fun e => v ∈ ends e) =
        sel.biUnion (fun i => (E i).filter fun e => v ∈ ends e) := by
      ext e
      constructor
      · intro he
        have heF : e ∈ F := (Finset.mem_filter.mp he).1
        rw [hFunion] at heF
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heF
        exact Finset.mem_biUnion.mpr ⟨i, hi,
          Finset.mem_filter.mpr ⟨hei, (Finset.mem_filter.mp he).2⟩⟩
      · intro he
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_filter.mpr ⟨by
          rw [hFunion]
          exact Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp hei).1⟩,
          (Finset.mem_filter.mp hei).2⟩
    have hcard : (F.filter fun e => v ∈ ends e).card =
        ∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card := by
      rw [hfilter, Finset.card_biUnion]
      intro i _ j _ hij
      exact (hdisj i j hij).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hsumv : (∑ i ∈ sel, s i) v = 0 := by
      rw [Finset.sum_apply]
      have h1 : (∑ i ∈ sel, s i v) =
          ((∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card : ℕ) : ZMod 6) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ => (hres i v).symm)
      rw [h1, ← hcard]
      exact hcast
    exact hsumv
  by_cases hselne : sel.Nonempty
  · exact hs sel hselne hsum0
  · rw [Finset.not_nonempty_iff_eq_empty] at hselne
    rw [hFunion, hselne] at hFne
    simp at hFne

/-! ### The assignment of terminal slots to targets

Each occurrence needs 26 terminal edges whose residue counts at the
`15 * t` coordinate terminals are given by `seqS` (the apex `w` collects the
padding remainder), at most 6 edges at any terminal, and at most one edge
per gadget vertex at any terminal (simplicity). Slot `q` is assigned to
gadget vertex `binIi q`, depending only on `q % 6`; targets are listed in
contiguous blocks of length `cnt c ≤ 6` per terminal `c` (cumulative-count
construction), so equal targets occupy an interval of length `< 6` and
hence lie in distinct residue classes mod 6, i.e. distinct gadget vertices.
-/

/-- Terminal-edge capacities per gadget vertex in component (ii):
endpoints of the 6-path get `5`, inner vertices get `4`. -/
private def capIi (j : Fin 6) : ℕ := if j.val = 0 ∨ j.val = 5 then 5 else 4

/-- Slot-to-gadget-vertex pattern by residue mod 6 (residue classes have
sizes `5,5,4,4,4,4`, matching `capIi`). -/
private def binIi (q : Fin 26) : Fin 6 :=
  match q.val % 6 with
  | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4

private lemma binIi_cap : ∀ j, (Finset.univ.filter fun q => binIi q = j).card =
    capIi j := by decide

private lemma binIi_inj_mod : ∀ q1 q2 : Fin 26, binIi q1 = binIi q2 →
    q1.val % 6 = q2.val % 6 := by decide

/-- Block decomposition of a coordinate terminal `c.val < 15 * t`. -/
private def bkOf {t : ℕ} (c : Fin (15 * t + 1)) (h : c.val < 15 * t) :
    Fin t × Fin 15 :=
  finProdFinEquiv.symm ⟨c.val, by omega⟩

/-- Desired terminal-edge counts for one occurrence: `seqS` values in its
own block, plus 6 at chosen zero coordinates (residue unchanged), plus the
remainder `(26 - wt) % 6` at the apex `w`. -/
private def cntOf {t : ℕ} (occ : Fin t × Fin 76) (Z' : Finset (Fin 15))
    (wt : ℕ) (c : Fin (15 * t + 1)) : ℕ :=
  if h : c.val < 15 * t then
    if (bkOf c h).1 = occ.1 then
      (seqS occ.2 (bkOf c h).2).val + (if (bkOf c h).2 ∈ Z' then 6 else 0)
    else 0
  else (26 - wt) % 6

/-- Counts extended by zero outside `Fin (15 * t + 1)`. -/
private def cntN {t : ℕ} (cnt : Fin (15 * t + 1) → ℕ) (n : ℕ) : ℕ :=
  if h : n < 15 * t + 1 then cnt ⟨n, h⟩ else 0

/-- Prefix sums of the counts. -/
private def prefSum {t : ℕ} (cnt : Fin (15 * t + 1) → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, cntN cnt k

private lemma cntN_of_lt {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (c : Fin (15 * t + 1)) : cntN cnt c.val = cnt c := by
  simp [cntN, c.isLt]

private lemma prefSum_succ {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ} (n : ℕ) :
    prefSum cnt (n + 1) = prefSum cnt n + cntN cnt n := by
  simp [prefSum, Finset.sum_range_succ]

private lemma prefSum_mono {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ} {m n : ℕ}
    (h : m ≤ n) : prefSum cnt m ≤ prefSum cnt n := by
  unfold prefSum
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx h)))
    (fun i _ _ => Nat.zero_le _)

private lemma prefSum_top {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 26) : prefSum cnt (15 * t + 1) = 26 := by
  unfold prefSum
  rw [← hsum]
  have hcc : (∑ c, cnt c) = ∑ c : Fin (15 * t + 1), cntN cnt c.val :=
    Finset.sum_congr rfl fun c _ => (cntN_of_lt c).symm
  rw [hcc, Fin.sum_univ_eq_sum_range]

private lemma exists_lt_of_lt_sum {f : ℕ → ℕ} :
    ∀ {q c : ℕ}, q < (∑ k ∈ Finset.range c, f k) →
      ∃ m < c, q < (∑ k ∈ Finset.range m, f k) + f m := by
  intro q c
  induction c with
  | zero =>
      intro h
      simp only [Finset.range_zero, Finset.sum_empty] at h
      exact absurd h (Nat.not_lt_zero q)
  | succ c ih =>
      intro h
      rw [Finset.sum_range_succ] at h
      by_cases hq : q < (∑ k ∈ Finset.range c, f k)
      · obtain ⟨m, hm1, hm2⟩ := ih hq
        exact ⟨m, by omega, hm2⟩
      · exact ⟨c, by omega, by omega⟩

private lemma exists_lt {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 26) (q : ℕ) (hq : q < 26) :
    ∃ n, q < prefSum cnt n + cntN cnt n := by
  refine ⟨15 * t, ?_⟩
  have hp := hq.trans_eq (prefSum_top hsum).symm
  rw [prefSum_succ] at hp
  exact hp

private lemma find_le {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 26) (q : ℕ) (hq : q < 26) :
    Nat.find (exists_lt hsum q hq) ≤ 15 * t := by
  by_contra hc
  have hp := hq.trans_eq (prefSum_top hsum).symm
  rw [prefSum_succ] at hp
  exact hc (Nat.find_min' (exists_lt hsum q hq) hp)

/-- The `q`-th target in the cumulative-count enumeration. -/
private def tgtDef {t : ℕ} (cnt : Fin (15 * t + 1) → ℕ)
    (hsum : (∑ c, cnt c) = 26) (q : Fin 26) : Fin (15 * t + 1) :=
  ⟨Nat.find (exists_lt hsum q.val q.isLt),
    by have h := find_le hsum q.val q.isLt; omega⟩

private lemma tgtDef_iff {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 26) (q : Fin 26) (c : Fin (15 * t + 1)) :
    tgtDef cnt hsum q = c ↔
      prefSum cnt c.val ≤ q.val ∧ q.val < prefSum cnt c.val + cnt c := by
  have hcntN : cntN cnt c.val = cnt c := cntN_of_lt c
  constructor
  · intro h
    have hval : Nat.find (exists_lt hsum q.val q.isLt) = c.val :=
      congrArg Fin.val h
    have hspec := Nat.find_spec (exists_lt hsum q.val q.isLt)
    rw [hval, hcntN] at hspec
    refine ⟨?_, hspec⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨m, hm1, hm2⟩ := exists_lt_of_lt_sum (f := cntN cnt) hlt
    have hle := Nat.find_min' (exists_lt hsum q.val q.isLt) hm2
    rw [hval] at hle
    omega
  · intro h
    apply Fin.ext
    show Nat.find (exists_lt hsum q.val q.isLt) = c.val
    apply le_antisymm
    · by_contra hc
      exact hc (Nat.find_min' _ (by rw [hcntN]; exact h.2))
    · by_contra hc
      have hlt := Nat.lt_of_not_le hc
      have hspec := Nat.find_spec (exists_lt hsum q.val q.isLt)
      have hle1 : prefSum cnt (Nat.find (exists_lt hsum q.val q.isLt)) +
          cntN cnt (Nat.find (exists_lt hsum q.val q.isLt)) =
          prefSum cnt (Nat.find (exists_lt hsum q.val q.isLt) + 1) :=
        (prefSum_succ _).symm
      have hle2 := prefSum_mono (cnt := cnt)
        (m := Nat.find (exists_lt hsum q.val q.isLt) + 1) (n := c.val) (by omega)
      omega

private lemma tgtDef_count {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 26) (c : Fin (15 * t + 1)) :
    (Finset.univ.filter (fun q : Fin 26 => tgtDef cnt hsum q = c)).card =
      cnt c := by
  have hP26 : prefSum cnt c.val + cnt c ≤ 26 := by
    have h1 : prefSum cnt c.val + cnt c = prefSum cnt (c.val + 1) := by
      rw [prefSum_succ, cntN_of_lt]
    rw [h1]
    have h2 := prefSum_mono (cnt := cnt) (m := c.val + 1) (n := 15 * t + 1)
      (by have hc := c.isLt; omega)
    rwa [prefSum_top hsum] at h2
  have hcard : (Finset.univ.filter (fun q : Fin 26 => tgtDef cnt hsum q = c)).card =
      (Finset.Ico (prefSum cnt c.val) (prefSum cnt c.val + cnt c)).card := by
    apply Finset.card_bij (fun q _ => q.val)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [tgtDef_iff hsum] at hq
      exact Finset.mem_Ico.mpr hq
    · intro q1 _ q2 _ h
      exact Fin.ext h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨⟨n, by omega⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tgtDef_iff hsum _ _).mpr hn⟩
  rw [hcard]
  simp [Nat.card_Ico]

private lemma tgtDef_distinct {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 26) (hle : ∀ c, cnt c ≤ 6) (j : Fin 6)
    (c : Fin (15 * t + 1)) (q1 q2 : Fin 26)
    (hbin1 : binIi q1 = j) (hbin2 : binIi q2 = j)
    (ht1 : tgtDef cnt hsum q1 = c) (ht2 : tgtDef cnt hsum q2 = c) :
    q1 = q2 := by
  have hres := binIi_inj_mod q1 q2 (by rw [hbin1, hbin2])
  rw [tgtDef_iff hsum] at ht1 ht2
  have hle6 := hle c
  apply Fin.ext
  omega

/-- For each occurrence, suitable terminal-edge counts exist: residues given
by `seqS`, total 26, each at most 6. -/
private lemma exists_cnt {t : ℕ} (occ : Fin t × Fin 76) :
    ∃ cnt : Fin (15 * t + 1) → ℕ, (∑ c, cnt c) = 26 ∧ (∀ c, cnt c ≤ 6) ∧
      (∀ c, c.val < 15 * t → ((cnt c : ℕ) : ZMod 6) = extTerm occ c) := by
  have hvcast : ∀ a : ZMod 6, ((a.val : ℕ) : ZMod 6) = a := by intro a; simp
  have h6 : ((6 : ℕ) : ZMod 6) = 0 := by decide
  have hvlt : ∀ a : ZMod 6, a.val ≤ 5 := by decide
  set wt := ∑ j, (seqS occ.2 j).val with hwtdef
  have hwt : wt ≤ 26 := seqS_weight_le occ.2
  set Z := Finset.univ.filter (fun j => seqS occ.2 j = 0) with hZdef
  have hZcard : 9 ≤ Z.card := by
    have h1 := seqS_support_le occ.2
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 15))) (p := fun j => seqS occ.2 j = 0)
    rw [← hZdef] at h2
    simp only [Finset.card_univ, Fintype.card_fin, ne_eq] at h1 h2
    omega
  obtain ⟨Z', hZ'sub, hZ'card⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (26 - wt) / 6) (by omega)
  refine ⟨cntOf occ Z' wt, ?_, ?_, ?_⟩
  · -- total count is 26
    have hdm : (26 - wt) / 6 * 6 + (26 - wt) % 6 = 26 - wt :=
      by omega
    have hG : (fun y : Fin (t * 15) =>
        if (finProdFinEquiv.symm y).1 = occ.1 then
          (seqS occ.2 (finProdFinEquiv.symm y).2).val +
            (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
        else 0) =
        (fun y : Fin (t * 15) =>
          if (finProdFinEquiv.symm y).1 = occ.1 then
            (seqS occ.2 (finProdFinEquiv.symm y).2).val +
              (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
          else 0) := rfl
    have step1 : ∀ x : Fin (15 * t), cntOf occ Z' wt (Fin.castSucc x) =
        (fun y : Fin (t * 15) =>
          if (finProdFinEquiv.symm y).1 = occ.1 then
            (seqS occ.2 (finProdFinEquiv.symm y).2).val +
              (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
          else 0) (finCongr (show 15 * t = t * 15 by ring) x) := by
      intro x
      unfold cntOf bkOf
      rw [dif_pos (show (Fin.castSucc x).val < 15 * t from x.isLt)]
      rfl
    have hlast : cntOf occ Z' wt (Fin.last (15 * t)) = (26 - wt) % 6 := by
      unfold cntOf
      rw [dif_neg (by simp)]
    have step4 : ∀ p : Fin t × Fin 15,
        (fun y : Fin (t * 15) =>
          if (finProdFinEquiv.symm y).1 = occ.1 then
            (seqS occ.2 (finProdFinEquiv.symm y).2).val +
              (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
          else 0) (finProdFinEquiv p) =
          (if p.1 = occ.1 then
            (seqS occ.2 p.2).val + (if p.2 ∈ Z' then 6 else 0) else 0) := by
      intro p
      show (if (finProdFinEquiv.symm (finProdFinEquiv p)).1 = occ.1 then
          (seqS occ.2 (finProdFinEquiv.symm (finProdFinEquiv p)).2).val +
            (if (finProdFinEquiv.symm (finProdFinEquiv p)).2 ∈ Z' then 6 else 0)
        else 0) = _
      rw [Equiv.symm_apply_apply]
    have step5 : (∑ p : Fin t × Fin 15,
        (if p.1 = occ.1 then
          (seqS occ.2 p.2).val + (if p.2 ∈ Z' then 6 else 0) else 0)) =
        ∑ j, ((seqS occ.2 j).val + (if j ∈ Z' then 6 else 0)) := by
      rw [Fintype.sum_prod_type]
      calc (∑ a : Fin t, ∑ j : Fin 15,
            (if (a, j).1 = occ.1 then
              (seqS occ.2 (a, j).2).val + (if (a, j).2 ∈ Z' then 6 else 0)
            else 0))
          = ∑ j : Fin 15,
            (if (occ.1, j).1 = occ.1 then
              (seqS occ.2 (occ.1, j).2).val + (if (occ.1, j).2 ∈ Z' then 6 else 0)
            else 0) := by
            apply Finset.sum_eq_single occ.1
            · intro a _ ha
              apply Finset.sum_eq_zero
              intro j _
              rw [if_neg ha]
            · simp
        _ = ∑ j, ((seqS occ.2 j).val + (if j ∈ Z' then 6 else 0)) :=
            Finset.sum_congr rfl (fun j _ => if_pos rfl)
    have step6 : (∑ j, ((seqS occ.2 j).val + (if j ∈ Z' then 6 else 0))) =
        wt + 6 * ((26 - wt) / 6) := by
      rw [Finset.sum_add_distrib, ← hwtdef, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, hZ'card, smul_eq_mul, mul_comm]
    calc (∑ c, cntOf occ Z' wt c)
        = (∑ x : Fin (15 * t), cntOf occ Z' wt (Fin.castSucc x)) +
            cntOf occ Z' wt (Fin.last (15 * t)) :=
          Fin.sum_univ_castSucc _
      _ = (∑ y : Fin (t * 15), (fun y : Fin (t * 15) =>
            if (finProdFinEquiv.symm y).1 = occ.1 then
              (seqS occ.2 (finProdFinEquiv.symm y).2).val +
                (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
            else 0) y) + (26 - wt) % 6 := by
          rw [hlast]
          exact congrArg (· + (26 - wt) % 6)
            (Fintype.sum_equiv (finCongr (show 15 * t = t * 15 by ring)) _ _ step1)
      _ = (∑ p : Fin t × Fin 15, (fun y : Fin (t * 15) =>
            if (finProdFinEquiv.symm y).1 = occ.1 then
              (seqS occ.2 (finProdFinEquiv.symm y).2).val +
                (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
            else 0) (finProdFinEquiv p)) + (26 - wt) % 6 := by
          exact congrArg (· + (26 - wt) % 6) (Equiv.sum_comp finProdFinEquiv _).symm
      _ = (∑ j, ((seqS occ.2 j).val + (if j ∈ Z' then 6 else 0))) +
            (26 - wt) % 6 := by
          exact congrArg (· + (26 - wt) % 6)
            ((Finset.sum_congr rfl (fun p _ => step4 p)).trans step5)
      _ = 26 := by rw [step6]; omega
  · -- each count at most 6
    intro c
    unfold cntOf
    by_cases hc : c.val < 15 * t
    · rw [dif_pos hc]
      by_cases hb : (bkOf c hc).1 = occ.1
      · rw [if_pos hb]
        by_cases hj : (bkOf c hc).2 ∈ Z'
        · rw [if_pos hj]
          have h0 : seqS occ.2 (bkOf c hc).2 = 0 :=
            (Finset.mem_filter.mp (hZ'sub hj)).2
          rw [h0]
          decide
        · rw [if_neg hj]
          have hv := hvlt (seqS occ.2 (bkOf c hc).2)
          omega
      · rw [if_neg hb]
        norm_num
    · rw [dif_neg hc]
      have hmod := Nat.mod_lt (26 - wt) (show 0 < 6 by norm_num)
      omega
  · -- residues at coordinate terminals
    intro c hc
    have hext : extTerm occ c =
        if (bkOf c hc).1 = occ.1 then seqS occ.2 (bkOf c hc).2 else 0 := by
      unfold extTerm concatSeq bkOf
      rw [dif_pos hc] <;> rfl
    have hcnt : cntOf occ Z' wt c =
        if (bkOf c hc).1 = occ.1 then
          (seqS occ.2 (bkOf c hc).2).val + (if (bkOf c hc).2 ∈ Z' then 6 else 0)
        else 0 := by
      unfold cntOf
      rw [dif_pos hc]
    rw [hcnt, hext]
    by_cases hb : (bkOf c hc).1 = occ.1
    · rw [if_pos hb, if_pos hb]
      by_cases hj : (bkOf c hc).2 ∈ Z' <;> simp [hj, hvcast, h6] <;> decide
    · rw [if_neg hb, if_neg hb]
      simp

/-- The full assignment: counts, target function and slot pattern with all
required properties. -/
private lemma exists_assignment (t : ℕ) :
    ∃ (cnt : (Fin t × Fin 76) → Fin (15 * t + 1) → ℕ)
      (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6),
      (∀ j, (Finset.univ.filter fun q => bin q = j).card = capIi j) ∧
      (∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1)) (q₁ q₂ : Fin 26),
        bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c → q₁ = q₂) ∧
      (∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)),
        (Finset.univ.filter fun q => tgt occ q = c).card = cnt occ c) ∧
      (∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)), c.val < 15 * t →
        ((cnt occ c : ℕ) : ZMod 6) = extTerm occ c) ∧
      (∀ occ, (∑ c, cnt occ c) = 26) ∧ (∀ occ c, cnt occ c ≤ 6) := by
  have hex : ∀ occ, ∃ cnt : Fin (15 * t + 1) → ℕ, (∑ c, cnt c) = 26 ∧
      (∀ c, cnt c ≤ 6) ∧
      (∀ c, c.val < 15 * t → ((cnt c : ℕ) : ZMod 6) = extTerm occ c) :=
    fun occ => exists_cnt occ
  choose cnt hcntsum hcntle hcntcast using hex
  refine ⟨cnt, fun occ q => tgtDef (cnt occ) (hcntsum occ) q, binIi, binIi_cap,
    ?_, ?_, hcntcast, hcntsum, hcntle⟩
  · intro occ j c q₁ q₂ hb1 ht1 hb2 ht2
    exact tgtDef_distinct (hcntsum occ) (hcntle occ) j c q₁ q₂ hb1 hb2 ht1 ht2
  · intro occ c
    exact tgtDef_count (hcntsum occ) c

/-! ### The gadget graph on the sum vertex type

Vertex type: `15 * t + 1` terminals (`15 * t` coordinates plus the apex
`w`) plus 6 gadget vertices per occurrence. Adjacency: terminal edges from
the assignment, plus the path `0 - 1 - 2 - 3 - 4 - 5` inside each occurrence.
-/

private abbrev Vii (t : ℕ) : Type :=
  Fin (15 * t + 1) ⊕ (Fin t × Fin 76 × Fin 6)

private def vTerm {t : ℕ} (c : Fin (15 * t + 1)) : Vii t := Sum.inl c

private def vGad {t : ℕ} (occ : Fin t × Fin 76) (j : Fin 6) : Vii t :=
  Sum.inr (occ.1, occ.2, j)

private def gadAdjIi {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1))
    (bin : Fin 26 → Fin 6) : Vii t → Vii t → Prop := fun a b =>
  (∃ occ j c q, a = vTerm c ∧ b = vGad occ j ∧ bin q = j ∧ tgt occ q = c) ∨
  (∃ occ j c q, b = vTerm c ∧ a = vGad occ j ∧ bin q = j ∧ tgt occ q = c) ∨
  (∃ occ j k, a = vGad occ j ∧ b = vGad occ k ∧
    (j.val + 1 = k.val ∨ k.val + 1 = j.val))

private def gadGraphIi {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1))
    (bin : Fin 26 → Fin 6) : SimpleGraph (Vii t) where
  Adj := gadAdjIi tgt bin
  symm := by
    constructor
    intro a b h
    rcases h with ⟨occ, j, c, q, rfl, rfl, h1, h2⟩ | ⟨occ, j, c, q, rfl, rfl, h1, h2⟩ |
      ⟨occ, j, k, rfl, rfl, h1⟩
    · exact Or.inr (Or.inl ⟨occ, j, c, q, rfl, rfl, h1, h2⟩)
    · exact Or.inl ⟨occ, j, c, q, rfl, rfl, h1, h2⟩
    · exact Or.inr (Or.inr ⟨occ, k, j, rfl, rfl, h1.symm⟩)
  loopless := by
    constructor
    intro a h
    rcases h with ⟨occ, j, c, q, ha, hb, -, -⟩ | ⟨occ, j, c, q, hb, ha, -, -⟩ |
      ⟨occ, j, k, ha, hb, h1⟩
    · have hcontra : vTerm c = vGad occ j := ha.symm.trans hb
      simp [vTerm, vGad] at hcontra
    · have hcontra : vTerm c = vGad occ j := hb.symm.trans ha
      simp [vTerm, vGad] at hcontra
    · have hjk : j.val = k.val := by
        have h3 : vGad occ j = vGad occ k := ha.symm.trans hb
        simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at h3
        exact congrArg Fin.val h3.2.2
      rcases h1 with h1 | h1 <;> omega

private lemma adj_vGadIi {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1))
    (bin : Fin 26 → Fin 6) (occ : Fin t × Fin 76) (j : Fin 6) (a : Vii t) :
    (gadGraphIi tgt bin).Adj (vGad occ j) a ↔
      (∃ q, bin q = j ∧ a = vTerm (tgt occ q)) ∨
      (∃ k, (j.val + 1 = k.val ∨ k.val + 1 = j.val) ∧ a = vGad occ k) := by
  constructor
  · intro h
    rcases h with ⟨occ', j', c, q, ha, hb, hbin, htgt⟩ | ⟨occ', j', c, q, hb, ha, hbin, htgt⟩ |
      ⟨occ', j', k, ha, hb, hpath⟩
    · simp [vTerm, vGad] at ha
    · apply Or.inl
      have hocc : occ' = occ := by
        have := ha
        simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at this
        exact Prod.ext this.1.symm this.2.1.symm
      have hj : j' = j := by
        have := ha
        simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at this
        exact this.2.2.symm
      refine ⟨q, by rw [hj] at hbin; exact hbin, ?_⟩
      rw [hb, ← hocc, htgt]
    · apply Or.inr
      have hocc : occ' = occ := by
        have := ha
        simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at this
        exact Prod.ext this.1.symm this.2.1.symm
      have hj : j' = j := by
        have := ha
        simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at this
        exact this.2.2.symm
      refine ⟨k, by rwa [hj] at hpath, ?_⟩
      rw [hb, hocc]
  · rintro (⟨q, hbin, rfl⟩ | ⟨k, hpath, rfl⟩)
    · exact Or.inr (Or.inl ⟨occ, j, tgt occ q, q, rfl, rfl, hbin, rfl⟩)
    · exact Or.inr (Or.inr ⟨occ, j, k, rfl, rfl, hpath⟩)

private lemma adj_vTermIi {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1))
    (bin : Fin 26 → Fin 6) (c : Fin (15 * t + 1)) (a : Vii t) :
    (gadGraphIi tgt bin).Adj (vTerm c) a ↔
      ∃ occ j q, bin q = j ∧ tgt occ q = c ∧ a = vGad occ j := by
  constructor
  · intro h
    rcases h with ⟨occ, j, c', q, ha, hb, hbin, htgt⟩ | ⟨occ, j, c', q, hb, ha, hbin, htgt⟩ |
      ⟨occ, j, k, ha, hb, -⟩
    · have hc : c' = c := by
        have := ha
        simp only [vTerm, Sum.inl.injEq] at this
        exact this.symm
      exact ⟨occ, j, q, hbin, by rw [htgt, hc], hb⟩
    · simp [vTerm, vGad] at ha
    · simp [vTerm, vGad] at ha
  · rintro ⟨occ, j, q, hbin, htgt, rfl⟩
    exact Or.inl ⟨occ, j, c, q, rfl, rfl, hbin, htgt⟩

/-- Number of neighbours of a gadget vertex in component (ii) is `6`,
assuming the slot capacities and simplicity (pairwise distinct terminal
edges at each gadget vertex). -/
private lemma degree_vGadIi {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1))
    (bin : Fin 26 → Fin 6)
    (hcap : ∀ j, (Finset.univ.filter fun q => bin q = j).card = capIi j)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    [DecidableRel (gadGraphIi tgt bin).Adj] (occ : Fin t × Fin 76) (j : Fin 6) :
    (gadGraphIi tgt bin).degree (vGad occ j) = 6 := by
  classical
  have hneigh : (gadGraphIi tgt bin).neighborFinset (vGad occ j) =
      ((Finset.univ.filter fun q => bin q = j).image (fun q => vTerm (tgt occ q))) ∪
      ((Finset.univ.filter fun k : Fin 6 => j.val + 1 = k.val ∨ k.val + 1 = j.val).image
        (fun k : Fin 6 => vGad occ k)) := by
    ext a
    simp only [SimpleGraph.mem_neighborFinset, adj_vGadIi, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨q, hbin, rfl⟩ | ⟨k, hpath, rfl⟩)
      · exact Or.inl ⟨q, hbin, rfl⟩
      · exact Or.inr ⟨k, hpath, rfl⟩
    · rintro (⟨q, hbin, rfl⟩ | ⟨k, hpath, rfl⟩)
      · exact Or.inl ⟨q, hbin, rfl⟩
      · exact Or.inr ⟨k, hpath, rfl⟩
  rw [SimpleGraph.degree, hneigh]
  have hdisj : Disjoint
      ((Finset.univ.filter fun q => bin q = j).image (fun q => vTerm (tgt occ q)))
      ((Finset.univ.filter fun k : Fin 6 => j.val + 1 = k.val ∨ k.val + 1 = j.val).image
        (fun k : Fin 6 => vGad occ k)) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hx2
    simp [vTerm, vGad] at hk
  rw [Finset.card_union_of_disjoint hdisj]
  have hcard1 : ((Finset.univ.filter fun q => bin q = j).image
      (fun q => vTerm (tgt occ q))).card = capIi j := by
    have hinj : Set.InjOn (fun q => vTerm (tgt occ q))
        (Finset.univ.filter fun q => bin q = j) := by
      intro q₁ hq₁ q₂ hq₂ hqq
      have hq₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2
      have hq₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2
      have heq : tgt occ q₁ = tgt occ q₂ := by
        have hh := hqq
        simp only [vTerm, Sum.inl.injEq] at hh
        exact hh
      exact hdist occ j (tgt occ q₂) q₁ q₂ hq₁ heq hq₂ rfl
    rw [Finset.card_image_of_injOn hinj, hcap j]
  have hcard2 : ((Finset.univ.filter fun k : Fin 6 => j.val + 1 = k.val ∨
        k.val + 1 = j.val).image (fun k : Fin 6 => vGad occ k)).card =
      (Finset.univ.filter fun k : Fin 6 => j.val + 1 = k.val ∨
        k.val + 1 = j.val).card := by
    apply Finset.card_image_of_injOn
    intro k₁ _ k₂ _ hkk
    have := hkk
    simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.2.2
  rw [hcard1, hcard2]
  fin_cases j <;> decide

/-- Cardinality of the vertex type of component (ii). -/
private lemma card_Vii (t : ℕ) : Fintype.card (Vii t) = 471 * t + 1 := by
  simp only [Vii, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### Gadget edge sets, propagation, counting -/

private lemma sym2_exists {V : Type*} (z : Sym2 V) : ∃ a b, s(a, b) = z :=
  Sym2.inductionOn z (fun a b => ⟨a, b, rfl⟩)

private lemma sym2_swap {V : Type*} (a b : V) : s(a, b) = s(b, a) :=
  Sym2.eq_swap

private lemma sym2_map_equiv_left {V W : Type*} (e : V ≃ W) (z : Sym2 W) :
    Sym2.map e (Sym2.map e.symm z) = z := by
  obtain ⟨a, b, rfl⟩ := sym2_exists z
  rw [Sym2.map_mk, Sym2.map_mk]
  simp

private lemma sym2_map_injective {V W : Type*} {f : V → W}
    (hf : Function.Injective f) : Function.Injective (Sym2.map f) := by
  intro z1 z2 h
  obtain ⟨a, b, rfl⟩ := sym2_exists z1
  obtain ⟨c, d, rfl⟩ := sym2_exists z2
  have h' : s(f a, f b) = s(f c, f d) := h
  rw [Sym2.eq, Sym2.rel_iff] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2]
    exact sym2_swap _ _

private lemma mem_map_iff {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (v : V) (z : Sym2 V) : f v ∈ Sym2.map f z ↔ v ∈ z := by
  obtain ⟨a, b, rfl⟩ := sym2_exists z
  show f v ∈ s(f a, f b) ↔ v ∈ s(a, b)
  simp only [Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (hf h)
    · exact Or.inr (hf h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Terminal edges of one gadget. -/
private def Eterm {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1))
    (bin : Fin 26 → Fin 6) (occ : Fin t × Fin 76) : Finset (Sym2 (Vii t)) :=
  Finset.univ.image (fun q => s(vTerm (tgt occ q), vGad occ (bin q)))

/-- Path edges of one gadget. -/
private def Epath {t : ℕ} (occ : Fin t × Fin 76) : Finset (Sym2 (Vii t)) :=
  Finset.univ.image (fun j : Fin 5 =>
    s(vGad occ ⟨j.val, by have h := j.isLt; omega⟩,
      vGad occ ⟨j.val + 1, by have h := j.isLt; omega⟩))

/-- All edges of one gadget (26 terminal edges + 5 path edges). -/
private def Egad {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1))
    (bin : Fin 26 → Fin 6) (occ : Fin t × Fin 76) : Finset (Sym2 (Vii t)) :=
  Eterm tgt bin occ ∪ Epath occ

/-- All gadget edges. -/
private def allEdges {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1))
    (bin : Fin 26 → Fin 6) : Finset (Sym2 (Vii t)) :=
  Finset.univ.biUnion (Egad tgt bin)

private lemma eTerm_inj {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    (occ : Fin t × Fin 76) :
    Function.Injective (fun q => s(vTerm (tgt occ q), vGad occ (bin q))) := by
  intro q1 q2 h
  have h' : s(vTerm (tgt occ q1), vGad occ (bin q1)) =
      s(vTerm (tgt occ q2), vGad occ (bin q2)) := h
  rw [Sym2.eq, Sym2.rel_iff] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [vTerm, Sum.inl.injEq] at h1
    simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at h2
    exact hdist occ (bin q1) (tgt occ q1) q1 q2 rfl rfl h2.2.2.symm h1.symm
  · simp [vTerm, vGad] at h1

private lemma ePath_inj {t : ℕ} (occ : Fin t × Fin 76) :
    Function.Injective (fun j : Fin 5 =>
      s(vGad occ ⟨j.val, by have h := j.isLt; omega⟩,
        vGad occ ⟨j.val + 1, by have h := j.isLt; omega⟩)) := by
  intro j1 j2 h
  have h' : s(vGad occ ⟨j1.val, by have h := j1.isLt; omega⟩,
        vGad occ ⟨j1.val + 1, by have h := j1.isLt; omega⟩) =
      s(vGad occ ⟨j2.val, by have h := j2.isLt; omega⟩,
        vGad occ ⟨j2.val + 1, by have h := j2.isLt; omega⟩) := h
  rw [Sym2.eq, Sym2.rel_iff] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at h1
    have e1 : j1.val = j2.val := congrArg (fun x : Fin 6 => x.val) h1.2.2
    exact Fin.ext e1
  · simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
    have e1 : j1.val = j2.val + 1 := congrArg (fun x : Fin 6 => x.val) h1.2.2
    have e2 : j1.val + 1 = j2.val := congrArg (fun x : Fin 6 => x.val) h2.2.2
    have hj1 := j1.isLt
    have hj2 := j2.isLt
    omega

private lemma eTerm_card {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    (occ : Fin t × Fin 76) : (Eterm tgt bin occ).card = 26 := by
  unfold Eterm
  rw [Finset.card_image_of_injective _ (eTerm_inj tgt bin hdist occ)]
  simp

private lemma ePath_card {t : ℕ} (occ : Fin t × Fin 76) :
    (Epath occ).card = 5 := by
  unfold Epath
  rw [Finset.card_image_of_injective _ (ePath_inj occ)]
  simp

private lemma eDisjoint {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (occ : Fin t × Fin 76) : Disjoint (Eterm tgt bin occ) (Epath occ) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp he2
  rw [Sym2.eq, Sym2.rel_iff] at hj
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [vTerm, vGad] at h1 h2

private lemma egad_card {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    (occ : Fin t × Fin 76) : (Egad tgt bin occ).card = 31 := by
  unfold Egad
  rw [Finset.card_union_of_disjoint (eDisjoint tgt bin occ),
    eTerm_card tgt bin hdist occ, ePath_card occ]

private lemma endpoints_classify {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (occ : Fin t × Fin 76) (e : Sym2 (Vii t)) (he : e ∈ Egad tgt bin occ)
    (v : Vii t) (hv : v ∈ e) :
    (∃ c, v = vTerm c) ∨ (∃ j, v = vGad occ j) := by
  unfold Egad at he
  rw [Finset.mem_union] at he
  rcases he with he | he
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

private lemma egad_exists_gad_endpoint {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (occ : Fin t × Fin 76) (e : Sym2 (Vii t)) (he : e ∈ Egad tgt bin occ) :
    ∃ j, vGad occ j ∈ e := by
  unfold Egad at he
  rw [Finset.mem_union] at he
  rcases he with he | he
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨_, Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨_, Sym2.mem_iff.mpr (Or.inl rfl)⟩

private lemma egad_disjoint {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (occ occ' : Fin t × Fin 76) (hne : occ ≠ occ') :
    Disjoint (Egad tgt bin occ) (Egad tgt bin occ') := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨j', hj'⟩ := egad_exists_gad_endpoint tgt bin occ' e he'
  rcases endpoints_classify tgt bin occ e he (vGad occ' j') hj' with ⟨c, hc⟩ | ⟨j, hj⟩
  · simp [vTerm, vGad] at hc
  · simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at hj
    exact hne (Prod.ext hj.1.symm hj.2.1.symm)

private lemma epath_mem_adj {t : ℕ} (occ : Fin t × Fin 76) (j k : Fin 6)
    (hadj : j.val + 1 = k.val ∨ k.val + 1 = j.val) :
    s(vGad occ j, vGad occ k) ∈ Epath occ := by
  unfold Epath
  rcases hadj with hk | hk
  · apply Finset.mem_image.mpr
    refine ⟨⟨j.val, by have hk2 := k.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    have hpair : (vGad occ ⟨j.val, by have hk2 := k.isLt; omega⟩,
        vGad occ ⟨j.val + 1, by have hk2 := k.isLt; omega⟩) =
        (vGad occ j, vGad occ k) :=
      Prod.ext (congrArg (vGad occ) (Fin.ext rfl)) (congrArg (vGad occ) (Fin.ext hk))
    exact congrArg (fun p : Vii t × Vii t => s(p.1, p.2)) hpair
  · apply Finset.mem_image.mpr
    refine ⟨⟨k.val, by have hk2 := j.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    have hpair : (vGad occ ⟨k.val, by have hk2 := j.isLt; omega⟩,
        vGad occ ⟨k.val + 1, by have hk2 := j.isLt; omega⟩) =
        (vGad occ k, vGad occ j) :=
      Prod.ext (congrArg (vGad occ) (Fin.ext rfl)) (congrArg (vGad occ) (Fin.ext hk))
    exact (congrArg (fun p : Vii t × Vii t => s(p.1, p.2)) hpair).trans (sym2_swap _ _)

private lemma egad_subset_edgeSet {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (occ : Fin t × Fin 76) :
    ((Egad tgt bin occ) : Set (Sym2 (Vii t))) ⊆ (gadGraphIi tgt bin).edgeSet := by
  intro e he
  have he' : e ∈ Egad tgt bin occ := Finset.mem_coe.mp he
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  rw [SimpleGraph.mem_edgeSet]
  unfold Egad at he'
  rw [Finset.mem_union] at he'
  rcases he' with he' | he'
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.mp he'
    rw [Sym2.eq, Sym2.rel_iff] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨occ, bin q, tgt occ q, q, rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨occ, bin q, tgt occ q, q, rfl, rfl, rfl, rfl⟩)
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp he'
    rw [Sym2.eq, Sym2.rel_iff] at hj
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨occ, ⟨j.val, by have h := j.isLt; omega⟩,
        ⟨j.val + 1, by have h := j.isLt; omega⟩, rfl, rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨occ, ⟨j.val + 1, by have h := j.isLt; omega⟩,
        ⟨j.val, by have h := j.isLt; omega⟩, rfl, rfl, Or.inr rfl⟩)

private lemma edgeSet_subset_allEdges {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6) :
    (gadGraphIi tgt bin).edgeSet ⊆ ((allEdges tgt bin) : Set (Sym2 (Vii t))) := by
  intro e he
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  rw [SimpleGraph.mem_edgeSet] at he
  apply Finset.mem_coe.mpr
  apply Finset.mem_biUnion.mpr
  rcases he with ⟨occ, j, c, q, rfl, rfl, hbin, htgt⟩ |
    ⟨occ, j, c, q, rfl, rfl, hbin, htgt⟩ | ⟨occ, j, k, rfl, rfl, hpath⟩
  · refine ⟨occ, Finset.mem_univ occ, ?_⟩
    unfold Egad
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨q, Finset.mem_univ q, ?_⟩
    rw [hbin, htgt]
  · refine ⟨occ, Finset.mem_univ occ, ?_⟩
    unfold Egad
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨q, Finset.mem_univ q, ?_⟩
    rw [hbin, htgt]
    exact sym2_swap _ _
  · refine ⟨occ, Finset.mem_univ occ, ?_⟩
    unfold Egad
    apply Finset.mem_union_right
    exact epath_mem_adj occ j k hpath

private lemma allEdges_coe {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6) :
    ((allEdges tgt bin) : Set (Sym2 (Vii t))) = (gadGraphIi tgt bin).edgeSet := by
  apply Set.Subset.antisymm _ (edgeSet_subset_allEdges tgt bin)
  intro e he
  have he' : e ∈ allEdges tgt bin := Finset.mem_coe.mp he
  obtain ⟨occ, -, heocc⟩ := Finset.mem_biUnion.mp he'
  exact egad_subset_edgeSet tgt bin occ (Finset.mem_coe.mpr heocc)

private lemma inc_card {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hcap : ∀ j, (Finset.univ.filter fun q => bin q = j).card = capIi j)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    (occ : Fin t × Fin 76) (j : Fin 6) :
    ((allEdges tgt bin).filter (fun e => vGad occ j ∈ e)).card = 6 := by
  classical
  have hIncEq : (allEdges tgt bin).filter (fun e => vGad occ j ∈ e) =
      ((gadGraphIi tgt bin).neighborFinset (vGad occ j)).image
        (fun y => s(vGad occ j, y)) := by
    ext e
    obtain ⟨a, b, rfl⟩ := sym2_exists e
    simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · intro h
      have hedge : s(a, b) ∈ (gadGraphIi tgt bin).edgeSet := by
        rw [← allEdges_coe]
        exact Finset.mem_coe.mpr h.1
      rw [SimpleGraph.mem_edgeSet] at hedge
      rw [Sym2.mem_iff] at h
      rcases h.2 with rfl | rfl
      · exact ⟨b, hedge, rfl⟩
      · exact ⟨a, (gadGraphIi tgt bin).adj_symm hedge, sym2_swap _ _⟩
    · intro h
      obtain ⟨y, hyadj, hyeq⟩ := h
      constructor
      · have hmem : s(vGad occ j, y) ∈ (gadGraphIi tgt bin).edgeSet :=
          (SimpleGraph.mem_edgeSet (gadGraphIi tgt bin)).mpr hyadj
        rw [← allEdges_coe] at hmem
        rw [← hyeq]
        exact Finset.mem_coe.mp hmem
      · rw [← hyeq]
        exact Sym2.mem_iff.mpr (Or.inl rfl)
  rw [hIncEq, Finset.card_image_of_injOn]
  · exact degree_vGadIi tgt bin hcap hdist occ j
  · intro y1 _ y2 _ h
    rw [Sym2.eq, Sym2.rel_iff] at h
    rcases h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1

private lemma inc_subset_of_mem {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (F : Finset (Sym2 (Vii t)))
    (hFsub : ∀ e ∈ F, e ∈ allEdges tgt bin)
    (hFdiv : ∀ v, 6 ∣ (F.filter (fun e => v ∈ e)).card)
    (x : Vii t) (hx6 : ((allEdges tgt bin).filter (fun e => x ∈ e)).card = 6)
    (e : Sym2 (Vii t)) (heF : e ∈ F) (hex : x ∈ e) :
    (allEdges tgt bin).filter (fun e => x ∈ e) ⊆ F := by
  have hsub : (F.filter (fun e => x ∈ e)) ⊆
      (allEdges tgt bin).filter (fun e => x ∈ e) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hFsub y hy.1, hy.2⟩
  have hle : (F.filter (fun e => x ∈ e)).card ≤ 6 := by
    have h := Finset.card_le_card hsub
    rwa [hx6] at h
  have hpos : 1 ≤ (F.filter (fun e => x ∈ e)).card :=
    Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hex⟩⟩
  obtain ⟨k, hk⟩ := hFdiv x
  have hcard : (F.filter (fun e => x ∈ e)).card = 6 := by omega
  have heq : F.filter (fun e => x ∈ e) =
      (allEdges tgt bin).filter (fun e => x ∈ e) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hx6, hcard])
  rw [← heq]
  exact Finset.filter_subset _ F

private lemma inc_all_of_incident {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hcap : ∀ j, (Finset.univ.filter fun q => bin q = j).card = capIi j)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    (F : Finset (Sym2 (Vii t)))
    (hFsub : ∀ e ∈ F, e ∈ allEdges tgt bin)
    (hFdiv : ∀ v, 6 ∣ (F.filter (fun e => v ∈ e)).card)
    (occ : Fin t × Fin 76) (j0 : Fin 6)
    (hj0 : ((allEdges tgt bin).filter (fun e => vGad occ j0 ∈ e)) ⊆ F) :
    ∀ j, ((allEdges tgt bin).filter (fun e => vGad occ j ∈ e)) ⊆ F := by
  have step : ∀ j k : Fin 6, (j.val + 1 = k.val ∨ k.val + 1 = j.val) →
      ((allEdges tgt bin).filter (fun e => vGad occ j ∈ e)) ⊆ F →
      ((allEdges tgt bin).filter (fun e => vGad occ k ∈ e)) ⊆ F := by
    intro j k hadj hjF
    have he0F : s(vGad occ j, vGad occ k) ∈ F := by
      apply hjF
      rw [Finset.mem_filter]
      constructor
      · apply Finset.mem_biUnion.mpr
        exact ⟨occ, Finset.mem_univ occ,
          Finset.mem_union_right _ (epath_mem_adj occ j k hadj)⟩
      · exact Sym2.mem_iff.mpr (Or.inl rfl)
    exact inc_subset_of_mem tgt bin F hFsub hFdiv (vGad occ k)
      (inc_card tgt bin hcap hdist occ k) _ he0F
      (Sym2.mem_iff.mpr (Or.inr rfl))
  have up : ∀ n : ℕ, ∀ i : Fin 6, i.val = j0.val + n →
      ((allEdges tgt bin).filter (fun e => vGad occ i ∈ e)) ⊆ F := by
    intro n
    induction n with
    | zero =>
        intro i hi
        have hEq : i = j0 := Fin.ext (by omega)
        subst hEq
        exact hj0
    | succ n ih =>
        intro i hi
        have hlt := i.isLt
        exact step ⟨j0.val + n, by omega⟩ i (Or.inl hi.symm)
          (ih ⟨j0.val + n, by omega⟩ rfl)
  have down : ∀ n : ℕ, ∀ i : Fin 6, j0.val = i.val + n →
      ((allEdges tgt bin).filter (fun e => vGad occ i ∈ e)) ⊆ F := by
    intro n
    induction n with
    | zero =>
        intro i hi
        have hEq : i = j0 := Fin.ext (by omega)
        subst hEq
        exact hj0
    | succ n ih =>
        intro i hi
        have hlt := i.isLt
        have hj0lt := j0.isLt
        exact step ⟨i.val + 1, by omega⟩ i
          (Or.inr (by show i.val + 1 = i.val + 1; rfl))
          (ih ⟨i.val + 1, by omega⟩ (by show j0.val = i.val + 1 + n; omega))
  intro j
  rcases le_total j.val j0.val with hle | hle
  · exact down (j0.val - j.val) j (by omega)
  · exact up (j.val - j0.val) j (by omega)

private lemma egad_subset_of_incident {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (F : Finset (Sym2 (Vii t))) (occ : Fin t × Fin 76)
    (hall : ∀ j, ((allEdges tgt bin).filter (fun e => vGad occ j ∈ e)) ⊆ F)
    (e : Sym2 (Vii t)) (he : e ∈ Egad tgt bin occ) : e ∈ F := by
  obtain ⟨j, hj⟩ := egad_exists_gad_endpoint tgt bin occ e he
  apply hall j
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_biUnion.mpr ⟨occ, Finset.mem_univ occ, he⟩, hj⟩

/-- Propagation hypothesis for `noDiv_of_gadgets`: a 6-divisible edge set
inside the union of the gadgets contains each gadget wholly or not at all. -/
private lemma hprop_gad {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hcap : ∀ j, (Finset.univ.filter fun q => bin q = j).card = capIi j)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    (F : Finset (Sym2 (Vii t)))
    (hFsub : ∀ e ∈ F, e ∈ allEdges tgt bin)
    (hFdiv : ∀ v, 6 ∣ (F.filter (fun e => v ∈ e)).card)
    (occ : Fin t × Fin 76) :
    Egad tgt bin occ ⊆ F ∨ Disjoint (Egad tgt bin occ) F := by
  by_cases h : ∃ e, e ∈ Egad tgt bin occ ∧ e ∈ F
  · obtain ⟨e, he1, he2⟩ := h
    refine Or.inl (fun e' he' => ?_)
    obtain ⟨j0, hj0⟩ := egad_exists_gad_endpoint tgt bin occ e he1
    have hj0F := inc_subset_of_mem tgt bin F hFsub hFdiv (vGad occ j0)
      (inc_card tgt bin hcap hdist occ j0) e he2 hj0
    have hall := inc_all_of_incident tgt bin hcap hdist F hFsub hFdiv occ j0 hj0F
    exact egad_subset_of_incident tgt bin F occ hall e' he'
  · refine Or.inr ?_
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact h ⟨e, he1, he2⟩

/-- The incidence term of a gadget: `extTerm` at coordinate terminals, the
actual apex count at `w`, and `0` at gadget vertices (their gadget degree
is exactly 6). -/
private def termVec {t : ℕ} (cnt : (Fin t × Fin 76) → Fin (15 * t + 1) → ℕ)
    (occ : Fin t × Fin 76) (v : Vii t) : ZMod 6 :=
  match v with
  | Sum.inl c => if c.val < 15 * t then extTerm occ c else ((cnt occ c : ℕ) : ZMod 6)
  | Sum.inr _ => 0

private lemma zeroSumFree_termVec {t : ℕ}
    (cnt : (Fin t × Fin 76) → Fin (15 * t + 1) → ℕ) (hs : ZeroSumFree seqS) :
    ZeroSumFree (termVec cnt) := by
  intro T hT hsum
  apply zeroSumFree_extTerm hs T hT
  funext c
  have hcc := congrFun hsum (Sum.inl c)
  rw [Finset.sum_apply] at hcc ⊢
  simp only [Pi.zero_apply] at hcc ⊢
  by_cases hc : c.val < 15 * t
  · have hterm : ∀ i ∈ T, termVec cnt i (Sum.inl c) = extTerm i c := by
      intro i _
      show (if c.val < 15 * t then extTerm i c else ((cnt i c : ℕ) : ZMod 6)) = _
      rw [if_pos hc]
    rw [Finset.sum_congr rfl hterm] at hcc
    exact hcc
  · have h0 : ∀ i ∈ T, extTerm i c = 0 := by
      intro i _
      show (if h : c.val < 15 * t then concatSeq t seqS i ⟨c.val, by omega⟩
        else (0 : ZMod 6)) = 0
      rw [dif_neg hc]
    rw [Finset.sum_congr rfl h0]
    simp

/-- Residue counts of a gadget: at terminals they are `termVec`, at gadget
vertices the gadget degree is exactly 6, hence residue `0`. -/
private lemma egad_filter_card {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hcap : ∀ j, (Finset.univ.filter fun q => bin q = j).card = capIi j)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    (cnt : (Fin t × Fin 76) → Fin (15 * t + 1) → ℕ)
    (hcount : ∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)),
      (Finset.univ.filter fun q => tgt occ q = c).card = cnt occ c)
    (hcntcast : ∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)), c.val < 15 * t →
      ((cnt occ c : ℕ) : ZMod 6) = extTerm occ c)
    (occ : Fin t × Fin 76) (v : Vii t) :
    (((Egad tgt bin occ).filter (fun e => v ∈ e)).card : ZMod 6) =
      termVec cnt occ v := by
  have hcard : ((Egad tgt bin occ).filter (fun e => v ∈ e)).card =
      ((Eterm tgt bin occ).filter (fun e => v ∈ e)).card +
        ((Epath occ).filter (fun e => v ∈ e)).card := by
    unfold Egad
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint ((eDisjoint tgt bin occ).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  cases v with
  | inl c =>
    have hpath0 : (Epath occ).filter (fun e => Sum.inl c ∈ e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hve
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mem_iff] at hve
      rcases hve with h | h <;> simp [vTerm, vGad] at h
    have htermcard : ((Eterm tgt bin occ).filter (fun e => Sum.inl c ∈ e)).card =
        cnt occ c := by
      have hset : (Eterm tgt bin occ).filter (fun e => Sum.inl c ∈ e) =
          (Finset.univ.filter (fun q => tgt occ q = c)).image
            (fun q => s(vTerm (tgt occ q), vGad occ (bin q))) := by
        ext e
        constructor
        · intro he
          rw [Finset.mem_filter] at he
          obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp he.1
          rw [Sym2.mem_iff] at he
          rw [Finset.mem_image]
          rcases he.2 with h | h
          · simp only [vTerm, Sum.inl.injEq] at h
            exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, h.symm⟩, rfl⟩
          · simp [vTerm, vGad] at h
        · intro he
          rw [Finset.mem_image] at he
          obtain ⟨q, hq, rfl⟩ := he
          rw [Finset.mem_filter] at hq
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
          · rw [Sym2.mem_iff]
            exact Or.inl (by unfold vTerm; rw [hq.2])
      rw [hset, Finset.card_image_of_injOn (eTerm_inj tgt bin hdist occ).injOn,
        hcount occ c]
    by_cases hc : c.val < 15 * t
    · have htv : termVec cnt occ (Sum.inl c) = extTerm occ c := by
        show (if c.val < 15 * t then extTerm occ c
          else ((cnt occ c : ℕ) : ZMod 6)) = extTerm occ c
        rw [if_pos hc]
      rw [hcard, htermcard, hpath0, Finset.card_empty, add_zero, htv]
      exact hcntcast occ c hc
    · have htv : termVec cnt occ (Sum.inl c) = ((cnt occ c : ℕ) : ZMod 6) := by
        show (if c.val < 15 * t then extTerm occ c
          else ((cnt occ c : ℕ) : ZMod 6)) = _
        rw [if_neg hc]
      rw [hcard, htermcard, hpath0, Finset.card_empty, add_zero, htv]
  | inr p =>
    obtain ⟨b, i, j'⟩ := p
    show (((Egad tgt bin occ).filter (fun e => Sum.inr (b, i, j') ∈ e)).card :
      ZMod 6) = 0
    by_cases hocc : (b, i) = occ
    · subst hocc
      have hdec : ∀ j' : Fin 6,
          (Finset.univ.filter (fun k : Fin 5 =>
            k.val = j'.val ∨ k.val + 1 = j'.val)).card =
            (if j'.val = 0 ∨ j'.val = 5 then 1 else 2) := by decide
      have htermcard : ((Eterm tgt bin (b, i)).filter
          (fun e => Sum.inr (b, i, j') ∈ e)).card = capIi j' := by
        have hset : (Eterm tgt bin (b, i)).filter
            (fun e => Sum.inr (b, i, j') ∈ e) =
            (Finset.univ.filter (fun q => bin q = j')).image
              (fun q => s(vTerm (tgt (b, i) q), vGad (b, i) (bin q))) := by
          ext e
          constructor
          · intro he
            rw [Finset.mem_filter] at he
            obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp he.1
            rw [Sym2.mem_iff] at he
            rw [Finset.mem_image]
            rcases he.2 with h | h
            · simp [vTerm, vGad] at h
            · simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at h
              exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, h.2.2.symm⟩, rfl⟩
          · intro he
            rw [Finset.mem_image] at he
            obtain ⟨q, hq, rfl⟩ := he
            rw [Finset.mem_filter] at hq
            rw [Finset.mem_filter]
            refine ⟨?_, ?_⟩
            · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
            · rw [Sym2.mem_iff]
              refine Or.inr ?_
              simp [vGad, hq.2]
        rw [hset, Finset.card_image_of_injOn (eTerm_inj tgt bin hdist (b, i)).injOn,
          hcap j']
      have hpathcard : ((Epath (b, i)).filter
          (fun e => Sum.inr (b, i, j') ∈ e)).card =
          (if j'.val = 0 ∨ j'.val = 5 then 1 else 2) := by
        have hset2 : (Epath (b, i)).filter (fun e => Sum.inr (b, i, j') ∈ e) =
            (Finset.univ.filter (fun k : Fin 5 =>
              k.val = j'.val ∨ k.val + 1 = j'.val)).image
              (fun k : Fin 5 =>
                s(vGad (b, i) ⟨k.val, by have h := k.isLt; omega⟩,
                  vGad (b, i) ⟨k.val + 1, by have h := k.isLt; omega⟩)) := by
          ext e
          constructor
          · intro he
            rw [Finset.mem_filter] at he
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he.1
            rw [Sym2.mem_iff] at he
            rw [Finset.mem_image]
            rcases he.2 with h | h
            · simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at h
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k,
                Or.inl (congrArg Fin.val h.2.2).symm⟩, rfl⟩
            · simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at h
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k,
                Or.inr (congrArg Fin.val h.2.2).symm⟩, rfl⟩
          · intro he
            rw [Finset.mem_image] at he
            obtain ⟨k, hk, rfl⟩ := he
            rw [Finset.mem_filter] at hk
            rw [Finset.mem_filter]
            refine ⟨?_, ?_⟩
            · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
            · rw [Sym2.mem_iff]
              rcases hk.2 with hk2 | hk2
              · exact Or.inl (congrArg Sum.inr
                  (Prod.ext rfl (Prod.ext rfl (Fin.ext hk2.symm))))
              · exact Or.inr (congrArg Sum.inr
                  (Prod.ext rfl (Prod.ext rfl (Fin.ext hk2.symm))))
        rw [hset2, Finset.card_image_of_injOn (ePath_inj (b, i)).injOn]
        exact hdec j'
      rw [hcard, htermcard, hpathcard]
      fin_cases j' <;> simp [capIi] <;> decide
    · have hempty : (Egad tgt bin occ).filter
          (fun e => Sum.inr (b, i, j') ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hve
        rcases endpoints_classify tgt bin occ e he (Sum.inr (b, i, j')) hve with
          ⟨c, hc⟩ | ⟨j, hj⟩
        · simp [vTerm, vGad] at hc
        · simp only [vGad, Sum.inr.injEq, Prod.mk.injEq] at hj
          exact hocc (Prod.ext hj.1 hj.2.1)
      rw [hempty]
      simp

/-- Generalized `k`-divisible subgraph predicate for graphs on an arbitrary
vertex type (the platform predicate is stated only for `Fin n` vertices). -/
private def SimpleHasDivSubgraphGen {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.Nonempty ∧
    ∀ v, k ∣ (F.filter fun e => v ∈ e).card

private lemma noDiv_gadGraphIi {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hcap : ∀ j, (Finset.univ.filter fun q => bin q = j).card = capIi j)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂)
    (cnt : (Fin t × Fin 76) → Fin (15 * t + 1) → ℕ)
    (hcount : ∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)),
      (Finset.univ.filter fun q => tgt occ q = c).card = cnt occ c)
    (hcntcast : ∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)), c.val < 15 * t →
      ((cnt occ c : ℕ) : ZMod 6) = extTerm occ c) :
    ¬ SimpleHasDivSubgraphGen (gadGraphIi tgt bin) 6 := by
  rintro ⟨F, hFsub, hFne, hFdiv⟩
  have hFall : ∀ e ∈ F, e ∈ allEdges tgt bin := by
    intro e he
    have h1 : e ∈ (gadGraphIi tgt bin).edgeSet :=
      hFsub (Finset.mem_coe.mpr he)
    rw [← allEdges_coe] at h1
    exact Finset.mem_coe.mp h1
  exact noDiv_of_gadgets (fun e => e) (termVec cnt)
    (zeroSumFree_termVec cnt seqS_zeroSumFree) (Egad tgt bin)
    (fun i j hij => egad_disjoint tgt bin i j hij)
    (fun F' i hF'sub hF'div =>
      hprop_gad tgt bin hcap hdist F' (fun e he => hF'sub he) hF'div i)
    (fun occ v => egad_filter_card tgt bin hcap hdist cnt hcount hcntcast occ v)
    ⟨F, hFne, fun e he => hFall e he, hFdiv⟩

private lemma edgeSet_ncard_gad {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 26 → Fin (15 * t + 1)) (bin : Fin 26 → Fin 6)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 6) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 26), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c →
      q₁ = q₂) :
    (gadGraphIi tgt bin).edgeSet.ncard = 2356 * t := by
  rw [← allEdges_coe, Set.ncard_coe_finset]
  unfold allEdges
  rw [Finset.card_biUnion (fun i _ j _ hij => egad_disjoint tgt bin i j hij),
    Finset.sum_congr rfl (fun occ _ => egad_card tgt bin hdist occ),
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul]
  ring

/-! ### Transport to `Fin (471 * t + 1)` -/

/-- Transport a simple graph along an equivalence of vertex types. -/
private def transportGraph {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    SimpleGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := by
    constructor
    intro x y h
    exact G.adj_symm h
  loopless := by
    constructor
    intro x h
    exact G.loopless.1 _ h

private lemma transport_edgeSet {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    (transportGraph e G).edgeSet = Sym2.map e '' G.edgeSet := by
  ext z
  obtain ⟨a, b, rfl⟩ := sym2_exists z
  simp only [SimpleGraph.mem_edgeSet, Set.mem_image]
  constructor
  · intro h
    refine ⟨s(e.symm a, e.symm b), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet]
      exact h
    · show Sym2.map e s(e.symm a, e.symm b) = s(a, b)
      simp
  · rintro ⟨w, hw, hw2⟩
    obtain ⟨c, d, rfl⟩ := sym2_exists w
    have hmap : s(e c, e d) = s(a, b) := hw2
    rw [SimpleGraph.mem_edgeSet] at hw
    rw [Sym2.eq, Sym2.rel_iff] at hmap
    show G.Adj (e.symm a) (e.symm b)
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : e.symm a = c := by rw [← h1]; simp
      have hb : e.symm b = d := by rw [← h2]; simp
      rw [ha, hb]
      exact hw
    · have ha : e.symm a = d := by rw [← h2]; simp
      have hb : e.symm b = c := by rw [← h1]; simp
      rw [ha, hb]
      exact G.adj_symm hw

private lemma transport_ncard {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    (transportGraph e G).edgeSet.ncard = G.edgeSet.ncard := by
  rw [transport_edgeSet]
  exact Set.ncard_image_of_injective _ (sym2_map_injective e.injective)

private lemma transport_noDiv {V : Type*} [DecidableEq V] {n : ℕ} (e : V ≃ Fin n) (G : SimpleGraph V)
    (hG : ¬ SimpleHasDivSubgraphGen G 6) :
    ¬ SimpleHasDivSubgraph (transportGraph e G) 6 := by
  rintro ⟨F', hsub', hne', hdiv'⟩
  apply hG
  refine ⟨F'.image (Sym2.map e.symm), ?_, ?_, ?_⟩
  · intro z hz
    rw [Finset.coe_image] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨a, b, rfl⟩ := sym2_exists z'
    have hF' : (s(a, b) : Sym2 (Fin n)) ∈ F' := Finset.mem_coe.mp hz'
    have hadj : (transportGraph e G).Adj a b :=
      (SimpleGraph.mem_edgeSet (transportGraph e G)).mp (hsub' (Finset.mem_coe.mpr hF'))
    show s(e.symm a, e.symm b) ∈ G.edgeSet
    rw [SimpleGraph.mem_edgeSet]
    exact hadj
  · exact hne'.image _
  · intro v
    have hset : (F'.image (Sym2.map e.symm)).filter (fun z => v ∈ z) =
        (F'.filter (fun z => e v ∈ z)).image (Sym2.map e.symm) := by
      ext z
      obtain ⟨a, b, rfl⟩ := sym2_exists z
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨z', hz', hz'eq⟩, hv⟩
        obtain ⟨c, d, rfl⟩ := sym2_exists z'
        refine ⟨s(c, d), ⟨hz', ?_⟩, hz'eq⟩
        have h1 : e v ∈ Sym2.map e (Sym2.map e.symm s(c, d)) :=
          (mem_map_iff e.injective v _).mpr (by rw [hz'eq]; exact hv)
        have h2 : Sym2.map e (Sym2.map e.symm s(c, d)) = s(c, d) :=
          sym2_map_equiv_left e s(c, d)
        rwa [h2] at h1
      · rintro ⟨z', ⟨hz', hz'mem⟩, hz'eq⟩
        obtain ⟨c, d, rfl⟩ := sym2_exists z'
        refine ⟨⟨s(c, d), hz', hz'eq⟩, ?_⟩
        have h1 : e v ∈ Sym2.map e s(a, b) := by
          rw [← hz'eq, sym2_map_equiv_left]
          exact hz'mem
        exact (mem_map_iff e.injective v s(a, b)).mp h1
    rw [hset, Finset.card_image_of_injOn (sym2_map_injective e.symm.injective).injOn]
    exact hdiv' (e v)

theorem comp_ii_simple (t : ℕ) (ht : 1 ≤ t) :
    ∃ G : SimpleGraph (Fin (471 * t + 1)), G.edgeSet.ncard = 2356 * t ∧
      ¬ SimpleHasDivSubgraph G 6 := by
  obtain ⟨cnt, tgt, bin, hcap, hdist, hcount, hcntcast, hcntsum, hcntle⟩ :=
    exists_assignment t
  set G := gadGraphIi tgt bin with hGdef
  set e := Fintype.equivFinOfCardEq (card_Vii t) with hedef
  refine ⟨transportGraph e G, ?_, ?_⟩
  · rw [transport_ncard]
    exact edgeSet_ncard_gad tgt bin hdist
  · exact transport_noDiv e G
      (noDiv_gadGraphIi tgt bin hcap hdist cnt hcount hcntcast)

/-- `t` copies of a sequence in `(ZMod 6)^15` on disjoint blocks (ported). -/
private def concatSeq28 (t : ℕ) (s : Fin 76 → (Fin 15 → ZMod 6)) :
    (Fin t × Fin 76) → (Fin (t * 15) → ZMod 6) :=
  fun p v => if (finProdFinEquiv.symm v).1 = p.1 then
    s p.2 (finProdFinEquiv.symm v).2 else 0

private lemma zeroSumFree_concatSeq28 {t : ℕ} {s : Fin 76 → (Fin 15 → ZMod 6)}
    (hs : ZeroSumFree s) : ZeroSumFree (concatSeq28 t s) := by
  intro T hT hsum
  obtain ⟨p, hp⟩ := hT
  classical
  set Tb := T.filter (fun q => q.1 = p.1) with hTb
  have hpTb : p ∈ Tb := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hTbne : Tb.Nonempty := ⟨p, hpTb⟩
  set Ib := Tb.image Prod.snd with hIb
  have hIbne : Ib.Nonempty := ⟨p.2, Finset.mem_image.mpr ⟨p, hpTb, rfl⟩⟩
  have hsumIb : (∑ i ∈ Ib, s i) = 0 := by
    funext j
    have hcoord : (∑ q ∈ T, concatSeq28 t s q) (finProdFinEquiv (p.1, j)) = 0 := by
      rw [hsum]; rfl
    rw [Finset.sum_apply] at hcoord
    have hval : ∀ q : Fin t × Fin 76,
        concatSeq28 t s q (finProdFinEquiv (p.1, j)) =
          if q.1 = p.1 then s q.2 j else 0 := by
      intro q
      unfold concatSeq28
      rw [Equiv.symm_apply_apply]
      by_cases h : q.1 = p.1
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (fun hh => h hh.symm), if_neg h]
    rw [Finset.sum_congr rfl (fun q _ => hval q)] at hcoord
    rw [← Finset.sum_filter] at hcoord
    have hinj : ∀ a ∈ Tb, ∀ b ∈ Tb, Prod.snd a = Prod.snd b → a = b := by
      intro a ha b hb hab
      simp only [hTb, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    rw [← hTb] at hcoord
    have hchan : (∑ i ∈ Ib, s i j) = ∑ q ∈ Tb, s q.2 j :=
      Finset.sum_image hinj
    rw [Finset.sum_apply, hchan]
    exact hcoord
  exact hs Ib hIbne hsumIb

/-- Extended term on `Fin (15 * t + 1)` terminals: `concatSeq28` on the first
`15 * t` coordinates, `0` at the extra vertex `w` (ported). -/
private def extTerm28 {t : ℕ} (occ : Fin t × Fin 76) : Fin (15 * t + 1) → ZMod 6 :=
  fun c => if h : c.val < 15 * t then
    concatSeq28 t seqS occ ⟨c.val, by omega⟩
  else 0

private lemma zeroSumFree_extTerm28 {t : ℕ} (hs : ZeroSumFree seqS) :
    ZeroSumFree (fun occ : Fin t × Fin 76 => extTerm28 occ) := by
  intro T hT hsum
  apply zeroSumFree_concatSeq28 hs T hT
  funext j
  have hc_lt : j.val < 15 * t + 1 := by
    have hj := j.isLt
    have hh : 15 * t = t * 15 := by ring
    omega
  have hsumc := congrFun hsum ⟨j.val, hc_lt⟩
  rw [Finset.sum_apply] at hsumc ⊢
  have hterm : ∀ occ ∈ T, extTerm28 occ ⟨j.val, hc_lt⟩ = concatSeq28 t seqS occ j := by
    intro occ _
    have hlt : (⟨j.val, hc_lt⟩ : Fin (15 * t + 1)).val < 15 * t := by
      have hj := j.isLt
      simp only [Nat.mul_comm t 15] at hj
      exact hj
    unfold extTerm28
    rw [dif_pos hlt]
  rw [Finset.sum_congr rfl hterm] at hsumc
  simp only [Pi.zero_apply] at hsumc ⊢
  exact hsumc

/-- Generalized gadget-selection lemma (ported from wave-2 component (i)). -/
private lemma noDiv_of_gadgets_gen28 {V α ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq α] [Fintype ι]
    (ends : α → Sym2 V) (s : ι → (V → ZMod 6)) (hs : ZeroSumFree s)
    (E : ι → Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hprop : ∀ (F : Finset α) i,
      (∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card) →
      E i ⊆ F ∨ Disjoint (E i) F)
    (hres : ∀ i v, (((E i).filter fun e => v ∈ ends e).card : ZMod 6) = s i v) :
    ¬ ∃ F : Finset α, F.Nonempty ∧ F ⊆ Finset.univ.biUnion E ∧
      ∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card := by
  classical
  rintro ⟨F, hFne, hFsub, hFdiv⟩
  set sel := Finset.univ.filter (fun i => E i ⊆ F) with hsel
  have hFunion : F = sel.biUnion E := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (hFsub he)
      rcases hprop F i hFdiv with hsub | hdis
      · exact Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩, hei⟩
      · exact absurd he (Finset.disjoint_left.mp hdis hei)
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hi).2 hei
  have hsum0 : ∑ i ∈ sel, s i = 0 := by
    funext v
    have hcast : (((F.filter fun e => v ∈ ends e).card : ℕ) : ZMod 6) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 6).mpr (hFdiv v)
    have hfilter : F.filter (fun e => v ∈ ends e) =
        sel.biUnion (fun i => (E i).filter fun e => v ∈ ends e) := by
      ext e
      constructor
      · intro he
        have heF : e ∈ F := (Finset.mem_filter.mp he).1
        rw [hFunion] at heF
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heF
        exact Finset.mem_biUnion.mpr ⟨i, hi,
          Finset.mem_filter.mpr ⟨hei, (Finset.mem_filter.mp he).2⟩⟩
      · intro he
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_filter.mpr ⟨by
          rw [hFunion]
          exact Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp hei).1⟩,
          (Finset.mem_filter.mp hei).2⟩
    have hcard : (F.filter fun e => v ∈ ends e).card =
        ∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card := by
      rw [hfilter, Finset.card_biUnion]
      intro i _ j _ hij
      exact (hdisj i j hij).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hsumv : (∑ i ∈ sel, s i) v = 0 := by
      rw [Finset.sum_apply]
      have h1 : (∑ i ∈ sel, s i v) =
          ((∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card : ℕ) : ZMod 6) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ => (hres i v).symm)
      rw [h1, ← hcard]
      exact hcast
    exact hsumv
  by_cases hselne : sel.Nonempty
  · exact hs sel hselne hsum0
  · rw [Finset.not_nonempty_iff_eq_empty] at hselne
    rw [hFunion, hselne] at hFne
    simp at hFne

/-- Degree-6 propagation step (ported). -/
private lemma eq_all_of_mem_of_deg6_gen28 {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype α]
    (ends : α → Sym2 V) (x : V)
    (hx : (Finset.univ.filter fun e => x ∈ ends e).card = 6)
    (F : Finset α) (hFdiv : ∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card)
    (e : α) (heF : e ∈ F) (hex : x ∈ ends e) :
    Finset.univ.filter (fun e => x ∈ ends e) ⊆ F := by
  have hsub : F.filter (fun e => x ∈ ends e) ⊆
      Finset.univ.filter (fun e => x ∈ ends e) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
  have hle : (F.filter fun e => x ∈ ends e).card ≤ 6 := by
    have h := Finset.card_le_card hsub
    rwa [hx] at h
  have hpos : 1 ≤ (F.filter fun e => x ∈ ends e).card :=
    Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hex⟩⟩
  obtain ⟨k, hk⟩ := hFdiv x
  have hcard : (F.filter fun e => x ∈ ends e).card = 6 := by omega
  have heq : F.filter (fun e => x ∈ ends e) =
      Finset.univ.filter (fun e => x ∈ ends e) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hx, hcard])
  rw [← heq]
  exact Finset.filter_subset _ F

private lemma card_filter_sum28 {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a => P (Sum.inl a)).card +
      (Finset.univ.filter fun b => P (Sum.inr b)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]

private lemma card_filter_sigma28 {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (P : (Σ i, β i) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ i, (Finset.univ.filter fun b => P ⟨i, b⟩).card := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm

/-- REMAINING GAP (`sorry`): `seqS` is zero-sumfree. This is Proved on
prove2.me (mission `Ning2026AFK`) but no local/importable proof module
exists in this workspace; `Challenge` does not even define `seqS`. -/
private lemma seqS_zeroSumFree_open28 : ZeroSumFree seqS := seqS_zeroSumFree

/-- Vertex type for component (iii): `15 * t + 1` terminals plus
`7` gadget vertices per occurrence (ported from wave 2). -/
private abbrev Viii (t : ℕ) : Type :=
  Fin (15 * t + 1) ⊕ (Fin t × Fin 76 × Fin 7)

private def vTerm28 {t : ℕ} (c : Fin (15 * t + 1)) : Viii t := Sum.inl c

private def vGad28 {t : ℕ} (occ : Fin t × Fin 76) (j : Fin 7) : Viii t :=
  Sum.inr (occ.1, occ.2, j)

/-- Centre vertex index of a component-(iii) gadget. -/
private def centre7 : Fin 7 := ⟨6, by norm_num⟩

private lemma centre7_val : centre7.val = 6 := rfl

/-- Any `Fin 7` index different from the centre is a leaf `Fin.castSucc j`. -/
private lemma exists_castSucc_of_val_ne_six {j : Fin 7} (hj : j.val ≠ 6) :
    ∃ i : Fin 6, j = Fin.castSucc i := by
  have h6 : j.val < 6 := by
    have h := j.isLt
    omega
  exact ⟨⟨j.val, h6⟩, Fin.ext rfl⟩

private def gadAdjIii {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (bin : Fin 30 → Fin 7) : Viii t → Viii t → Prop := fun a b =>
  (∃ occ j c q, a = vTerm28 c ∧ b = vGad28 occ j ∧ bin q = j ∧ tgt occ q = c) ∨
  (∃ occ j c q, b = vTerm28 c ∧ a = vGad28 occ j ∧ bin q = j ∧ tgt occ q = c) ∨
  (∃ occ j k, a = vGad28 occ j ∧ b = vGad28 occ k ∧
    (j.val = 6 ∧ k.val < 6 ∨ k.val = 6 ∧ j.val < 6))

private def gadGraphIii {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (bin : Fin 30 → Fin 7) : SimpleGraph (Viii t) where
  Adj := gadAdjIii tgt bin
  symm := by
    constructor
    intro a b h
    rcases h with ⟨occ, j, c, q, rfl, rfl, h1, h2⟩ | ⟨occ, j, c, q, rfl, rfl, h1, h2⟩ |
      ⟨occ, j, k, rfl, rfl, h1⟩
    · exact Or.inr (Or.inl ⟨occ, j, c, q, rfl, rfl, h1, h2⟩)
    · exact Or.inl ⟨occ, j, c, q, rfl, rfl, h1, h2⟩
    · refine Or.inr (Or.inr ⟨occ, k, j, rfl, rfl, ?_⟩)
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
  loopless := by
    constructor
    intro a h
    rcases h with ⟨occ, j, c, q, ha, hb, -, -⟩ | ⟨occ, j, c, q, hb, ha, -, -⟩ |
      ⟨occ, j, k, ha, hb, h1⟩
    · have hcontra : vTerm28 c = vGad28 occ j := ha.symm.trans hb
      simp [vTerm28, vGad28] at hcontra
    · have hcontra : vTerm28 c = vGad28 occ j := hb.symm.trans ha
      simp [vTerm28, vGad28] at hcontra
    · have hjk : j.val = k.val := by
        have h3 : vGad28 occ j = vGad28 occ k := ha.symm.trans hb
        simp only [vGad28, Sum.inr.injEq, Prod.mk.injEq] at h3
        exact congrArg Fin.val h3.2.2
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Explicit bipartition for component (iii) (ported). -/
private def gadColorIii {t : ℕ} : Viii t → Fin 2 := fun v =>
  match v with
  | Sum.inl _ => 1
  | Sum.inr (_, _, j) => if j.val = 6 then 1 else 0

private lemma gadColorIii_ne {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hbin : ∀ q, (bin q).val ≠ 6)
    {a b : Viii t} (h : (gadGraphIii tgt bin).Adj a b) :
    gadColorIii a ≠ gadColorIii b := by
  rcases h with ⟨occ, j, c, q, rfl, rfl, hj, -⟩ | ⟨occ, j, c, q, rfl, rfl, hj, -⟩ |
    ⟨occ, j, k, rfl, rfl, h1⟩
  · have hj6 : j.val ≠ 6 := by
      have hq := hbin q
      rw [hj] at hq
      exact hq
    simp [gadColorIii, vTerm28, vGad28, hj6]
  · have hj6 : j.val ≠ 6 := by
      have hq := hbin q
      rw [hj] at hq
      exact hq
    simp [gadColorIii, vTerm28, vGad28, hj6]
  · rcases h1 with ⟨hj, hk⟩ | ⟨hj, hk⟩
    · have hk6 : k.val ≠ 6 := by omega
      simp [gadColorIii, vGad28, hj, hk6]
    · have hj6 : j.val ≠ 6 := by omega
      simp [gadColorIii, vGad28, hj, hj6]

private lemma gadColorableIii {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hbin : ∀ q, (bin q).val ≠ 6) :
    (gadGraphIii tgt bin).Colorable 2 := by
  refine ⟨⟨gadColorIii, ?_⟩⟩
  intro a b hab
  exact gadColorIii_ne tgt bin hbin hab

private lemma card_Viii (t : ℕ) : Fintype.card (Viii t) = 547 * t + 1 := by
  simp only [Viii, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring


private lemma seqS_weight_le28 : ∀ i, (∑ j, (seqS i j).val) ≤ 26 := by decide

private lemma seqS_support_le28 :
    ∀ i, (Finset.univ.filter fun j => seqS i j ≠ 0).card ≤ 6 := by decide

/-- Block decomposition of a coordinate terminal `c.val < 15 * t`. -/
private def bkOf28 {t : ℕ} (c : Fin (15 * t + 1)) (h : c.val < 15 * t) :
    Fin t × Fin 15 :=
  finProdFinEquiv.symm ⟨c.val, by omega⟩

/-- Desired terminal-edge counts for one occurrence in component (iii):
`seqS` values in its own block, plus 6 at chosen zero coordinates
(residue unchanged), plus padding `(30 - wt) % 6` at the apex `w`. -/
private def cntOf28 {t : ℕ} (occ : Fin t × Fin 76) (Z' : Finset (Fin 15))
    (wt : ℕ) (c : Fin (15 * t + 1)) : ℕ :=
  if h : c.val < 15 * t then
    if (bkOf28 c h).1 = occ.1 then
      (seqS occ.2 (bkOf28 c h).2).val + (if (bkOf28 c h).2 ∈ Z' then 6 else 0)
    else 0
  else (30 - wt) % 6

/-- Counts extended by zero outside `Fin (15 * t + 1)`. -/
private def cntN28 {t : ℕ} (cnt : Fin (15 * t + 1) → ℕ) (n : ℕ) : ℕ :=
  if h : n < 15 * t + 1 then cnt ⟨n, h⟩ else 0

/-- Prefix sums of the counts. -/
private def prefSum28 {t : ℕ} (cnt : Fin (15 * t + 1) → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, cntN28 cnt k

private lemma cntN28_of_lt {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (c : Fin (15 * t + 1)) : cntN28 cnt c.val = cnt c := by
  simp [cntN28, c.isLt]

private lemma prefSum28_succ {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ} (n : ℕ) :
    prefSum28 cnt (n + 1) = prefSum28 cnt n + cntN28 cnt n := by
  simp [prefSum28, Finset.sum_range_succ]

private lemma prefSum28_mono {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ} {m n : ℕ}
    (h : m ≤ n) : prefSum28 cnt m ≤ prefSum28 cnt n := by
  unfold prefSum28
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx h)))
    (fun i _ _ => Nat.zero_le _)

private lemma prefSum28_top {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 30) : prefSum28 cnt (15 * t + 1) = 30 := by
  unfold prefSum28
  rw [← hsum]
  have hcc : (∑ c, cnt c) = ∑ c : Fin (15 * t + 1), cntN28 cnt c.val :=
    Finset.sum_congr rfl fun c _ => (cntN28_of_lt c).symm
  rw [hcc, Fin.sum_univ_eq_sum_range]

private lemma exists_lt_of_lt_sum28 {f : ℕ → ℕ} :
    ∀ {q c : ℕ}, q < (∑ k ∈ Finset.range c, f k) →
      ∃ m < c, q < (∑ k ∈ Finset.range m, f k) + f m := by
  intro q c
  induction c with
  | zero =>
      intro h
      simp only [Finset.range_zero, Finset.sum_empty] at h
      exact absurd h (Nat.not_lt_zero q)
  | succ c ih =>
      intro h
      rw [Finset.sum_range_succ] at h
      by_cases hq : q < (∑ k ∈ Finset.range c, f k)
      · obtain ⟨m, hm1, hm2⟩ := ih hq
        exact ⟨m, by omega, hm2⟩
      · exact ⟨c, by omega, by omega⟩

private lemma exists_lt28 {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 30) (q : ℕ) (hq : q < 30) :
    ∃ n, q < prefSum28 cnt n + cntN28 cnt n := by
  refine ⟨15 * t, ?_⟩
  have hp := hq.trans_eq (prefSum28_top hsum).symm
  rw [prefSum28_succ] at hp
  exact hp

private lemma find_le28 {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 30) (q : ℕ) (hq : q < 30) :
    Nat.find (exists_lt28 hsum q hq) ≤ 15 * t := by
  by_contra hc
  have hp := hq.trans_eq (prefSum28_top hsum).symm
  rw [prefSum28_succ] at hp
  exact hc (Nat.find_min' (exists_lt28 hsum q hq) hp)

/-- The `q`-th target in the cumulative-count enumeration (30 slots). -/
private def tgtDef28 {t : ℕ} (cnt : Fin (15 * t + 1) → ℕ)
    (hsum : (∑ c, cnt c) = 30) (q : Fin 30) : Fin (15 * t + 1) :=
  ⟨Nat.find (exists_lt28 hsum q.val q.isLt),
    by have h := find_le28 hsum q.val q.isLt; omega⟩

private lemma tgtDef28_iff {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 30) (q : Fin 30) (c : Fin (15 * t + 1)) :
    tgtDef28 cnt hsum q = c ↔
      prefSum28 cnt c.val ≤ q.val ∧ q.val < prefSum28 cnt c.val + cnt c := by
  have hcntN : cntN28 cnt c.val = cnt c := cntN28_of_lt c
  constructor
  · intro h
    have hval : Nat.find (exists_lt28 hsum q.val q.isLt) = c.val :=
      congrArg Fin.val h
    have hspec := Nat.find_spec (exists_lt28 hsum q.val q.isLt)
    rw [hval, hcntN] at hspec
    refine ⟨?_, hspec⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm1, hm2⟩ := exists_lt_of_lt_sum28 (f := cntN28 cnt) hlt
    have hle := Nat.find_min' (exists_lt28 hsum q.val q.isLt) hm2
    rw [hval] at hle
    omega
  · intro h
    apply Fin.ext
    show Nat.find (exists_lt28 hsum q.val q.isLt) = c.val
    apply le_antisymm
    · by_contra hc
      exact hc (Nat.find_min' _ (by rw [hcntN]; exact h.2))
    · by_contra hc
      have hlt := Nat.lt_of_not_le hc
      have hspec := Nat.find_spec (exists_lt28 hsum q.val q.isLt)
      have hle1 : prefSum28 cnt (Nat.find (exists_lt28 hsum q.val q.isLt)) +
          cntN28 cnt (Nat.find (exists_lt28 hsum q.val q.isLt)) =
          prefSum28 cnt (Nat.find (exists_lt28 hsum q.val q.isLt) + 1) :=
        (prefSum28_succ _).symm
      have hle2 := prefSum28_mono (cnt := cnt)
        (m := Nat.find (exists_lt28 hsum q.val q.isLt) + 1) (n := c.val) (by omega)
      omega

private lemma tgtDef28_count {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 30) (c : Fin (15 * t + 1)) :
    (Finset.univ.filter (fun q : Fin 30 => tgtDef28 cnt hsum q = c)).card =
      cnt c := by
  have hP30 : prefSum28 cnt c.val + cnt c ≤ 30 := by
    have h1 : prefSum28 cnt c.val + cnt c = prefSum28 cnt (c.val + 1) := by
      rw [prefSum28_succ, cntN28_of_lt]
    rw [h1]
    have h2 := prefSum28_mono (cnt := cnt) (m := c.val + 1) (n := 15 * t + 1)
      (by have hc := c.isLt; omega)
    rwa [prefSum28_top hsum] at h2
  have hcard : (Finset.univ.filter (fun q : Fin 30 => tgtDef28 cnt hsum q = c)).card =
      (Finset.Ico (prefSum28 cnt c.val) (prefSum28 cnt c.val + cnt c)).card := by
    apply Finset.card_bij (fun q _ => q.val)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [tgtDef28_iff hsum] at hq
      exact Finset.mem_Ico.mpr hq
    · intro q1 _ q2 _ h
      exact Fin.ext h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨⟨n, by omega⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tgtDef28_iff hsum _ _).mpr hn⟩
  rw [hcard]
  simp [Nat.card_Ico]

/-- Slot-to-leaf pattern for component (iii): round-robin by `q % 6`
into the six leaves (embedded in `Fin 7`); each leaf gets 5 slots. -/
private def bin28 (q : Fin 30) : Fin 7 :=
  Fin.castSucc ⟨q.val % 6, Nat.mod_lt _ (by norm_num)⟩

private lemma bin28_cap : ∀ j : Fin 6,
    (Finset.univ.filter fun q => bin28 q = Fin.castSucc j).card = 5 := by
  decide

private lemma bin28_ne6 : ∀ q : Fin 30, (bin28 q).val ≠ 6 := by
  intro q
  have h := Nat.mod_lt q.val (show 0 < 6 by norm_num)
  simp [bin28]
  omega

private lemma tgtDef28_distinct {t : ℕ} {cnt : Fin (15 * t + 1) → ℕ}
    (hsum : (∑ c, cnt c) = 30) (hle : ∀ c, cnt c ≤ 6)
    (j : Fin 7) (c : Fin (15 * t + 1)) (q1 q2 : Fin 30)
    (hbin1 : bin28 q1 = j) (hbin2 : bin28 q2 = j)
    (ht1 : tgtDef28 cnt hsum q1 = c) (ht2 : tgtDef28 cnt hsum q2 = c) :
    q1 = q2 := by
  have hres : q1.val % 6 = q2.val % 6 := by
    have h1 : (bin28 q1).val = j.val := congrArg Fin.val hbin1
    have h2 : (bin28 q2).val = j.val := congrArg Fin.val hbin2
    simp [bin28] at h1 h2
    omega
  rw [tgtDef28_iff hsum] at ht1 ht2
  have hle6 := hle c
  apply Fin.ext
  omega

/-- For each occurrence, suitable terminal-edge counts exist: residues given
by `seqS`, total 30, each at most 6. -/
private lemma exists_cnt28 {t : ℕ} (occ : Fin t × Fin 76) :
    ∃ cnt : Fin (15 * t + 1) → ℕ, (∑ c, cnt c) = 30 ∧ (∀ c, cnt c ≤ 6) ∧
      (∀ c, c.val < 15 * t → ((cnt c : ℕ) : ZMod 6) = extTerm28 occ c) := by
  have hvcast : ∀ a : ZMod 6, ((a.val : ℕ) : ZMod 6) = a := by intro a; simp
  have h6 : ((6 : ℕ) : ZMod 6) = 0 := by decide
  have hvlt : ∀ a : ZMod 6, a.val ≤ 5 := by decide
  set wt := ∑ j, (seqS occ.2 j).val with hwtdef
  have hwt : wt ≤ 26 := seqS_weight_le28 occ.2
  set Z := Finset.univ.filter (fun j => seqS occ.2 j = 0) with hZdef
  have hZcard : 9 ≤ Z.card := by
    have h1 := seqS_support_le28 occ.2
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 15))) (p := fun j => seqS occ.2 j = 0)
    rw [← hZdef] at h2
    simp only [Finset.card_univ, Fintype.card_fin, ne_eq] at h1 h2
    omega
  obtain ⟨Z', hZ'sub, hZ'card⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (30 - wt) / 6) (by omega)
  refine ⟨cntOf28 occ Z' wt, ?_, ?_, ?_⟩
  · -- total count is 30
    have hdm : (30 - wt) / 6 * 6 + (30 - wt) % 6 = 30 - wt := by omega
    have step1 : ∀ x : Fin (15 * t), cntOf28 occ Z' wt (Fin.castSucc x) =
        (fun y : Fin (t * 15) =>
          if (finProdFinEquiv.symm y).1 = occ.1 then
            (seqS occ.2 (finProdFinEquiv.symm y).2).val +
              (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
          else 0) (finCongr (show 15 * t = t * 15 by ring) x) := by
      intro x
      unfold cntOf28 bkOf28
      rw [dif_pos (show (Fin.castSucc x).val < 15 * t from x.isLt)]
      rfl
    have hlast : cntOf28 occ Z' wt (Fin.last (15 * t)) = (30 - wt) % 6 := by
      unfold cntOf28
      rw [dif_neg (by simp)]
    have step4 : ∀ p : Fin t × Fin 15,
        (fun y : Fin (t * 15) =>
          if (finProdFinEquiv.symm y).1 = occ.1 then
            (seqS occ.2 (finProdFinEquiv.symm y).2).val +
              (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
          else 0) (finProdFinEquiv p) =
          (if p.1 = occ.1 then
            (seqS occ.2 p.2).val + (if p.2 ∈ Z' then 6 else 0) else 0) := by
      intro p
      show (if (finProdFinEquiv.symm (finProdFinEquiv p)).1 = occ.1 then
          (seqS occ.2 (finProdFinEquiv.symm (finProdFinEquiv p)).2).val +
            (if (finProdFinEquiv.symm (finProdFinEquiv p)).2 ∈ Z' then 6 else 0)
        else 0) = _
      rw [Equiv.symm_apply_apply]
    have step5 : (∑ p : Fin t × Fin 15,
        (if p.1 = occ.1 then
          (seqS occ.2 p.2).val + (if p.2 ∈ Z' then 6 else 0) else 0)) =
        ∑ j, ((seqS occ.2 j).val + (if j ∈ Z' then 6 else 0)) := by
      rw [Fintype.sum_prod_type]
      calc (∑ a : Fin t, ∑ j : Fin 15,
            (if (a, j).1 = occ.1 then
              (seqS occ.2 (a, j).2).val + (if (a, j).2 ∈ Z' then 6 else 0)
            else 0))
          = ∑ j : Fin 15,
            (if (occ.1, j).1 = occ.1 then
              (seqS occ.2 (occ.1, j).2).val + (if (occ.1, j).2 ∈ Z' then 6 else 0)
            else 0) := by
            apply Finset.sum_eq_single occ.1
            · intro a _ ha
              apply Finset.sum_eq_zero
              intro j _
              rw [if_neg ha]
            · simp
        _ = ∑ j, ((seqS occ.2 j).val + (if j ∈ Z' then 6 else 0)) :=
            Finset.sum_congr rfl (fun j _ => if_pos rfl)
    have step6 : (∑ j, ((seqS occ.2 j).val + (if j ∈ Z' then 6 else 0))) =
        wt + 6 * ((30 - wt) / 6) := by
      rw [Finset.sum_add_distrib, ← hwtdef, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, hZ'card, smul_eq_mul, mul_comm]
    calc (∑ c, cntOf28 occ Z' wt c)
        = (∑ x : Fin (15 * t), cntOf28 occ Z' wt (Fin.castSucc x)) +
            cntOf28 occ Z' wt (Fin.last (15 * t)) :=
          Fin.sum_univ_castSucc _
      _ = (∑ y : Fin (t * 15), (fun y : Fin (t * 15) =>
            if (finProdFinEquiv.symm y).1 = occ.1 then
              (seqS occ.2 (finProdFinEquiv.symm y).2).val +
                (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
            else 0) y) + (30 - wt) % 6 := by
          rw [hlast]
          exact congrArg (· + (30 - wt) % 6)
            (Fintype.sum_equiv (finCongr (show 15 * t = t * 15 by ring)) _ _ step1)
      _ = (∑ p : Fin t × Fin 15, (fun y : Fin (t * 15) =>
            if (finProdFinEquiv.symm y).1 = occ.1 then
              (seqS occ.2 (finProdFinEquiv.symm y).2).val +
                (if (finProdFinEquiv.symm y).2 ∈ Z' then 6 else 0)
            else 0) (finProdFinEquiv p)) + (30 - wt) % 6 := by
          exact congrArg (· + (30 - wt) % 6) (Equiv.sum_comp finProdFinEquiv _).symm
      _ = (∑ j, ((seqS occ.2 j).val + (if j ∈ Z' then 6 else 0))) +
            (30 - wt) % 6 := by
          exact congrArg (· + (30 - wt) % 6)
            ((Finset.sum_congr rfl (fun p _ => step4 p)).trans step5)
      _ = 30 := by rw [step6]; omega
  · -- each count at most 6
    intro c
    unfold cntOf28
    by_cases hc : c.val < 15 * t
    · rw [dif_pos hc]
      by_cases hb : (bkOf28 c hc).1 = occ.1
      · rw [if_pos hb]
        by_cases hj : (bkOf28 c hc).2 ∈ Z'
        · rw [if_pos hj]
          have h0 : seqS occ.2 (bkOf28 c hc).2 = 0 :=
            (Finset.mem_filter.mp (hZ'sub hj)).2
          rw [h0]
          decide
        · rw [if_neg hj]
          have hv := hvlt (seqS occ.2 (bkOf28 c hc).2)
          omega
      · rw [if_neg hb]
        norm_num
    · rw [dif_neg hc]
      have hmod := Nat.mod_lt (30 - wt) (show 0 < 6 by norm_num)
      omega
  · -- residues at coordinate terminals
    intro c hc
    have hext : extTerm28 occ c =
        if (bkOf28 c hc).1 = occ.1 then seqS occ.2 (bkOf28 c hc).2 else 0 := by
      unfold extTerm28 concatSeq28 bkOf28
      rw [dif_pos hc] <;> rfl
    have hcnt : cntOf28 occ Z' wt c =
        if (bkOf28 c hc).1 = occ.1 then
          (seqS occ.2 (bkOf28 c hc).2).val + (if (bkOf28 c hc).2 ∈ Z' then 6 else 0)
        else 0 := by
      unfold cntOf28
      rw [dif_pos hc]
    rw [hcnt, hext]
    by_cases hb : (bkOf28 c hc).1 = occ.1
    · rw [if_pos hb, if_pos hb]
      by_cases hj : (bkOf28 c hc).2 ∈ Z' <;> simp [hj, hvcast, h6] <;> decide
    · rw [if_neg hb, if_neg hb]
      simp

/-- REMAINING GAP (`sorry`): existence of the `(iii)` assignment.
30 slots per occurrence, `5` per leaf, no repeated terminal at a leaf,
and residues `extTerm28 occ c` at coordinate terminals. Intended proof:
deal the sorted unit tokens (with `+6` bumps on zero coordinates and
padding to the vertex `w`) round-robin to the 6 leaves. -/
private lemma exists_assignment_iii (t : ℕ) (ht : 1 ≤ t) :
    ∃ (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7),
      (∀ j : Fin 6, (Finset.univ.filter fun q => bin q = Fin.castSucc j).card = 5) ∧
      (∀ q, (bin q).val ≠ 6) ∧
      (∀ (occ : Fin t × Fin 76) (j : Fin 7) (c : Fin (15 * t + 1)) (q₁ q₂ : Fin 30),
        bin q₁ = j → tgt occ q₁ = c → bin q₂ = j → tgt occ q₂ = c → q₁ = q₂) ∧
      (∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)), c.val < 15 * t →
        (((Finset.univ.filter fun q => tgt occ q = c).card : ℕ) : ZMod 6) =
          extTerm28 occ c) := by
  have hex : ∀ occ : Fin t × Fin 76, ∃ cnt : Fin (15 * t + 1) → ℕ,
      (∑ c, cnt c) = 30 ∧ (∀ c, cnt c ≤ 6) ∧
      (∀ c, c.val < 15 * t → ((cnt c : ℕ) : ZMod 6) = extTerm28 occ c) :=
    fun occ => exists_cnt28 occ
  choose cnt hcntsum hcntle hcntcast using hex
  refine ⟨fun occ q => tgtDef28 (cnt occ) (hcntsum occ) q, bin28, bin28_cap,
    bin28_ne6, ?_, ?_⟩
  · intro occ j c q1 q2 hb1 ht1 hb2 ht2
    exact tgtDef28_distinct (hcntsum occ) (hcntle occ) j c q1 q2 hb1 hb2 ht1 ht2
  · intro occ c hc
    rw [tgtDef28_count (hcntsum occ) c]
    exact hcntcast occ c hc

/-- Edge type of one component-(iii) gadget: 30 terminal slots, 6 star edges. -/
private abbrev GadEdge28 {t : ℕ} (_occ : Fin t × Fin 76) : Type :=
  Fin 30 ⊕ Fin 6

private def endsGad28 {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (bin : Fin 30 → Fin 7) (occ : Fin t × Fin 76) : GadEdge28 occ → Sym2 (Viii t)
  | Sum.inl q => Sym2.mk (vTerm28 (tgt occ q)) (vGad28 occ (bin q))
  | Sum.inr j => Sym2.mk (vGad28 occ (Fin.castSucc j)) (vGad28 occ centre7)

private def endsA28 {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (bin : Fin 30 → Fin 7) : (Σ occ : Fin t × Fin 76, GadEdge28 occ) → Sym2 (Viii t) :=
  fun e => endsGad28 tgt bin e.1 e.2

private def gadgetEdges28 {t : ℕ} (occ : Fin t × Fin 76) :
    Finset (Σ o : Fin t × Fin 76, GadEdge28 o) :=
  Finset.univ.image (Sigma.mk occ)

/-- Term of an occurrence on `Viii t`: terminal counts as residues, `0`
at gadget vertices (leaf and centre counts there are `6`). -/
private def sTerm28 {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (occ : Fin t × Fin 76) : Viii t → ZMod 6 := fun v =>
  match v with
  | Sum.inl c => ((Finset.univ.filter fun q => tgt occ q = c).card : ZMod 6)
  | Sum.inr _ => 0

private lemma zeroSumFree_sTerm28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (hresid : ∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)), c.val < 15 * t →
      (((Finset.univ.filter fun q => tgt occ q = c).card : ℕ) : ZMod 6) =
        extTerm28 occ c)
    (hs : ZeroSumFree seqS) : ZeroSumFree (sTerm28 tgt) := by
  intro T hT hsum
  apply zeroSumFree_extTerm28 hs T hT
  funext c
  rw [Finset.sum_apply]
  by_cases hlt : c.val < 15 * t
  · have hcoord := congrFun hsum (Sum.inl c)
    rw [Finset.sum_apply] at hcoord
    rw [Finset.sum_congr rfl (g := fun occ => sTerm28 tgt occ (Sum.inl c))
      (fun occ _ => (hresid occ c hlt).symm)]
    simp only [Pi.zero_apply] at hcoord ⊢
    exact hcoord
  · have hz : ∀ occ ∈ T, extTerm28 occ c = 0 := by
      intro occ _
      unfold extTerm28
      rw [dif_neg hlt]
    rw [Finset.sum_congr rfl hz]
    simp

private lemma card_filter_gadgetEdges28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (occ : Fin t × Fin 76) (v : Viii t) :
    ((gadgetEdges28 occ).filter fun e => v ∈ endsA28 tgt bin e).card =
      (Finset.univ.filter fun g : GadEdge28 occ =>
        v ∈ endsGad28 tgt bin occ g).card := by
  have hinj : Function.Injective
      (Sigma.mk occ : GadEdge28 occ → Σ o : Fin t × Fin 76, GadEdge28 o) := by
    intro a b hab
    obtain ⟨-, hab2⟩ := Sigma.mk.inj_iff.mp hab
    exact eq_of_heq hab2
  have hEq : (gadgetEdges28 occ).filter (fun e => v ∈ endsA28 tgt bin e) =
      (Finset.univ.filter fun g : GadEdge28 occ =>
        v ∈ endsGad28 tgt bin occ g).image (Sigma.mk occ) := by
    ext e
    simp only [gadgetEdges28, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨g, rfl⟩, hg⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, rfl⟩, hg⟩
  rw [hEq, Finset.card_image_of_injective _ hinj]

private lemma mem_inl_inl28 {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (bin : Fin 30 → Fin 7) (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)) (q : Fin 30) :
    (Sum.inl c : Viii t) ∈ endsGad28 tgt bin occ (Sum.inl q) ↔ tgt occ q = c := by
  have heq : endsGad28 tgt bin occ (Sum.inl q) =
      Sym2.mk (vTerm28 (tgt occ q)) (vGad28 occ (bin q)) := rfl
  rw [heq, Sym2.mem_iff]
  simp [vTerm28, vGad28, eq_comm]

private lemma mem_inl_inr28 {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (bin : Fin 30 → Fin 7) (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)) (j : Fin 6) :
    (Sum.inl c : Viii t) ∈ endsGad28 tgt bin occ (Sum.inr j) ↔ False := by
  simp [endsGad28, Sym2.mem_iff, vTerm28, vGad28]

private lemma mem_gad_inl28 {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (bin : Fin 30 → Fin 7) (occ occ' : Fin t × Fin 76) (j' : Fin 7) (q : Fin 30) :
    vGad28 occ' j' ∈ endsGad28 tgt bin occ (Sum.inl q) ↔ occ' = occ ∧ j' = bin q := by
  have heq : endsGad28 tgt bin occ (Sum.inl q) =
      Sym2.mk (vTerm28 (tgt occ q)) (vGad28 occ (bin q)) := rfl
  constructor
  · intro h
    rw [heq, Sym2.mem_iff] at h
    rcases h with h | h
    · simp [vTerm28, vGad28] at h
    · have h2 := h
      simp only [vGad28, Sum.inr.injEq, Prod.mk.injEq] at h2
      exact ⟨Prod.ext h2.1 h2.2.1, h2.2.2⟩
  · rintro ⟨rfl, rfl⟩
    rw [heq, Sym2.mem_iff]
    exact Or.inr rfl

private lemma mem_gad_inr28 {t : ℕ} (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1))
    (bin : Fin 30 → Fin 7) (occ occ' : Fin t × Fin 76) (j' : Fin 7) (j : Fin 6) :
    vGad28 occ' j' ∈ endsGad28 tgt bin occ (Sum.inr j) ↔
      occ' = occ ∧ (j' = Fin.castSucc j ∨ j' = centre7) := by
  have heq : endsGad28 tgt bin occ (Sum.inr j) =
      Sym2.mk (vGad28 occ (Fin.castSucc j)) (vGad28 occ centre7) := rfl
  constructor
  · intro h
    rw [heq, Sym2.mem_iff] at h
    rcases h with h | h
    · have h2 := h
      simp only [vGad28, Sum.inr.injEq, Prod.mk.injEq] at h2
      exact ⟨Prod.ext h2.1 h2.2.1, Or.inl h2.2.2⟩
    · have h2 := h
      simp only [vGad28, Sum.inr.injEq, Prod.mk.injEq] at h2
      exact ⟨Prod.ext h2.1 h2.2.1, Or.inr h2.2.2⟩
  · rintro ⟨rfl, (rfl | rfl)⟩
    · rw [heq, Sym2.mem_iff]
      exact Or.inl rfl
    · rw [heq, Sym2.mem_iff]
      exact Or.inr rfl

/-- Incidence counts of one gadget are its term `sTerm28`: terminal
counts by definition; gadget-vertex counts are `6` (or `0` off-gadget). -/
private lemma incidence_gadget28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hcap : ∀ j : Fin 6, (Finset.univ.filter fun q => bin q = Fin.castSucc j).card = 5)
    (hbin : ∀ q, (bin q).val ≠ 6) (occ : Fin t × Fin 76) (v : Viii t) :
    (((gadgetEdges28 occ).filter fun e => v ∈ endsA28 tgt bin e).card : ZMod 6) =
      sTerm28 tgt occ v := by
  rw [card_filter_gadgetEdges28, card_filter_sum28]
  rcases v with c | ⟨b, i, j'⟩
  · show (((Finset.univ.filter fun q => (Sum.inl c : Viii t) ∈
        endsGad28 tgt bin occ (Sum.inl q)).card +
      (Finset.univ.filter fun j => (Sum.inl c : Viii t) ∈
        endsGad28 tgt bin occ (Sum.inr j)).card : ℕ) : ZMod 6) =
      sTerm28 tgt occ (Sum.inl c)
    have h1 : (Finset.univ.filter fun q => (Sum.inl c : Viii t) ∈
        endsGad28 tgt bin occ (Sum.inl q)) =
        Finset.univ.filter fun q => tgt occ q = c := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_inl_inl28 tgt bin occ c q
    have h2 : (Finset.univ.filter fun j => (Sum.inl c : Viii t) ∈
        endsGad28 tgt bin occ (Sum.inr j)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hj => (mem_inl_inr28 tgt bin occ c j).mp hj
    rw [h1, h2]
    simp only [Finset.card_empty, add_zero]
    rfl
  · by_cases hocc : (b, i) = occ
    · subst hocc
      show (((Finset.univ.filter fun q => (Sum.inr (b, i, j') : Viii t) ∈
          endsGad28 tgt bin (b, i) (Sum.inl q)).card +
        (Finset.univ.filter fun j => (Sum.inr (b, i, j') : Viii t) ∈
          endsGad28 tgt bin (b, i) (Sum.inr j)).card : ℕ) : ZMod 6) =
        sTerm28 tgt (b, i) (Sum.inr (b, i, j'))
      by_cases hj6 : j'.val = 6
      · have hjc : j' = centre7 := Fin.ext hj6
        subst hjc
        have h1 : (Finset.univ.filter fun q => (Sum.inr (b, i, centre7) : Viii t) ∈
            endsGad28 tgt bin (b, i) (Sum.inl q)) = ∅ := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h
          have h' : vGad28 (b, i) centre7 ∈ endsGad28 tgt bin (b, i) (Sum.inl q) := h
          have hb := (mem_gad_inl28 tgt bin (b, i) (b, i) centre7 q).mp h'
          exact hbin q (by rw [← hb.2]; exact centre7_val)
        have h2 : (Finset.univ.filter fun j => (Sum.inr (b, i, centre7) : Viii t) ∈
            endsGad28 tgt bin (b, i) (Sum.inr j)) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have h' : vGad28 (b, i) centre7 ∈ endsGad28 tgt bin (b, i) (Sum.inr j) :=
            (mem_gad_inr28 tgt bin (b, i) (b, i) centre7 j).mpr ⟨rfl, Or.inr rfl⟩
          exact h'
        rw [h1, h2]
        simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin, zero_add]
        have hs0 : sTerm28 tgt (b, i) (Sum.inr (b, i, centre7) : Viii t) = 0 := rfl
        rw [hs0]
        decide
      · obtain ⟨j, rfl⟩ := exists_castSucc_of_val_ne_six hj6
        have h1 : (Finset.univ.filter fun q =>
            (Sum.inr (b, i, Fin.castSucc j) : Viii t) ∈
            endsGad28 tgt bin (b, i) (Sum.inl q)) =
            Finset.univ.filter fun q => bin q = Fin.castSucc j := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hiff := mem_gad_inl28 tgt bin (b, i) (b, i) (Fin.castSucc j) q
          constructor
          · intro h
            exact ((hiff.mp h).2).symm
          · intro h
            exact hiff.mpr ⟨rfl, h.symm⟩
        have h2 : (Finset.univ.filter fun j' =>
            (Sum.inr (b, i, Fin.castSucc j) : Viii t) ∈
            endsGad28 tgt bin (b, i) (Sum.inr j')) = {j} := by
          ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          have hiff := mem_gad_inr28 tgt bin (b, i) (b, i) (Fin.castSucc j) j'
          constructor
          · intro h
            rcases (hiff.mp h).2 with h2 | h2
            · exact (Fin.castSucc_injective 6 h2).symm
            · exfalso
              have hv : j.val = 6 := congrArg Fin.val h2
              have := j.isLt
              omega
          · intro h
            subst h
            exact hiff.mpr ⟨rfl, Or.inl rfl⟩
        rw [h1, h2, hcap j]
        simp only [Finset.card_singleton]
        have hs0 : sTerm28 tgt (b, i)
            (Sum.inr (b, i, Fin.castSucc j) : Viii t) = 0 := rfl
        rw [hs0]
        decide
    · show (((Finset.univ.filter fun q => (Sum.inr (b, i, j') : Viii t) ∈
          endsGad28 tgt bin occ (Sum.inl q)).card +
        (Finset.univ.filter fun j => (Sum.inr (b, i, j') : Viii t) ∈
          endsGad28 tgt bin occ (Sum.inr j)).card : ℕ) : ZMod 6) =
        sTerm28 tgt occ (Sum.inr (b, i, j'))
      have h1 : (Finset.univ.filter fun q => (Sum.inr (b, i, j') : Viii t) ∈
          endsGad28 tgt bin occ (Sum.inl q)) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h
        have h' : vGad28 (b, i) j' ∈ endsGad28 tgt bin occ (Sum.inl q) := h
        exact hocc (((mem_gad_inl28 tgt bin occ (b, i) j' q).mp h').1)
      have h2 : (Finset.univ.filter fun j => (Sum.inr (b, i, j') : Viii t) ∈
          endsGad28 tgt bin occ (Sum.inr j)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h
        have h' : vGad28 (b, i) j' ∈ endsGad28 tgt bin occ (Sum.inr j) := h
        exact hocc (((mem_gad_inr28 tgt bin occ (b, i) j' j).mp h').1)
      rw [h1, h2]
      simp only [Finset.card_empty, add_zero]
      rfl

private lemma gadgetEdges_disjoint28 {t : ℕ} {occ occ' : Fin t × Fin 76}
    (h : occ ≠ occ') : Disjoint (gadgetEdges28 occ) (gadgetEdges28 occ') := by
  rw [Finset.disjoint_left]
  rintro ⟨o, g⟩ h1 h2
  have ho1 : o = occ := by
    have hh := h1
    simp only [gadgetEdges28, Finset.mem_image, Finset.mem_univ, true_and] at hh
    obtain ⟨g', hg'⟩ := hh
    exact ((Sigma.mk.inj_iff.mp hg').1).symm
  have ho2 : o = occ' := by
    have hh := h2
    simp only [gadgetEdges28, Finset.mem_image, Finset.mem_univ, true_and] at hh
    obtain ⟨g', hg'⟩ := hh
    exact ((Sigma.mk.inj_iff.mp hg').1).symm
  exact h (ho1.symm.trans ho2)

/-- Incident abstract edges at a leaf vertex: `5` terminal + `1` star. -/
private lemma incident_card_leaf28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hcap : ∀ j : Fin 6, (Finset.univ.filter fun q => bin q = Fin.castSucc j).card = 5)
    (occ : Fin t × Fin 76) (j : Fin 6) :
    (Finset.univ.filter fun e : (Σ o : Fin t × Fin 76, GadEdge28 o) =>
      vGad28 occ (Fin.castSucc j) ∈ endsA28 tgt bin e).card = 6 := by
  rw [card_filter_sigma28]
  rw [Finset.sum_eq_single occ]
  · have hshow : (Finset.univ.filter fun g : GadEdge28 occ =>
        vGad28 occ (Fin.castSucc j) ∈ endsA28 tgt bin ⟨occ, g⟩) =
        Finset.univ.filter fun g : GadEdge28 occ =>
          vGad28 occ (Fin.castSucc j) ∈ endsGad28 tgt bin occ g := rfl
    rw [hshow, card_filter_sum28]
    have h1 : (Finset.univ.filter fun q => vGad28 occ (Fin.castSucc j) ∈
        endsGad28 tgt bin occ (Sum.inl q)) =
        Finset.univ.filter fun q => bin q = Fin.castSucc j := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff := mem_gad_inl28 tgt bin occ occ (Fin.castSucc j) q
      constructor
      · intro h
        exact ((hiff.mp h).2).symm
      · intro h
        exact hiff.mpr ⟨rfl, h.symm⟩
    have h2 : (Finset.univ.filter fun j' => vGad28 occ (Fin.castSucc j) ∈
        endsGad28 tgt bin occ (Sum.inr j')) = {j} := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hiff := mem_gad_inr28 tgt bin occ occ (Fin.castSucc j) j'
      constructor
      · intro h
        rcases (hiff.mp h).2 with h2 | h2
        · exact (Fin.castSucc_injective 6 h2).symm
        · exfalso
          have hv : j.val = 6 := congrArg Fin.val h2
          have := j.isLt
          omega
      · intro h
        subst h
        exact hiff.mpr ⟨rfl, Or.inl rfl⟩
    rw [h1, h2, hcap j, Finset.card_singleton]
  · intro occ' _ hne
    have hempty : (Finset.univ.filter fun g : GadEdge28 occ' =>
        vGad28 occ (Fin.castSucc j) ∈ endsA28 tgt bin ⟨occ', g⟩) = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h
      rcases g with q | j'
      · have h' : vGad28 occ (Fin.castSucc j) ∈ endsGad28 tgt bin occ' (Sum.inl q) := h
        exact hne (((mem_gad_inl28 tgt bin occ' occ (Fin.castSucc j) q).mp h').1).symm
      · have h' : vGad28 occ (Fin.castSucc j) ∈ endsGad28 tgt bin occ' (Sum.inr j') := h
        exact hne (((mem_gad_inr28 tgt bin occ' occ (Fin.castSucc j) j').mp h').1).symm
    rw [hempty, Finset.card_empty]
  · intro h
    exact absurd (Finset.mem_univ occ) h

/-- Incident abstract edges at the centre vertex: the `6` star edges. -/
private lemma incident_card_centre28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hbin : ∀ q, (bin q).val ≠ 6) (occ : Fin t × Fin 76) :
    (Finset.univ.filter fun e : (Σ o : Fin t × Fin 76, GadEdge28 o) =>
      vGad28 occ centre7 ∈ endsA28 tgt bin e).card = 6 := by
  rw [card_filter_sigma28]
  rw [Finset.sum_eq_single occ]
  · have hshow : (Finset.univ.filter fun g : GadEdge28 occ =>
        vGad28 occ centre7 ∈ endsA28 tgt bin ⟨occ, g⟩) =
        Finset.univ.filter fun g : GadEdge28 occ =>
          vGad28 occ centre7 ∈ endsGad28 tgt bin occ g := rfl
    rw [hshow, card_filter_sum28]
    have h1 : (Finset.univ.filter fun q => vGad28 occ centre7 ∈
        endsGad28 tgt bin occ (Sum.inl q)) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h
      have hb := (mem_gad_inl28 tgt bin occ occ centre7 q).mp h
      exact hbin q (by rw [← hb.2]; exact centre7_val)
    have h2 : (Finset.univ.filter fun j' => vGad28 occ centre7 ∈
        endsGad28 tgt bin occ (Sum.inr j')) = Finset.univ := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (mem_gad_inr28 tgt bin occ occ centre7 j').mpr ⟨rfl, Or.inr rfl⟩
    rw [h1, h2]
    simp [Finset.card_univ]
  · intro occ' _ hne
    have hempty : (Finset.univ.filter fun g : GadEdge28 occ' =>
        vGad28 occ centre7 ∈ endsA28 tgt bin ⟨occ', g⟩) = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h
      rcases g with q | j'
      · have h' : vGad28 occ centre7 ∈ endsGad28 tgt bin occ' (Sum.inl q) := h
        exact hne (((mem_gad_inl28 tgt bin occ' occ centre7 q).mp h').1).symm
      · have h' : vGad28 occ centre7 ∈ endsGad28 tgt bin occ' (Sum.inr j') := h
        exact hne (((mem_gad_inr28 tgt bin occ' occ centre7 j').mp h').1).symm
    rw [hempty, Finset.card_empty]
  · intro h
    exact absurd (Finset.mem_univ occ) h

/-- Propagation: a 6-divisible edge set meeting a gadget contains it
wholly (degree-6 forcing at leaves and centre). -/
private lemma gadgetEdges_propagation28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hcap : ∀ j : Fin 6, (Finset.univ.filter fun q => bin q = Fin.castSucc j).card = 5)
    (hbin : ∀ q, (bin q).val ≠ 6) (occ : Fin t × Fin 76)
    (F : Finset (Σ o : Fin t × Fin 76, GadEdge28 o))
    (hFdiv : ∀ v, 6 ∣ (F.filter fun e => v ∈ endsA28 tgt bin e).card) :
    gadgetEdges28 occ ⊆ F ∨ Disjoint (gadgetEdges28 occ) F := by
  by_cases hdis : Disjoint (gadgetEdges28 occ) F
  · exact Or.inr hdis
  · left
    rw [Finset.disjoint_left] at hdis
    push_neg at hdis
    obtain ⟨e0, he0E, he0F⟩ := hdis
    have he0E' := he0E
    simp only [gadgetEdges28, Finset.mem_image, Finset.mem_univ, true_and] at he0E'
    obtain ⟨g0, rfl⟩ := he0E'
    have hstar : ∀ j : Fin 6,
        (⟨occ, Sum.inr j⟩ : Σ o : Fin t × Fin 76, GadEdge28 o) ∈ F := by
      have hcentre_star : ∃ j : Fin 6,
          (⟨occ, Sum.inr j⟩ : Σ o : Fin t × Fin 76, GadEdge28 o) ∈ F := by
        rcases g0 with q | j0
        · obtain ⟨j0, hj0⟩ := exists_castSucc_of_val_ne_six (hbin q)
          have hleaf := eq_all_of_mem_of_deg6_gen28 (endsA28 tgt bin)
            (vGad28 occ (Fin.castSucc j0))
            (incident_card_leaf28 tgt bin hcap occ j0) F hFdiv ⟨occ, Sum.inl q⟩ he0F
            ((mem_gad_inl28 tgt bin occ occ (Fin.castSucc j0) q).mpr ⟨rfl, hj0.symm⟩)
          exact ⟨j0, hleaf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (mem_gad_inr28 tgt bin occ occ (Fin.castSucc j0) j0).mpr
              ⟨rfl, Or.inl rfl⟩⟩)⟩
        · exact ⟨j0, he0F⟩
      obtain ⟨j1, hj1F⟩ := hcentre_star
      have hcent := eq_all_of_mem_of_deg6_gen28 (endsA28 tgt bin)
        (vGad28 occ centre7)
        (incident_card_centre28 tgt bin hbin occ) F hFdiv ⟨occ, Sum.inr j1⟩ hj1F
        ((mem_gad_inr28 tgt bin occ occ centre7 j1).mpr ⟨rfl, Or.inr rfl⟩)
      intro j
      exact hcent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_gad_inr28 tgt bin occ occ centre7 j).mpr ⟨rfl, Or.inr rfl⟩⟩)
    intro e he
    have he' := he
    simp only [gadgetEdges28, Finset.mem_image, Finset.mem_univ, true_and] at he'
    obtain ⟨g, rfl⟩ := he'
    rcases g with q | j
    · obtain ⟨j, hj⟩ := exists_castSucc_of_val_ne_six (hbin q)
      have hleaf := eq_all_of_mem_of_deg6_gen28 (endsA28 tgt bin)
        (vGad28 occ (Fin.castSucc j))
        (incident_card_leaf28 tgt bin hcap occ j) F hFdiv ⟨occ, Sum.inr j⟩ (hstar j)
        ((mem_gad_inr28 tgt bin occ occ (Fin.castSucc j) j).mpr ⟨rfl, Or.inl rfl⟩)
      exact hleaf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_gad_inl28 tgt bin occ occ (Fin.castSucc j) q).mpr ⟨rfl, hj.symm⟩⟩)
    · exact hstar j

/-- No nonempty 6-divisible abstract edge set (assembly). -/
private lemma not_exists_div_abstract28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hcap : ∀ j : Fin 6, (Finset.univ.filter fun q => bin q = Fin.castSucc j).card = 5)
    (hbin : ∀ q, (bin q).val ≠ 6)
    (hresid : ∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)), c.val < 15 * t →
      (((Finset.univ.filter fun q => tgt occ q = c).card : ℕ) : ZMod 6) =
        extTerm28 occ c)
    (hs : ZeroSumFree seqS) :
    ¬ ∃ F : Finset (Σ o : Fin t × Fin 76, GadEdge28 o), F.Nonempty ∧
      ∀ v : Viii t, 6 ∣ (F.filter fun e => v ∈ endsA28 tgt bin e).card := by
  intro hF
  obtain ⟨F, hFne, hFdiv⟩ := hF
  have hsub : F ⊆ Finset.univ.biUnion (gadgetEdges28 (t := t)) := by
    intro e _
    obtain ⟨occ, g⟩ := e
    exact Finset.mem_biUnion.mpr ⟨occ, Finset.mem_univ occ,
      Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
  exact noDiv_of_gadgets_gen28 (endsA28 tgt bin) (sTerm28 tgt)
    (zeroSumFree_sTerm28 tgt hresid hs) gadgetEdges28
    (fun i j hij => gadgetEdges_disjoint28 hij)
    (fun F' i hFdiv' => gadgetEdges_propagation28 tgt bin hcap hbin i F' hFdiv')
    (fun i v => incidence_gadget28 tgt bin hcap hbin i v)
    ⟨F, hFne, hsub, hFdiv⟩

private lemma sym2_mk_eq_cases {α : Type*} {a b c d : α}
    (h : Sym2.mk a b = Sym2.mk c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  Sym2.eq_iff.mp h

private lemma sym2_mk_comm28 {α : Type*} (a b : α) :
    Sym2.mk a b = Sym2.mk b a :=
  Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- The abstract edge map is injective: terminal edges are determined by
`hdist`, star edges by their leaf, and the two kinds never collide. -/
private lemma endsA_injective28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 7) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 30), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j →
      tgt occ q₂ = c → q₁ = q₂) :
    Function.Injective (endsA28 tgt bin) := by
  have hgad : ∀ {occ occ' : Fin t × Fin 76} {j j' : Fin 7},
      vGad28 occ j = vGad28 occ' j' → occ = occ' ∧ j = j' := by
    intro occ occ' j j' h
    simp only [vGad28, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨Prod.ext h.1 h.2.1, h.2.2⟩
  have hterm : ∀ {c c' : Fin (15 * t + 1)}, vTerm28 c = vTerm28 c' → c = c' := by
    intro c c' h
    simpa [vTerm28] using h
  have hcontra : ∀ {c : Fin (15 * t + 1)} {occ : Fin t × Fin 76} {j : Fin 7},
      vTerm28 c ≠ vGad28 occ j := by
    intro c occ j h
    simp [vTerm28, vGad28] at h
  intro a b h
  obtain ⟨occ, g⟩ := a
  obtain ⟨occ', g'⟩ := b
  rcases g with q | j <;> rcases g' with q' | j'
  · have h2 : Sym2.mk (vTerm28 (tgt occ q)) (vGad28 occ (bin q)) =
        Sym2.mk (vTerm28 (tgt occ' q')) (vGad28 occ' (bin q')) := h
    rcases sym2_mk_eq_cases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht := hterm h1
      have hg := hgad h2
      obtain ⟨hocc_eq, hbin_eq⟩ := hg
      subst hocc_eq
      have hq := hdist occ (bin q) (tgt occ q') q q' rfl ht hbin_eq.symm rfl
      subst hq
      rfl
    · exact absurd h1 hcontra
  · have h2 : Sym2.mk (vTerm28 (tgt occ q)) (vGad28 occ (bin q)) =
        Sym2.mk (vGad28 occ' (Fin.castSucc j')) (vGad28 occ' centre7) := h
    rcases sym2_mk_eq_cases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 hcontra
    · exact absurd h1 hcontra
  · have h2 : Sym2.mk (vGad28 occ (Fin.castSucc j)) (vGad28 occ centre7) =
        Sym2.mk (vTerm28 (tgt occ' q')) (vGad28 occ' (bin q')) := h
    rcases sym2_mk_eq_cases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1.symm hcontra
    · exact absurd h2.symm hcontra
  · have h2 : Sym2.mk (vGad28 occ (Fin.castSucc j)) (vGad28 occ centre7) =
        Sym2.mk (vGad28 occ' (Fin.castSucc j')) (vGad28 occ' centre7) := h
    rcases sym2_mk_eq_cases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hg := hgad h1
      have hj : j = j' := Fin.castSucc_injective 6 hg.2
      obtain ⟨hocc_eq, -⟩ := hg
      subst hocc_eq
      subst hj
      rfl
    · exfalso
      have hg := hgad h1
      have hv : j.val = 6 := congrArg Fin.val hg.2
      have := j.isLt
      omega

/-- Adjacency in the star gadget is exactly being an abstract edge. -/
private lemma adj_iff_exists_ends28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    {x y : Viii t} :
    (gadGraphIii tgt bin).Adj x y ↔
      ∃ a, endsA28 tgt bin a = Sym2.mk x y := by
  constructor
  · intro h
    rcases h with ⟨occ, j, c, q, rfl, rfl, hbin, htgt⟩ |
      ⟨occ, j, c, q, rfl, rfl, hbin, htgt⟩ | ⟨occ, j, k, rfl, rfl, h1⟩
    · refine ⟨⟨occ, Sum.inl q⟩, ?_⟩
      show endsGad28 tgt bin occ (Sum.inl q) =
        Sym2.mk (vTerm28 c) (vGad28 occ j)
      have heq : endsGad28 tgt bin occ (Sum.inl q) =
          Sym2.mk (vTerm28 (tgt occ q)) (vGad28 occ (bin q)) := rfl
      rw [heq, htgt, hbin]
    · refine ⟨⟨occ, Sum.inl q⟩, ?_⟩
      show endsGad28 tgt bin occ (Sum.inl q) =
        Sym2.mk (vGad28 occ j) (vTerm28 c)
      have heq : endsGad28 tgt bin occ (Sum.inl q) =
          Sym2.mk (vTerm28 (tgt occ q)) (vGad28 occ (bin q)) := rfl
      rw [heq, htgt, hbin, sym2_mk_comm28]
    · rcases h1 with ⟨hj, hk⟩ | ⟨hj, hk⟩
      · have hjc : j = centre7 := Fin.ext hj
        subst hjc
        refine ⟨⟨occ, Sum.inr ⟨k.val, hk⟩⟩, ?_⟩
        show endsGad28 tgt bin occ (Sum.inr ⟨k.val, hk⟩) =
          Sym2.mk (vGad28 occ centre7) (vGad28 occ k)
        have e1 : Fin.castSucc ⟨k.val, hk⟩ = k := Fin.ext rfl
        have heq : endsGad28 tgt bin occ (Sum.inr ⟨k.val, hk⟩) =
            Sym2.mk (vGad28 occ (Fin.castSucc ⟨k.val, hk⟩)) (vGad28 occ centre7) := rfl
        rw [heq, e1, sym2_mk_comm28]
      · have hkc : k = centre7 := Fin.ext hj
        subst hkc
        refine ⟨⟨occ, Sum.inr ⟨j.val, hk⟩⟩, ?_⟩
        show endsGad28 tgt bin occ (Sum.inr ⟨j.val, hk⟩) =
          Sym2.mk (vGad28 occ j) (vGad28 occ centre7)
        have e1 : Fin.castSucc ⟨j.val, hk⟩ = j := Fin.ext rfl
        have heq : endsGad28 tgt bin occ (Sum.inr ⟨j.val, hk⟩) =
            Sym2.mk (vGad28 occ (Fin.castSucc ⟨j.val, hk⟩)) (vGad28 occ centre7) := rfl
        rw [heq, e1]
  · rintro ⟨⟨occ, g⟩, h⟩
    rcases g with q | j
    · have h2 : Sym2.mk (vTerm28 (tgt occ q)) (vGad28 occ (bin q)) =
          Sym2.mk x y := h
      rcases sym2_mk_eq_cases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨occ, bin q, tgt occ q, q, h1.symm, h2.symm, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨occ, bin q, tgt occ q, q, h1.symm, h2.symm, rfl, rfl⟩)
    · have h2 : Sym2.mk (vGad28 occ (Fin.castSucc j)) (vGad28 occ centre7) =
          Sym2.mk x y := h
      rcases sym2_mk_eq_cases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨occ, Fin.castSucc j, centre7, h1.symm, h2.symm,
          Or.inr ⟨centre7_val, j.isLt⟩⟩)
      · exact Or.inr (Or.inr ⟨occ, centre7, Fin.castSucc j, h2.symm, h1.symm,
          Or.inl ⟨centre7_val, j.isLt⟩⟩)

private lemma edgeSet_eq_range28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7) :
    (gadGraphIii tgt bin).edgeSet = Set.range (endsA28 tgt bin) := by
  ext s
  induction s using Sym2.inductionOn with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet, adj_iff_exists_ends28]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, ha⟩

private lemma edgeSet_ncard28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 7) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 30), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j →
      tgt occ q₂ = c → q₁ = q₂) :
    (gadGraphIii tgt bin).edgeSet.ncard = 2736 * t := by
  rw [edgeSet_eq_range28, Set.ncard_range_of_injective (endsA_injective28 tgt bin hdist)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcard : ∀ occ : Fin t × Fin 76, Fintype.card (GadEdge28 occ) = 36 := by
    intro occ
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  simp_rw [hcard]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  simp only [smul_eq_mul]
  ring

/-- No nonempty 6-divisible subgraph of the star gadget graph on `Viii t`. -/
private lemma not_simpleHasDiv28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hcap : ∀ j : Fin 6, (Finset.univ.filter fun q => bin q = Fin.castSucc j).card = 5)
    (hbin : ∀ q, (bin q).val ≠ 6)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 7) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 30), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j →
      tgt occ q₂ = c → q₁ = q₂)
    (hresid : ∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)), c.val < 15 * t →
      (((Finset.univ.filter fun q => tgt occ q = c).card : ℕ) : ZMod 6) =
        extTerm28 occ c)
    (hs : ZeroSumFree seqS) :
    ¬ ∃ F : Finset (Sym2 (Viii t)), (↑F : Set (Sym2 (Viii t))) ⊆
      (gadGraphIii tgt bin).edgeSet ∧ F.Nonempty ∧
      ∀ v, 6 ∣ (F.filter fun e => v ∈ e).card := by
  rintro ⟨F, hFsub, hFne, hFdiv⟩
  apply not_exists_div_abstract28 tgt bin hcap hbin hresid hs
  have hinj := endsA_injective28 tgt bin hdist
  refine ⟨Finset.univ.filter (fun a => endsA28 tgt bin a ∈ F), ?_, ?_⟩
  · obtain ⟨s, hsF⟩ := hFne
    have hsedge : s ∈ (gadGraphIii tgt bin).edgeSet :=
      hFsub (Finset.mem_coe.mpr hsF)
    rw [edgeSet_eq_range28] at hsedge
    obtain ⟨a, ha⟩ := hsedge
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by rw [ha]; exact hsF⟩⟩
  · intro v
    have hcard : ((Finset.univ.filter (fun a => endsA28 tgt bin a ∈ F)).filter
        (fun e => v ∈ endsA28 tgt bin e)).card =
        (F.filter fun e => v ∈ e).card := by
      have hEq : ((Finset.univ.filter (fun a => endsA28 tgt bin a ∈ F)).filter
          (fun e => v ∈ endsA28 tgt bin e)).image (endsA28 tgt bin) =
          F.filter (fun e => v ∈ e) := by
        ext s
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ⟨haF, hva⟩, rfl⟩
          exact ⟨haF, hva⟩
        · rintro ⟨hsF, hvs⟩
          have hsedge : s ∈ (gadGraphIii tgt bin).edgeSet :=
            hFsub (Finset.mem_coe.mpr hsF)
          rw [edgeSet_eq_range28] at hsedge
          obtain ⟨a, ha⟩ := hsedge
          exact ⟨a, ⟨by rw [ha]; exact hsF, by rw [ha]; exact hvs⟩, ha⟩
      rw [← hEq, Finset.card_image_of_injective _ hinj]
    rw [hcard]
    exact hFdiv v

/-- Equivalence `Viii t ≃ Fin (547 * t + 1)` from the cardinal count. -/
private noncomputable def equivViii (t : ℕ) : Viii t ≃ Fin (547 * t + 1) :=
  Fintype.equivFinOfCardEq (card_Viii t)

/-- Transport of the star gadget graph along `equivViii t`. -/
private def transportedGraph28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7) :
    SimpleGraph (Fin (547 * t + 1)) where
  Adj x y := (gadGraphIii tgt bin).Adj ((equivViii t).symm x) ((equivViii t).symm y)
  symm := by
    constructor
    intro x y h
    exact h.symm
  loopless := by
    constructor
    intro x h
    exact (gadGraphIii tgt bin).loopless.irrefl _ h

private lemma sym2_map_injective28 {α β : Type*} (f : α → β)
    (hf : Function.Injective f) : Function.Injective (Sym2.map f) := by
  intro s1 s2 h
  induction s1 using Sym2.inductionOn with
  | _ a b =>
    induction s2 using Sym2.inductionOn with
    | _ c d =>
      rw [Sym2.map_mk, Sym2.map_mk] at h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf h1, hf h2]
      · rw [hf h1, hf h2]
        exact sym2_mk_comm28 d c

private lemma transported_edgeSet28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7) :
    (transportedGraph28 tgt bin).edgeSet =
      Sym2.map (equivViii t) '' (gadGraphIii tgt bin).edgeSet := by
  ext s
  induction s using Sym2.inductionOn with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      refine ⟨Sym2.mk ((equivViii t).symm x) ((equivViii t).symm y), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet]
        exact h
      · simp [Sym2.map_mk]
    · rintro ⟨s', hs', heq⟩
      induction s' using Sym2.inductionOn with
      | _ a b =>
        rw [Sym2.map_mk] at heq
        rw [SimpleGraph.mem_edgeSet] at hs'
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · show (gadGraphIii tgt bin).Adj ((equivViii t).symm ((equivViii t) a))
            ((equivViii t).symm ((equivViii t) b))
          simp only [Equiv.symm_apply_apply]
          exact hs'
        · show (gadGraphIii tgt bin).Adj ((equivViii t).symm ((equivViii t) b))
            ((equivViii t).symm ((equivViii t) a))
          simp only [Equiv.symm_apply_apply]
          exact hs'.symm

private lemma transported_ncard28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 7) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 30), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j →
      tgt occ q₂ = c → q₁ = q₂) :
    (transportedGraph28 tgt bin).edgeSet.ncard = 2736 * t := by
  rw [transported_edgeSet28,
    Set.ncard_image_of_injective _
      (sym2_map_injective28 _ (equivViii t).injective),
    edgeSet_ncard28 tgt bin hdist]

private lemma transported_colorable28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hbin : ∀ q, (bin q).val ≠ 6) :
    (transportedGraph28 tgt bin).Colorable 2 := by
  refine ⟨⟨fun x => gadColorIii ((equivViii t).symm x), ?_⟩⟩
  intro x y hxy
  exact gadColorIii_ne tgt bin hbin hxy

/-- No nonempty 6-divisible subgraph of the transported graph. -/
private lemma transported_not_hasDiv28 {t : ℕ}
    (tgt : (Fin t × Fin 76) → Fin 30 → Fin (15 * t + 1)) (bin : Fin 30 → Fin 7)
    (hcap : ∀ j : Fin 6, (Finset.univ.filter fun q => bin q = Fin.castSucc j).card = 5)
    (hbin : ∀ q, (bin q).val ≠ 6)
    (hdist : ∀ (occ : Fin t × Fin 76) (j : Fin 7) (c : Fin (15 * t + 1))
      (q₁ q₂ : Fin 30), bin q₁ = j → tgt occ q₁ = c → bin q₂ = j →
      tgt occ q₂ = c → q₁ = q₂)
    (hresid : ∀ (occ : Fin t × Fin 76) (c : Fin (15 * t + 1)), c.val < 15 * t →
      (((Finset.univ.filter fun q => tgt occ q = c).card : ℕ) : ZMod 6) =
        extTerm28 occ c)
    (hs : ZeroSumFree seqS) :
    ¬ SimpleHasDivSubgraph (transportedGraph28 tgt bin) 6 := by
  intro hdiv
  obtain ⟨F, hFsub, hFne, hFdiv⟩ := hdiv
  apply not_simpleHasDiv28 tgt bin hcap hbin hdist hresid hs
  have hmapid : ∀ s : Sym2 (Viii t),
      Sym2.map (equivViii t).symm (Sym2.map (equivViii t) s) = s := by
    intro s
    induction s using Sym2.inductionOn with
    | _ a b => simp [Sym2.map_mk]
  refine ⟨F.image (Sym2.map (equivViii t).symm), ?_, Finset.image_nonempty.mpr hFne, ?_⟩
  · intro s hs
    obtain ⟨s', hs'F, hs'eq⟩ :=
      Finset.mem_image.mp (Finset.mem_coe.mp hs)
    subst hs'eq
    have hs'edge : s' ∈ (transportedGraph28 tgt bin).edgeSet :=
      hFsub (Finset.mem_coe.mpr hs'F)
    rw [transported_edgeSet28] at hs'edge
    obtain ⟨s0, hs0, hs0eq⟩ := hs'edge
    have hss0 : Sym2.map (equivViii t).symm s' = s0 := by
      rw [← hs0eq]
      exact hmapid s0
    rw [hss0]
    exact hs0
  · intro v
    have hcard : ((F.image (Sym2.map (equivViii t).symm)).filter
        (fun s => v ∈ s)).card =
        (F.filter fun s => (equivViii t) v ∈ s).card := by
      have hEq : (F.filter fun s => (equivViii t) v ∈ s).image
          (Sym2.map (equivViii t).symm) =
          (F.image (Sym2.map (equivViii t).symm)).filter (fun s => v ∈ s) := by
        ext s
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨s', ⟨hs'F, hvs'⟩, rfl⟩
          refine ⟨⟨s', hs'F, rfl⟩, ?_⟩
          exact Sym2.mem_map.mpr ⟨(equivViii t) v, hvs',
            Equiv.symm_apply_apply (equivViii t) v⟩
        · rintro ⟨⟨s', hs'F, rfl⟩, hvs⟩
          refine ⟨s', ⟨hs'F, ?_⟩, rfl⟩
          obtain ⟨a, ha, h⟩ := Sym2.mem_map.mp hvs
          have hav : a = (equivViii t) v := by
            have h2 := congrArg (equivViii t) h
            simpa using h2
          rw [hav] at ha
          exact ha
      rw [← hEq, Finset.card_image_of_injective _
        (sym2_map_injective28 _ (equivViii t).symm.injective)]
    rw [hcard]
    exact hFdiv ((equivViii t) v)

/-- Component (iii) of Ning's Theorem 3: for every `t ≥ 1`, a bipartite
simple graph on `547 * t + 1` vertices with `2736 * t` edges and no
nonempty `6`-divisible subgraph. Modulo the two flagged gaps
`seqS_zeroSumFree_open28` and `exists_assignment_iii` above. -/
theorem comp_iii_bip (t : ℕ) (ht : 1 ≤ t) :
    ∃ G : SimpleGraph (Fin (547 * t + 1)), G.Colorable 2 ∧
      G.edgeSet.ncard = 2736 * t ∧ ¬ SimpleHasDivSubgraph G 6 := by
  obtain ⟨tgt, bin, hcap, hbin, hdist, hresid⟩ := exists_assignment_iii t ht
  exact ⟨transportedGraph28 tgt bin, transported_colorable28 tgt bin hbin,
    transported_ncard28 tgt bin hdist,
    transported_not_hasDiv28 tgt bin hcap hbin hdist hresid seqS_zeroSumFree_open28⟩
end Ning2026AFK

theorem solution (t : ℕ) (ht : 1 ≤ t) :
    (∃ G : Ning2026AFK.LMG (44 * t + 1) (221 * t), ¬ G.HasDivSubgraph 6) ∧
      (∃ G : SimpleGraph (Fin (471 * t + 1)), G.edgeSet.ncard = 2356 * t ∧
        ¬ Ning2026AFK.SimpleHasDivSubgraph G 6) ∧
      (∃ G : SimpleGraph (Fin (547 * t + 1)), G.Colorable 2 ∧
        G.edgeSet.ncard = 2736 * t ∧ ¬ Ning2026AFK.SimpleHasDivSubgraph G 6) :=
  ⟨Ning2026AFK.comp_i_lmg t ht, Ning2026AFK.comp_ii_simple t ht,
    Ning2026AFK.comp_iii_bip t ht⟩
