-- Prove2me | solution 1 for PrimeGap186.trial_seven_transform_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:02:18.452092+00:00
-- url     : https://prove2.me/submissions/a8dbd9ca-dade-45cb-a027-8d57c492f9aa

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_21.hex_70.Thm_PrimeGap186_trial_dyadic_convolution
import Theorems.hex_3f.hex_a7.Thm_PrimeGap186_trial_seven_residue_recovery
open MeasureTheory Set PrimeGap186
private lemma squash (p x n : ℕ) :
    (((fun y : ℕ => y*y%p)^[n] x : ℕ) : ZMod p) = (x : ZMod p)^(2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ZMod.natCast_mod,Nat.cast_mul,ih,pow_succ,pow_mul,sq]
private lemma params (p x u : ℕ)
    (hx : (fun y : ℕ => y*y%p)^[17] x + 1 ≡ 0 [MOD p])
    (hu : u*262144 ≡ 1 [MOD p]) :
    (x : ZMod p)^(2^17 : ℕ) = -1 ∧ (u:ZMod p)*((2*2^17:ℕ):ZMod p) = 1 := by
  constructor
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero,squash] at h
    exact eq_neg_of_add_eq_zero_left h
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    rw [Nat.cast_mul,Nat.cast_one] at h
    exact h
private lemma mix (m r p x u : ℕ) (hr : r < 98264)
    (w : Fin m → ℕ) (a b : Fin m → ℕ → ℕ)
    (hx : (x : ZMod p)^(2^17 : ℕ) = -1)
    (hu : (u:ZMod p)*((2*2^17:ℕ):ZMod p) = 1) :
    let F := fun (v : ℕ → ℕ) (i : ℕ) =>
      ∑ j ∈ Finset.range 98264, (v j : ZMod p) * ((x:ZMod p)^i)^j
    (u:ZMod p) * (∑ i ∈ Finset.range 262144, ((x:ZMod p)^i)^(262144-r) *
      ∑ e, (w e:ZMod p) * (F (a e) i * F (b e) i)) =
    ((∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) : ℕ):ZMod p) := by
  intro F
  rw [Nat.cast_sum]
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Nat.cast_mul,Nat.cast_sum]
  have h := trial_dyadic_convolution 17 98264 r (x:ZMod p) u hx hu (by decide) hr
    (fun j => (a e j : ZMod p)) (fun j => (b e j : ZMod p))
  dsimp only at h
  simp only [Nat.cast_mul]
  rw [← h,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (u:ZMod p) * (((x:ZMod p)^i)^(262144-r) * (w e * (F (a e) i * F (b e) i))) =
    w e * (u * (((x:ZMod p)^i)^(262144-r) * (F (a e) i * F (b e) i)))
  ring

set_option maxHeartbeats 3600000 in
theorem solution (m r v : ℕ) (hr : r < 98264) (w : Fin m → ℕ)
    (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range 98264, a e i) * (∑ j ∈ Finset.range 98264, b e j)
    let F := fun (p x : ℕ) (v : ℕ → ℕ) (i : ℕ) =>
      ∑ j ∈ Finset.range 98264, (v j : ZMod p) * ((x:ZMod p)^i)^j
    let V := fun p x u : ℕ => (u:ZMod p) * (∑ i ∈ Finset.range 262144,
      ((x:ZMod p)^i)^(262144-r) * ∑ e, (w e:ZMod p) * (F p x (a e) i * F p x (b e) i))
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → v ≤ mass →
    (v : ZMod 2305843009211596801) = V 2305843009211596801 1847831112329951780 2305834213118574601 →
    (v : ZMod 2305843009210023937) = V 2305843009210023937 916529243161027967 2305834213117001743 →
    (v : ZMod 2305843009208713217) = V 2305843009208713217 1425140121688322610 2305834213115691028 →
    (v : ZMod 2305843009202159617) = V 2305843009202159617 2059109982532564674 2305834213109137453 →
    (v : ZMod 2305843009200586753) = V 2305843009200586753 2080346631511228614 2305834213107564595 →
    (v : ZMod 2305843009196916737) = V 2305843009196916737 1462658780448565432 2305834213103894593 →
    (v : ZMod 2305843009195868161) = V 2305843009195868161 1349052654207561213 2305834213102846021 →
    v = ∑ e, w e * ∑ j ∈ Finset.range (r+1), a e j * b e (r-j) := by
  intro mass F V hm hv h0 h1 h2 h3 h4 h5 h6
  apply trial_seven_residue_recovery 98264 m r v hr w a b hm hv
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨hx,hu⟩ := params 2305843009211596801 1847831112329951780 2305834213118574601 (by decide) (by decide)
    exact h0.trans (mix m r _ _ _ hr w a b hx hu)
  · obtain ⟨hx,hu⟩ := params 2305843009210023937 916529243161027967 2305834213117001743 (by decide) (by decide)
    exact h1.trans (mix m r _ _ _ hr w a b hx hu)
  · obtain ⟨hx,hu⟩ := params 2305843009208713217 1425140121688322610 2305834213115691028 (by decide) (by decide)
    exact h2.trans (mix m r _ _ _ hr w a b hx hu)
  · obtain ⟨hx,hu⟩ := params 2305843009202159617 2059109982532564674 2305834213109137453 (by decide) (by decide)
    exact h3.trans (mix m r _ _ _ hr w a b hx hu)
  · obtain ⟨hx,hu⟩ := params 2305843009200586753 2080346631511228614 2305834213107564595 (by decide) (by decide)
    exact h4.trans (mix m r _ _ _ hr w a b hx hu)
  · obtain ⟨hx,hu⟩ := params 2305843009196916737 1462658780448565432 2305834213103894593 (by decide) (by decide)
    exact h5.trans (mix m r _ _ _ hr w a b hx hu)
  · obtain ⟨hx,hu⟩ := params 2305843009195868161 1349052654207561213 2305834213102846021 (by decide) (by decide)
    exact h6.trans (mix m r _ _ _ hr w a b hx hu)
