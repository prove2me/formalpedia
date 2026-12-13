-- Prove2me | Definitions.hex_98.hex_b8.Def_DSubmissionAdaptiveNativeAdaptiveLinearCover
-- name    : DSubmissionAdaptiveNativeAdaptiveLinearCover
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:58:34.725851+00:00
-- url     : https://prove2.me/theorems/98b822cf-ce2c-5206-8bce-8d5e8401995a
-- title:
--   D module Submission.AdaptiveNative.AdaptiveLinearCover
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # First-hit linear difference masks and their Walsh convolution

A round is a tuple of binary coefficient vectors, one per differing letter.
Its mask records the first round separating a difference. After pivot kernel
coordinates, every source colour has the same XOR convolution on those
coordinate bits. -/

namespace AdaptiveDFT.AdaptiveLinearCover
noncomputable section
open Finset
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Bits (ι : Type*) := ι → Bit
abbrev Letter (b : ℕ) := Bits (Fin b)
abbrev Tuple (s b : ℕ) := Fin s → Letter b
abbrev Rounds (k s b : ℕ) := Fin k → Tuple s b

variable {ι : Type*} [Fintype ι] {k s b : ℕ}

def dot (x y : Bits ι) : Bit := ∑ i, x i * y i

theorem dot_comm (x y : Bits ι) : dot x y = dot y x := by simp [dot,mul_comm]
theorem dot_add (x y z : Bits ι) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

/-- Separation depends only on the parity of each form evaluated on its difference. -/
def separates (forms z : Tuple s b) : Prop := ∀ i, dot (forms i) (z i) = 1

def firstHit (forms : Rounds k s b) (j : Fin k) (z : Tuple s b) : Prop :=
  separates (forms j) z ∧ ∀ i < j, ¬ separates (forms i) z

theorem firstHit_unique (forms : Rounds k s b) {i j : Fin k} {z : Tuple s b}
    (hi : firstHit forms i z) (hj : firstHit forms j z) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj.2 i h hi.1)
  · exact h
  · exact False.elim (hi.2 j h hj.1)

theorem firstHit_exists (forms : Rounds k s b) {z : Tuple s b} (h : ∃ j, separates (forms j) z) :
    ∃! j, firstHit forms j z := by
  classical
  let good := univ.filter fun j => separates (forms j) z
  have hn : good.Nonempty := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let j := good.min' hn
  have hj : firstHit forms j z := by
    refine ⟨(mem_filter.mp (good.min'_mem hn)).2, ?_⟩
    intro i hij hi
    exact (not_lt_of_ge (good.min'_le _ (mem_filter.mpr ⟨mem_univ _, hi⟩))) hij
  exact ⟨j,hj,fun _ hi => firstHit_unique forms hi hj⟩

def shift (r : Tuple s b) (c : Bits (Fin s)) : Tuple s b := fun i t => c i * r i t

theorem shift_complement (r : Tuple s b) (c : Bits (Fin s)) :
    shift r c + shift r (c+1) = r := by
  funext i t
  change c i * r i t + (c i + 1) * r i t = r i t
  simp [add_mul, ← add_assoc, CharTwo.add_self_eq_zero]

/-- Opposite coset labels have XOR independent of their source colour vector. -/
theorem opposite_difference (r u v : Tuple s b) (c : Bits (Fin s)) :
    (u+shift r c) + (v+shift r (c+1)) = u+v+r := by
  calc _ = u+v+(shift r c+shift r (c+1)) := by abel
       _ = _ := by rw [shift_complement]

variable {K : Type*}

/-- The tap at a short kernel coordinate uses its translated difference tuple. -/
def tap (forms : Rounds k s b) (j : Fin k) (r : Tuple s b)
    (chart : Bits K →ₗ[Bit] Tuple s b) (h : Bits K) : ℂ :=
  by classical exact if firstHit forms j (chart h+r) then 1 else 0

/-- The first-hit matrix is precisely the XOR tap, simultaneously for every source colour. -/
theorem firstHit_matrix (forms : Rounds k s b) (j : Fin k) (r : Tuple s b)
    (chart : Bits K →ₗ[Bit] Tuple s b) (c : Bits (Fin s)) (u v : Bits K) :
    (by classical exact if firstHit forms j ((chart u+shift r c)+(chart v+shift r (c+1))) then (1:ℂ) else 0) =
      tap forms j r chart (u+v) := by
  classical
  simp [tap, opposite_difference]

variable [Fintype K]

def sign (t : Bit) : ℂ := if t=0 then 1 else -1
theorem sign_add (t u : Bit) : sign (t+u) = sign t * sign u := by
  have hc : ∀ a : Bit, a=0 ∨ a=1 := by decide
  rcases hc t with rfl|rfl <;> rcases hc u with rfl|rfl <;> norm_num [sign,CharTwo.add_self_eq_zero]
  decide
/-- The binary character for a pair of frequency and position indices. -/
def chi (t x : Bits K) := sign (dot t x)
theorem chi_add (t x y : Bits K) : chi t (x+y) = chi t x * chi t y := by
  simp [chi, dot_add, sign_add]
theorem chi_comm (t x : Bits K) : chi t x = chi x t := by rw [chi, dot_comm]; rfl

omit [Fintype K] in
theorem bits_twice (x : Bits K) : x+x=0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

variable [DecidableEq K]

theorem shift_sum (a : Bits K) (f : Bits K → ℂ) : ∑ x, f (a+x) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

/-- The complete character sum vanishes off the zero position. -/
theorem orthogonal (x : Bits K) : ∑ t, chi t x = if x=0 then (Fintype.card (Bits K) : ℂ) else 0 := by
  classical
  by_cases hx : x=0
  · subst x
    simp [chi, dot, sign]
  rw [if_neg hx]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact hx (funext hh)
  have hx1 : x i = 1 := by
    have hc : ∀ a : Bit, a=0 ∨ a=1 := by decide
    exact (hc _).resolve_left hi
  let e : Bits K := Pi.single i 1
  have he : chi e x = -1 := by simp [chi, dot, e, Pi.single_apply, ite_mul, hx1, sign]
  have hh := shift_sum e (fun t => chi t x)
  have ha (t : Bits K) : chi (e+t) x = -chi t x := by
    rw [chi_comm, chi_add, chi_comm x, he, chi_comm x, neg_one_mul]
  simp only [ha, sum_neg_distrib] at hh
  linear_combination -(1/2:ℂ)*hh

/-- Unnormalized binary Walsh transform on the kernel-coordinate bits. -/
def walsh (f : Bits K → ℂ) (t : Bits K) := ∑ x, chi t x * f x

/-- Walsh twice multiplies each independent entry by the kernel cardinality. -/
theorem walsh_twice (f : Bits K → ℂ) (y : Bits K) :
    walsh (walsh f) y = Fintype.card (Bits K) * f y := by
  classical
  unfold walsh
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ x, (∑ t, chi t (y+x)) * f x := by
      simp_rw [sum_mul, chi_add, mul_assoc]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro t _
      rw [chi_comm y t]
    _ = _ := by
      have hz (x : Bits K) : y+x=0 ↔ x=y := by
        constructor
        · intro h
          calc x = (y+y)+x := by rw [bits_twice, zero_add]
               _ = y := by rw [add_assoc,h,add_zero]
        · rintro rfl
          exact bits_twice _
      simp [orthogonal,hz,ite_mul]

def convolution (mask f : Bits K → ℂ) (v : Bits K) := ∑ u, mask (v+u) * f u

theorem walsh_convolution (mask f : Bits K → ℂ) (t : Bits K) :
    walsh (convolution mask f) t = walsh mask t * walsh f t := by
  classical
  unfold walsh convolution
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ u, (∑ v, chi t (u+v) * mask v) * f u := by
      apply sum_congr rfl
      intro u _
      rw [sum_mul, ← shift_sum u (fun v => chi t (u+v) * mask v * f u)]
      have cancel (x : Bits K) : u+(u+x)=x := by rw [← add_assoc, bits_twice, zero_add]
      simp only [cancel, mul_assoc]
      simp [add_comm u]
    _ = _ := by
      apply sum_congr rfl
      intro u _
      simp_rw [chi_add, mul_assoc, ← mul_sum]
      ring

/-- The two short unnormalized Walsh transforms and a precomputed dyadic
spectrum apply the first-hit mask to arbitrary independent rows. -/
theorem xor_mix (mask f : Bits K → ℂ) (v : Bits K) :
    walsh (fun t => (walsh mask t / Fintype.card (Bits K)) * walsh f t) v = convolution mask f v := by
  classical
  have hn : (Fintype.card (Bits K) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = walsh (walsh (convolution mask f)) v / Fintype.card (Bits K) := by
      change (∑ t, chi v t * ((walsh mask t / _) * walsh f t)) = (∑ t, chi v t * walsh (convolution mask f) t) / _
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro t _
      rw [walsh_convolution]
      ring
    _ = _ := by rw [walsh_twice]; field_simp

theorem firstHit_walsh (forms : Rounds k s b) (j : Fin k) (r : Tuple s b)
    (chart : Bits K →ₗ[Bit] Tuple s b) (c : Bits (Fin s)) (f : Bits K → ℂ) (v : Bits K) :
    walsh (fun t => walsh (tap forms j r chart) t / Fintype.card (Bits K) * walsh f t) v =
      ∑ u, (by classical exact if firstHit forms j ((chart u+shift r c)+(chart v+shift r (c+1)))
        then (1:ℂ) else 0) * f u := by
  rw [xor_mix]
  simp [convolution, firstHit_matrix, add_comm v]

/-! ## The pivot-deletion chart used by the numerical kernel enumeration -/

abbrev FreeBit (p : Fin s → Fin b) := (i : Fin s) × {j : Fin b // j ≠ p i}

def representative (p : Fin s → Fin b) : Tuple s b := fun i => Pi.single (p i) 1

def insertZero (p : Fin s → Fin b) (u : Bits (FreeBit p)) : Tuple s b :=
  fun i j => if h : j=p i then 0 else u ⟨i,⟨j,h⟩⟩

theorem dot_single (a : Letter b) (j : Fin b) : dot a (Pi.single j 1) = a j := by
  classical
  simp [dot,Pi.single_apply,mul_ite]

theorem dot_smul (a x : Letter b) (c : Bit) : dot a (c • x) = c * dot a x := by
  simp [dot, Finset.mul_sum, mul_left_comm, Pi.smul_apply, smul_eq_mul]

theorem insert_add (p : Fin s → Fin b) (u v : Bits (FreeBit p)) :
    insertZero p (u+v) = insertZero p u + insertZero p v := by
  funext i j
  by_cases h : j=p i <;> simp [insertZero,h]
theorem insert_smul (p : Fin s → Fin b) (u : Bits (FreeBit p)) (c : Bit) :
    insertZero p (c • u) = c • insertZero p u := by
  funext i j
  by_cases h : j=p i <;> simp [insertZero,h]

/-- Insert a zero at each selected pivot, then correct that bit by the form parity. -/
def pivotChart (a : Tuple s b) (p : Fin s → Fin b) : Bits (FreeBit p) →ₗ[Bit] Tuple s b where
  toFun u := fun i => insertZero p u i + dot (a i) (insertZero p u i) • representative p i
  map_add' u v := by
    rw [insert_add]
    funext i
    simp [dot_add, add_smul]
    abel
  map_smul' c u := by
    rw [insert_smul]
    funext i
    simp [dot_smul, smul_add, smul_smul]

theorem free_value (a : Tuple s b) (p : Fin s → Fin b) (u : Bits (FreeBit p)) (i : Fin s)
    (j : Fin b) (h : j ≠ p i) : pivotChart a p u i j = u ⟨i,⟨j,h⟩⟩ := by
  simp [pivotChart, insertZero, representative, h]

def project (p : Fin s → Fin b) (x : Tuple s b) : Bits (FreeBit p) := fun t => x t.1 t.2.1

theorem project_pivotChart (a : Tuple s b) (p : Fin s → Fin b) (u : Bits (FreeBit p)) :
    project p (pivotChart a p u) = u := by
  funext ⟨i,⟨j,h⟩⟩
  exact free_value a p u i j h

theorem pivot_kernel (a : Tuple s b) (p : Fin s → Fin b) (hp : ∀ i, a i (p i) = 1)
    (u : Bits (FreeBit p)) (i : Fin s) : dot (a i) (pivotChart a p u i) = 0 := by
  change dot _ (insertZero p u i + _ • representative p i) = _
  simp [dot_add, dot_smul, representative, dot_single, hp, CharTwo.add_self_eq_zero]

theorem insert_project (p : Fin s → Fin b) (x : Tuple s b) (i : Fin s) :
    x i = insertZero p (project p x) i + x i (p i) • representative p i := by
  funext j
  by_cases h : j = p i <;> simp [insertZero,project,representative,h]

theorem pivotChart_surj (a : Tuple s b) (p : Fin s → Fin b) (hp : ∀ i, a i (p i) = 1)
    (x : Tuple s b) (hx : ∀ i, dot (a i) (x i) = 0) : pivotChart a p (project p x) = x := by
  funext i
  have h := hx i
  rw [insert_project p x i, dot_add,dot_smul,representative,dot_single,hp,mul_one] at h
  have he : dot (a i) (insertZero p (project p x) i) = x i (p i) := by
    calc _ = (dot (a i) (insertZero p (project p x) i)+x i (p i))+x i (p i) := by simp [add_assoc,CharTwo.add_self_eq_zero]
         _ = _ := by simp [h]
  change insertZero p (project p x) i + _ • representative p i = x i
  rw [he,← insert_project]

theorem pivot_separates (a : Tuple s b) (p : Fin s → Fin b) (hp : ∀ i, a i (p i) = 1) :
    separates a (representative p) := by
  intro i
  simp [representative, dot_single,hp]

theorem successful_has_pivots (a z : Tuple s b) (hz : separates a z) :
    ∃ p : Fin s → Fin b, ∀ i, a i (p i) = 1 := by
  classical
  have h (i : Fin s) : ∃ j, a i j=1 := by
    by_contra! hn
    have hzero (j : Fin b) : a i j=0 := by
      have hc : ∀ u : Bit, u=0 ∨ u=1 := by decide
      exact (hc _).resolve_right (hn j)
    have hh := hz i
    simp [dot,hzero] at hh
  choose p hp using h
  exact ⟨p,hp⟩

theorem kernel_width (p : Fin s → Fin b) : Fintype.card (FreeBit p) = s*(b-1) := by
  classical
  simp [FreeBit, Fintype.card_sigma, Fintype.card_subtype_compl]

/-- The opposite source/destination colour cosets partition all endpoint words. -/
def cosetLabel (a : Tuple s b) (p : Fin s → Fin b) (c : Bits (Fin s)) (u : Bits (FreeBit p)) :=
  pivotChart a p u + shift (representative p) c

def cosetColour (a x : Tuple s b) : Bits (Fin s) := fun i => dot (a i) (x i)

theorem colour_of_label (a : Tuple s b) (p : Fin s → Fin b) (hp : ∀ i, a i (p i)=1)
    (c : Bits (Fin s)) (u : Bits (FreeBit p)) : cosetColour a (cosetLabel a p c u) = c := by
  funext i
  change dot (a i) (pivotChart a p u i + c i • representative p i) = _
  simp [dot_add,pivot_kernel _ _ hp,dot_smul,representative,dot_single,hp]

theorem project_of_label (a : Tuple s b) (p : Fin s → Fin b) (c : Bits (Fin s)) (u : Bits (FreeBit p)) :
    project p (cosetLabel a p c u) = u := by
  funext ⟨i,⟨j,h⟩⟩
  simp [project, cosetLabel, shift, representative, h, free_value]

theorem label_reconstruct (a : Tuple s b) (p : Fin s → Fin b) (hp : ∀ i, a i (p i)=1) (x : Tuple s b) :
    cosetLabel a p (cosetColour a x) (project p x) = x := by
  let c := cosetColour a x
  let r := shift (representative p) c
  have hker (i : Fin s) : dot (a i) ((x+r) i) = 0 := by
    change dot (a i) (x i + c i • representative p i) = 0
    simp [dot_add, dot_smul, representative, dot_single, hp, c, cosetColour, CharTwo.add_self_eq_zero]
  have hproj : project p (x+r) = project p x := by
    funext ⟨i,⟨j,h⟩⟩
    simp [project,r,shift,representative,h]
  have he := pivotChart_surj a p hp (x+r) hker
  rw [hproj] at he
  change pivotChart a p (project p x) + r = x
  rw [he, add_assoc]
  have hr : r+r=0 := by funext i j; exact CharTwo.add_self_eq_zero (r i j)
  rw [hr,add_zero]

/-- Every endpoint lies in exactly one full coset, with every kernel row present. -/
def cosetEquiv (a : Tuple s b) (p : Fin s → Fin b) (hp : ∀ i, a i (p i)=1) :
    Bits (Fin s) × Bits (FreeBit p) ≃ Tuple s b where
  toFun t := cosetLabel a p t.1 t.2
  invFun x := (cosetColour a x,project p x)
  left_inv _ := Prod.ext (colour_of_label a p hp _ _) (project_of_label a p _ _)
  right_inv := label_reconstruct a p hp

/-- Every pair across opposite cosets differs on each of the active positions. -/
theorem opposite_ne (a : Tuple s b) (p : Fin s → Fin b) (hp : ∀ i, a i (p i)=1)
    (c : Bits (Fin s)) (u v : Bits (FreeBit p)) (i : Fin s) :
    cosetLabel a p c u i ≠ cosetLabel a p (c+1) v i := by
  intro h
  have hc := congrArg (dot (a i)) h
  change cosetColour a (cosetLabel a p c u) i = cosetColour a (cosetLabel a p (c+1) v) i at hc
  rw [colour_of_label a p hp, colour_of_label a p hp] at hc
  change c i = c i + 1 at hc
  exact one_ne_zero (add_left_cancel (show c i + 1 = c i + 0 by simpa using hc.symm))

/-- The short XOR transform has exactly one bit per nonpivot position. -/
theorem pivot_walsh (forms : Rounds k s b) (j : Fin k) (p : Fin s → Fin b)
    (c : Bits (Fin s)) (f : Bits (FreeBit p) → ℂ) (v : Bits (FreeBit p)) :
    let A := pivotChart (forms j) p
    let r := representative p
    walsh (fun t => walsh (tap forms j r A) t / (2 : ℂ)^(s*(b-1)) * walsh f t) v =
      ∑ u, (by classical exact if firstHit forms j ((A u+shift r c)+(A v+shift r (c+1)))
        then (1:ℂ) else 0) * f u := by
  have hc : Fintype.card (Bits (FreeBit p)) = 2^(s*(b-1)) := by
    simp [Bits, ZMod.card]
  simpa [hc] using firstHit_walsh forms j (representative p) (pivotChart (forms j) p) c f v

/-! ## The ordinary add/subtract butterfly for the short transform -/

theorem sum_bit (f : Bit → ℂ) : ∑ x, f x = f 0+f 1 := Fin.sum_univ_two f

/-- The Walsh matrix above is evaluated by the usual two branches and one
add/subtract butterfly at every pair of addresses. -/
theorem walsh_butterfly {n : ℕ} (f : Bits (Fin (n+1)) → ℂ) (t : Bit) (v : Bits (Fin n)) :
    walsh f (Fin.cons t v) =
      walsh (fun x => f (Fin.cons 0 x)) v + sign t * walsh (fun x => f (Fin.cons 1 x)) v := by
  classical
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Bit)
  have hsplit (a : Bit) (x : Bits (Fin n)) :
      chi (Fin.cons t v) (Fin.cons a x) = sign (t*a) * chi v x := by
    unfold chi dot
    rw [Fin.sum_univ_succ]
    simp [sign_add]
  calc
    _ = ∑ z : Bit × Bits (Fin n), chi (Fin.cons t v) (E z) * f (E z) :=
      Fintype.sum_equiv E.symm _ _ (fun _ => by simp)
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_bit]
      change (∑ x, chi (Fin.cons t v) (Fin.cons 0 x) * f _) +
        (∑ x, chi (Fin.cons t v) (Fin.cons 1 x) * f _) = _
      simp only [hsplit,mul_zero,mul_one,show sign 0=1 from rfl,one_mul,walsh,mul_sum,mul_assoc]
      rfl

/-- Scalar add/subtract operations for one materialized transform of width n. -/
def butterflyAdds : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*butterflyAdds n + 2^(n+1)

theorem butterflyAdds_eq (n : ℕ) : butterflyAdds n = n*2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [butterflyAdds,ih,pow_succ]; ring

/-- Both data transforms and the intervening elementwise scaling charge this
many scalar operations per independent data column. -/
theorem xor_mix_scalar_cost (p : Fin s → Fin b) :
    2*butterflyAdds (Fintype.card (FreeBit p)) + 2^(Fintype.card (FreeBit p)) =
      (2*(s*(b-1))+1) * 2^(s*(b-1)) := by rw [kernel_width,butterflyAdds_eq]; ring


end
end AdaptiveDFT.AdaptiveLinearCover


