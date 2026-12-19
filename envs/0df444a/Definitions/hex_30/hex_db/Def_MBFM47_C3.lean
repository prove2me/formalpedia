-- Prove2me | Definitions.hex_30.hex_db.Def_MBFM47_C3
-- name    : MBFM47_C3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T01:44:22.680292+00:00
-- url     : https://prove2.me/theorems/30dbf21c-ac8b-5ee8-b9c0-69149d530762
-- title:
--   Theorem 4.7 program library (C3)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 4.7 mechanism (Multidimensional Budget-Feasible Mechanism Design, Section 4). It contains machine-level semantics lemmas, a high-level language with a verified compiler to the oracle RAM, the parametric LP solver for $\mathrm{BFLP}$/$\mathrm{CDLP}$ (two-constraint linear programs solved with demand queries), and the correctness, work bounds, and output law of each program stage. It is consumed by the proof of `MultidimBFM.theorem_4_7_v2_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design, Theorem 4.7 and Lemma 4.9 (polynomial-time implementation)

import Definitions.hex_42.hex_37.Def_MBFM47_C2


namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

end P47



namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

theorem SolE_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem SolE_size_add (x y : ℕ) : Nat.size (x + y) ≤ max (Nat.size x) (Nat.size y) + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := Nat.lt_size_self x
  have h2 := Nat.lt_size_self y
  have h3 : 2 ^ Nat.size x ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h4 : 2 ^ Nat.size y ≤ 2 ^ max (Nat.size x) (Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

theorem SolE_bQ_frac (x y : ℤ) (hy : y ≠ 0) :
    bitSizeQ ((x : ℚ) / y) ≤ Nat.size x.natAbs + Nat.size y.natAbs := by
  unfold bitSizeQ
  rw [← Rat.divInt_eq_div]
  have hn : ((Rat.divInt x y).num.natAbs) ≤ x.natAbs ∨ x = 0 := by
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      exact Nat.le_of_dvd (Int.natAbs_pos.2 hx) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd x hy))
  have hd : (Rat.divInt x y).den ≤ y.natAbs := by
    have := Rat.den_dvd x y
    have h2 : (Rat.divInt x y).den ∣ y.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs]; exact (dvd_abs _ _).2 this
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hy) h2
  rcases hn with hn | hn
  · exact Nat.add_le_add (Nat.size_le_size hn) (Nat.size_le_size hd)
  · subst hn; simp only [Rat.zero_divInt, Rat.num_zero, Int.natAbs_zero, Nat.size_zero,
      Rat.den_zero, Nat.size_one, zero_add]
    have : 1 ≤ y.natAbs := Int.natAbs_pos.2 hy
    have := Nat.size_le_size this
    rw [Nat.size_one] at this; omega

theorem SolE_den_size_pos (a : ℚ) : 1 ≤ Nat.size a.den := by
  have := Nat.size_le_size (Nat.one_le_iff_ne_zero.2 a.den_nz)
  rwa [Nat.size_one] at this

theorem SolE_bQ_mul (a b : ℚ) : bitSizeQ (a * b) ≤ bitSizeQ a + bitSizeQ b := by
  have e : a * b = ((a.num * b.num : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℤ) := by
    rw [eq_div_iff (by positivity)]; push_cast
    rw [← Rat.mul_den_eq_num a, ← Rat.mul_den_eq_num b]; ring
  rw [e]
  refine (SolE_bQ_frac _ _ (by positivity)).trans ?_
  unfold bitSizeQ
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have := SolE_size_mul a.num.natAbs b.num.natAbs
  have := SolE_size_mul a.den b.den
  omega

theorem SolE_bQ_neg (a : ℚ) : bitSizeQ (-a) = bitSizeQ a := by
  unfold bitSizeQ; rw [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg]

theorem SolE_bQ_inv (a : ℚ) : bitSizeQ a⁻¹ ≤ bitSizeQ a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have h1 := Rat.den_inv_of_ne_zero ha
    have h2 := Rat.den_inv_of_ne_zero (inv_ne_zero ha)
    rw [inv_inv] at h2
    unfold bitSizeQ; rw [h1, ← h2]; omega

theorem SolE_bQ_div (a b : ℚ) : bitSizeQ (a / b) ≤ bitSizeQ a + bitSizeQ b := by
  rw [div_eq_mul_inv]
  exact (SolE_bQ_mul _ _).trans (by have := SolE_bQ_inv b; omega)

theorem SolE_bQ_add (a b : ℚ) : bitSizeQ (a + b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  have e : a + b = ((a.num * b.den + b.num * a.den : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℤ) := by
    rw [eq_div_iff (by positivity)]; push_cast
    rw [← Rat.mul_den_eq_num a, ← Rat.mul_den_eq_num b]; ring
  rw [e]
  refine (SolE_bQ_frac _ _ (by positivity)).trans ?_
  unfold bitSizeQ
  rw [Int.natAbs_natCast]
  have h1 : (a.num * b.den + b.num * a.den : ℤ).natAbs ≤
      a.num.natAbs * b.den + b.num.natAbs * a.den := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have h2 := Nat.size_le_size h1
  have h3 := SolE_size_add (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have h4 := SolE_size_mul a.num.natAbs b.den
  have h5 := SolE_size_mul b.num.natAbs a.den
  have h6 := SolE_size_mul a.den b.den
  have : max (Nat.size (a.num.natAbs * b.den)) (Nat.size (b.num.natAbs * a.den)) ≤
      Nat.size a.num.natAbs + Nat.size a.den + Nat.size b.num.natAbs + Nat.size b.den := by
    omega
  omega

theorem SolE_bQ_sub (a b : ℚ) : bitSizeQ (a - b) ≤ 2 * (bitSizeQ a + bitSizeQ b) + 1 := by
  rw [sub_eq_add_neg]; have := SolE_bQ_add a (-b); rwa [SolE_bQ_neg] at this

theorem SolE_bQ_zero : bitSizeQ 0 = 1 := by simp [bitSizeQ]
theorem SolE_bQ_one : bitSizeQ 1 = 2 := by simp [bitSizeQ]
theorem SolE_bQ_two : bitSizeQ 2 = 3 := by
  simp [bitSizeQ]; decide

theorem SolE_bQ_pow2 (j : ℕ) : bitSizeQ ((2 : ℚ) ^ j) = j + 2 := by
  have : ((2 : ℚ) ^ j) = ((2 ^ j : ℕ) : ℚ) := by push_cast; rfl
  rw [this]; unfold bitSizeQ
  rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_pow, Nat.size_one]

def SolE_set (h : HS) (x : ℕ) (v : ℚ) (c : ℕ) : HS := { h with sc := upd h.sc x v, w := h.w + c }

@[simp] theorem SolE_set_sc (h : HS) (x : ℕ) (v : ℚ) (c j : ℕ) :
    (SolE_set h x v c).sc j = if j = x then v else h.sc j := rfl
@[simp] theorem SolE_set_ar (h : HS) (x : ℕ) (v : ℚ) (c : ℕ) : (SolE_set h x v c).ar = h.ar := rfl
@[simp] theorem SolE_set_qb (h : HS) (x : ℕ) (v : ℚ) (c : ℕ) : (SolE_set h x v c).qb = h.qb := rfl
@[simp] theorem SolE_set_rb (h : HS) (x : ℕ) (v : ℚ) (c : ℕ) : (SolE_set h x v c).rb = h.rb := rfl
@[simp] theorem SolE_set_out (h : HS) (x : ℕ) (v : ℚ) (c : ℕ) : (SolE_set h x v c).out = h.out := rfl
@[simp] theorem SolE_set_olen (h : HS) (x : ℕ) (v : ℚ) (c : ℕ) :
    (SolE_set h x v c).olen = h.olen := rfl
@[simp] theorem SolE_set_w (h : HS) (x : ℕ) (v : ℚ) (c : ℕ) : (SolE_set h x v c).w = h.w + c := rfl

@[simp] theorem SolE_testW_sc (L : Lay) (h : HS) (x y : ℕ) : (testW L h x y).sc = h.sc := rfl
@[simp] theorem SolE_testW_ar (L : Lay) (h : HS) (x y : ℕ) : (testW L h x y).ar = h.ar := rfl
@[simp] theorem SolE_testW_out (L : Lay) (h : HS) (x y : ℕ) : (testW L h x y).out = h.out := rfl
@[simp] theorem SolE_testW_olen (L : Lay) (h : HS) (x y : ℕ) :
    (testW L h x y).olen = h.olen := rfl
@[simp] theorem SolE_testW_w (L : Lay) (h : HS) (x y : ℕ) :
    (testW L h x y).w = h.w + (L.CW + bitSizeQ (h.sc x) + bitSizeQ (h.sc y)) := rfl

section Prim
variable {L : Lay} {O : Oracle} {h : HS}

theorem SolE_r_const {x : ℕ} (q : ℚ) (hx : x < 32) :
    Runs L O (.const x q) h (SolE_set h x q (20 + bitSizeQ q)) :=
  ⟨1, by simp [exe, hx, SolE_set]⟩

theorem SolE_r_add {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    Runs L O (.add x y z) h (SolE_set h x (h.sc y + h.sc z)
      (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y + h.sc z))) :=
  ⟨1, by simp [exe, arith, hx, hy, hz, SolE_set]⟩

theorem SolE_r_sub {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    Runs L O (.sub x y z) h (SolE_set h x (h.sc y - h.sc z)
      (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y - h.sc z))) :=
  ⟨1, by simp [exe, arith, hx, hy, hz, SolE_set]⟩

theorem SolE_r_mul {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    Runs L O (.mul x y z) h (SolE_set h x (h.sc y * h.sc z)
      (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y * h.sc z))) :=
  ⟨1, by simp [exe, arith, hx, hy, hz, SolE_set]⟩

theorem SolE_r_div {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) :
    Runs L O (.div x y z) h (SolE_set h x (h.sc y / h.sc z)
      (20 + bitSizeQ (h.sc y) + bitSizeQ (h.sc z) + bitSizeQ (h.sc y / h.sc z))) :=
  ⟨1, by simp [exe, arith, hx, hy, hz, SolE_set]⟩

theorem SolE_runs_skip_eq {h1 h2 : HS} (H : Runs L O .skip h1 h2) : h2 = h1 := by
  obtain ⟨f, e⟩ := H
  cases f with
  | zero => simp [exe] at e
  | succ f => simp [exe] at e; exact e.symm

theorem SolE_seqs_cons {s : St} {t : List St} {h1 h2 : HS} (H1 : Runs L O s h h1)
    (H2 : Runs L O (seqs t) h1 h2) : Runs L O (seqs (s :: t)) h h2 := by
  cases t with
  | nil =>
    have := SolE_runs_skip_eq (H := H2); subst this; exact H1
  | cons a b => exact Runs.seq H1 H2

theorem SolE_seq_inv {s t : St} {h2 : HS} (H : Runs L O (.seq s t) h h2) :
    ∃ h1, Runs L O s h h1 ∧ Runs L O t h1 h2 := by
  obtain ⟨f, e⟩ := H
  cases f with
  | zero => simp [exe] at e
  | succ f =>
    rw [exe_seq] at e
    cases e1 : exe L O f s h with
    | none => rw [e1] at e; simp at e
    | some h1 => rw [e1] at e; exact ⟨h1, ⟨f, e1⟩, ⟨f, e⟩⟩

theorem SolE_seqs_cons_inv {s : St} {t : List St} {h2 : HS} (H : Runs L O (seqs (s :: t)) h h2) :
    ∃ h1, Runs L O s h h1 ∧ Runs L O (seqs t) h1 h2 := by
  cases t with
  | nil => exact ⟨h2, H, Runs.skip⟩
  | cons a b => exact SolE_seq_inv H

theorem SolE_seqs_append : ∀ (l1 l2 : List St) {h h1 h2 : HS},
    Runs L O (seqs l1) h h1 → Runs L O (seqs l2) h1 h2 → Runs L O (seqs (l1 ++ l2)) h h2
  | [], l2, h, h1, h2, H1, H2 => by
    have := SolE_runs_skip_eq H1; subst this; simpa using H2
  | a :: l1, l2, h, h1, h2, H1, H2 => by
    obtain ⟨hm, Ha, Hr⟩ := SolE_seqs_cons_inv H1
    exact SolE_seqs_cons Ha (SolE_seqs_append l1 l2 Hr H2)

end Prim

theorem SolE_frame_refl (h : HS) (rs as : List ℕ) : Frame h h rs as :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem SolE_frame_trans {h1 h2 h3 : HS} {rs as : List ℕ} (F1 : Frame h1 h2 rs as)
    (F2 : Frame h2 h3 rs as) : Frame h1 h3 rs as :=
  ⟨fun j hj => (F2.1 j hj).trans (F1.1 j hj), fun o ho => (F2.2.1 o ho).trans (F1.2.1 o ho),
   F2.2.2.1.trans F1.2.2.1, F2.2.2.2.trans F1.2.2.2⟩

theorem SolE_frame_mono {h h' : HS} {rs as rs' as' : List ℕ} (F : Frame h h' rs as)
    (hr : ∀ x ∈ rs, x ∈ rs') (ha : ∀ o ∈ as, o ∈ as') : Frame h h' rs' as' :=
  ⟨fun j hj => F.1 j (fun h => hj (hr j h)), fun o ho => F.2.1 o (fun h => ho (ha o h)),
   F.2.2.1, F.2.2.2⟩

theorem SolE_frame_set {h : HS} {x : ℕ} {v : ℚ} {c : ℕ} {rs as : List ℕ} (hx : x ∈ rs) :
    Frame h (SolE_set h x v c) rs as :=
  ⟨fun j hj => by
    simp only [SolE_set_sc]; rw [if_neg (fun (e : j = x) => hj (e ▸ hx))],
   fun _ _ => rfl, rfl, rfl⟩

theorem SolE_frame_testW {L : Lay} {h : HS} {x y : ℕ} {rs as : List ℕ} :
    Frame h (testW L h x y) rs as := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

section Iter
variable {n : ℕ} (ans : ℚ → Finset (Fin n)) (X Y : Finset (Fin n) → ℚ) (β : ℚ) (cd : Bool)

theorem SolE_iter_succ : ∀ (j : ℕ) (s : SSt n), iter ans X Y β cd (j + 1) s =
    match round ans X Y β cd (iter ans X Y β cd j s) with
    | none => iter ans X Y β cd j s
    | some s' => s'
  | 0, s => by
    simp only [iter]
    cases round ans X Y β cd s <;> rfl
  | j + 1, s => by
    rw [iter]
    cases e : round ans X Y β cd s with
    | none =>
      have : iter ans X Y β cd (j + 1) s = s := by rw [iter, e]
      simp only [this, e]
    | some s' =>
      have : iter ans X Y β cd (j + 1) s = iter ans X Y β cd j s' := by rw [iter, e]
      simp only [this]
      exact SolE_iter_succ j s'

theorem SolE_iter_stable (s : SSt n) (R : ℕ) (hR : round ans X Y β cd (iter ans X Y β cd R s) = none) :
    ∀ m, iter ans X Y β cd (R + m) s = iter ans X Y β cd R s
  | 0 => rfl
  | m + 1 => by
    rw [← add_assoc, SolE_iter_succ, SolE_iter_stable s R hR m, hR]

theorem SolE_dbl (d : ℕ) (hlt : ∀ j < d, β < X (ans (2 ^ j))) (hd : ¬ β < X (ans (2 ^ d))) :
    ∀ f i, i ≤ d → d - i ≤ f → dbl ans X β f (2 ^ i) = 2 ^ d
  | 0, i, hi, hf => by
    have : i = d := by omega
    subst this; rfl
  | f + 1, i, hi, hf => by
    rw [dbl]
    rcases Nat.lt_or_ge i d with h | h
    · rw [if_pos (hlt i h), show (2 : ℚ) * 2 ^ i = 2 ^ (i + 1) by ring]
      exact SolE_dbl d hlt hd f (i + 1) (by omega) (by omega)
    · have : i = d := by omega
      subst this; rw [if_neg hd]

end Iter

theorem SolE_loop_var {L : Lay} {O : Oracle} {x y : ℕ} {s : St} (hx : x < 32) (hy : y < 32)
    (I : ℕ → HS → Prop)
    (hstep : ∀ m h, I m h → h.sc x < h.sc y →
      ∃ m' h1, m' < m ∧ Runs L O s (testW L h x y) h1 ∧ I m' h1) :
    ∀ m h, I m h → ∃ m' hf, I m' hf ∧ ¬ hf.sc x < hf.sc y ∧
      Runs L O (.loop x y s) h (testW L hf x y) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h hI
    by_cases hc : h.sc x < h.sc y
    · obtain ⟨m', h1, hlt, hr, hI1⟩ := hstep m h hI hc
      obtain ⟨m'', hf, hIf, hcf, hrf⟩ := ih m' hlt h1 hI1
      exact ⟨m'', hf, hIf, hcf, Runs.loop_step hx hy hc hr hrf⟩
    · exact ⟨m, h, hI, hc, Runs.loop_exit hx hy hc⟩

section Blocks
variable {L : Lay} {O : Oracle}

theorem SolE_B1 (h : HS) : ∃ h1, Runs L O (seqs [.sub rT1 rYLO rYHI, .sub rT2 rXLO rXHI,
      .div rMU rT1 rT2, .const rFL 0]) h h1 ∧
    h1.sc rMU = (h.sc rYLO - h.sc rYHI) / (h.sc rXLO - h.sc rXHI) ∧ h1.sc rFL = 0 ∧
    Frame h h1 [rT1, rT2, rMU, rFL] [] ∧
    h1.w ≤ h.w + 110 + 5 * (bitSizeQ (h.sc rYLO) + bitSizeQ (h.sc rYHI) +
      bitSizeQ (h.sc rXLO) + bitSizeQ (h.sc rXHI)) +
      bitSizeQ ((h.sc rYLO - h.sc rYHI) / (h.sc rXLO - h.sc rXHI)) := by
  refine ⟨_, SolE_seqs_cons (SolE_r_sub (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_sub (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_div (by decide) (by decide) (by decide))
      (SolE_r_const 0 (by decide)))), ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact SolE_frame_mono (SolE_frame_trans (SolE_frame_set (by simp))
      (SolE_frame_trans (SolE_frame_set (by simp)) (SolE_frame_trans (SolE_frame_set (by simp))
      (SolE_frame_set (by simp))))) (fun _ h => h) (fun _ h => h)
  · simp only [SolE_set_w, SolE_set_sc]
    simp only [rT1, rT2, rMU, rFL, rYLO, rYHI, rXLO, rXHI]
    norm_num
    have := SolE_bQ_sub (h.sc 22) (h.sc 24)
    have := SolE_bQ_sub (h.sc 21) (h.sc 23)
    rw [SolE_bQ_zero]
    omega

theorem SolE_B2 (h : HS) : ∃ h1, Runs L O (seqs [.mul rT1 rMU rXD, .sub rT1 rYD rT1,
      .mul rT2 rMU rXLO, .sub rT2 rYLO rT2]) h h1 ∧
    h1.sc rT1 = h.sc rYD - h.sc rMU * h.sc rXD ∧ h1.sc rT2 = h.sc rYLO - h.sc rMU * h.sc rXLO ∧
    Frame h h1 [rT1, rT2] [] ∧
    h1.w ≤ h.w + 100 + 10 * (bitSizeQ (h.sc rYD) + bitSizeQ (h.sc rMU) +
      bitSizeQ (h.sc rXD) + bitSizeQ (h.sc rYLO) + bitSizeQ (h.sc rXLO)) := by
  refine ⟨_, SolE_seqs_cons (SolE_r_mul (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_sub (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_mul (by decide) (by decide) (by decide))
      (SolE_r_sub (by decide) (by decide) (by decide)))), ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact SolE_frame_mono (SolE_frame_trans (SolE_frame_set (by simp))
      (SolE_frame_trans (SolE_frame_set (by simp)) (SolE_frame_trans (SolE_frame_set (by simp))
      (SolE_frame_set (by simp))))) (fun _ h => h) (fun _ h => h)
  · simp only [SolE_set_w, SolE_set_sc]
    simp only [rT1, rT2, rMU, rYD, rXD, rYLO, rXLO]
    norm_num
    have := SolE_bQ_mul (h.sc 20) (h.sc 25)
    have := SolE_bQ_mul (h.sc 20) (h.sc 21)
    have := SolE_bQ_sub (h.sc 26) (h.sc 20 * h.sc 25)
    have := SolE_bQ_sub (h.sc 22) (h.sc 20 * h.sc 21)
    omega

theorem SolE_B3 (h : HS) : ∃ h1, Runs L O (seqs [.add rT1 rLO rHI, .const rT2 2,
      .div rTT rT1 rT2]) h h1 ∧
    h1.sc rTT = (h.sc rLO + h.sc rHI) / 2 ∧ Frame h h1 [rT1, rT2, rTT] [] ∧
    h1.w ≤ h.w + 100 + 5 * (bitSizeQ (h.sc rLO) + bitSizeQ (h.sc rHI)) +
      bitSizeQ ((h.sc rLO + h.sc rHI) / 2) := by
  refine ⟨_, SolE_seqs_cons (SolE_r_add (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_const 2 (by decide))
      (SolE_r_div (by decide) (by decide) (by decide))), ?_, ?_, ?_⟩
  · simp
  · exact SolE_frame_mono (SolE_frame_trans (SolE_frame_set (by simp))
      (SolE_frame_trans (SolE_frame_set (by simp)) (SolE_frame_set (by simp))))
      (fun _ h => h) (fun _ h => h)
  · simp only [SolE_set_w, SolE_set_sc]
    simp only [rT1, rT2, rTT, rLO, rHI]
    norm_num
    have := SolE_bQ_add (h.sc 18) (h.sc 19)
    rw [SolE_bQ_two]
    omega

theorem SolE_mov {x y : ℕ} (hx : x < 32) (hy : y < 32) (h : HS) (h0 : h.sc rZERO = 0) :
    Runs L O (.add x y rZERO) h (SolE_set h x (h.sc y)
      (20 + bitSizeQ (h.sc y) + 1 + bitSizeQ (h.sc y))) := by
  have := SolE_r_add (L := L) (O := O) (h := h) (x := x) (y := y) (z := rZERO) hx hy (by decide)
  rw [h0, add_zero, SolE_bQ_zero] at this
  exact this

end Blocks

def SolE_RS : List ℕ := [rE, rF, rT1, rT2, rVD, rCD, rPI, rFL, rPR, rTT, rLO, rHI, rMU, rXLO, rYLO,
  rXHI, rYHI, rXD, rYD, rDN, rTH, rVAL]
def SolE_AS : List ℕ := [aDD, aDLO, aDHI]

structure SolE_Env (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (A : Finset (Fin n))
    (cd : Bool) (β κ : ℚ) (M σ : ℕ) (h0 : HS) : Prop where
  ctx : Ctx L n h0
  own : OwnArr h0 owner
  sa : SetArr h0 aSA A
  md : h0.sc rMD = if cd then 1 else 0
  bt : h0.sc rBETA = β
  kp : h0.sc rKAP = κ
  ok : OK O owner σ
  σM : σ ≤ M
  nM : n ≤ M
  cw : L.CW ≤ 100 * M + 1000
  κ0 : 0 ≤ κ
  βpos : 0 < β
  βb : bitSizeQ β ≤ 2 * (M + 1000) ^ 3
  κb : bitSizeQ κ ≤ 2 * (M + 1000) ^ 3
  xyb : ∀ S : Finset (Fin n), bitSizeQ (Xf O owner cd κ S) ≤ (M + 1000) ^ 4 ∧
    bitSizeQ (Yf O owner cd κ S) ≤ (M + 1000) ^ 4
  ob : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M

theorem SolE_pow_step (K a : ℕ) (hK : 1000 ≤ K) : 1000 * K ^ a ≤ K ^ (a + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hK

theorem SolE_pow_le (K a b : ℕ) (hK : 1000 ≤ K) (hab : a < b) : 1000 * K ^ a ≤ K ^ b :=
  (SolE_pow_step K a hK).trans (Nat.pow_le_pow_right (by omega) hab)

theorem SolE_setArr_frame {n : ℕ} {h h' : HS} {rs as : List ℕ} {o : ℕ} {S : Finset (Fin n)}
    (F : Frame h h' rs as) (ho : o ∉ as) (hS : SetArr h o S) : SetArr h' o S := by
  intro e; rw [F.2.1 o ho]; exact hS e

section EnvLemmas
variable {L : Lay} {O : Oracle} {n k : ℕ} {owner : Fin n → Fin k} {A : Finset (Fin n)}
  {cd : Bool} {β κ : ℚ} {M σ : ℕ} {h0 : HS}

theorem SolE_env_at (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) :
    Ctx L n h ∧ OwnArr h owner ∧ SetArr h aSA A ∧ h.sc rMD = (if cd then 1 else 0) ∧
      h.sc rBETA = β ∧ h.sc rKAP = κ := by
  have r : ∀ j, j ∉ SolE_RS → h.sc j = h0.sc j := hF.1
  refine ⟨⟨?_, ?_, ?_, E.ctx.hN⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r rN (by decide)]; exact E.ctx.hn
  · rw [r rONE (by decide)]; exact E.ctx.h1
  · rw [r rZERO (by decide)]; exact E.ctx.h0
  · intro e; rw [hF.2.1 aOWN (by decide)]; exact E.own e
  · exact SolE_setArr_frame hF (by decide) E.sa
  · rw [r rMD (by decide)]; exact E.md
  · rw [r rBETA (by decide)]; exact E.bt
  · rw [r rKAP (by decide)]; exact E.kp

theorem SolE_probe (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (t : ℚ) (ht : h.sc rTT = t) (ht0 : 0 ≤ t)
    (ht1 : cd = true → t < 1) (htb : bitSizeQ t ≤ (M + 1000) ^ 5) :
    ∃ h', Runs L O probe h h' ∧ SetArr h' aDD (ansF O cd κ A t) ∧
      h'.sc rXD = Xf O owner cd κ (ansF O cd κ A t) ∧
      h'.sc rYD = Yf O owner cd κ (ansF O cd κ A t) ∧
      Frame h h' [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, rXD, rYD, rPR] [aDD] ∧
      Frame h0 h' SolE_RS SolE_AS ∧ h'.w ≤ h.w + (M + 1000) ^ 8 := by
  obtain ⟨hc, hown, hA, hMD, -, hκ⟩ := SolE_env_at E hF
  have hκb : bitSizeQ κ ≤ (M + 1000) ^ 5 := by
    have := E.κb
    have := SolE_pow_le (M + 1000) 3 5 (by omega) (by omega)
    omega
  obtain ⟨h', r, hD, -, -, hX, hY, F, hw⟩ := probe_spec L O owner h hc hown A hA cd κ t hMD hκ ht
    ht0 ht1 E.κ0 M σ E.σM E.nM E.cw hκb htb E.ok E.ob
  exact ⟨h', r, hD, hX, hY, F, SolE_frame_trans hF (SolE_frame_mono F (by decide) (by decide)), hw⟩

theorem SolE_copy (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (o1 o2 : ℕ) (ho1 : o1 < 16) (ho2 : o2 < 16)
    (ho2' : o2 ∈ SolE_AS) (S : Finset (Fin n)) (hS : SetArr h o1 S) :
    ∃ h', Runs L O (copyArr o1 o2) h h' ∧ SetArr h' o2 S ∧ Frame h h' [rE, rT1] [o2] ∧
      Frame h0 h' SolE_RS SolE_AS ∧ h'.w ≤ h.w + (M + 1000) ^ 3 := by
  obtain ⟨hc, -⟩ := SolE_env_at E hF
  obtain ⟨h', r, hS', F, -, -, hw⟩ := copyArr_spec L O h hc o1 o2 ho1 ho2 S hS M E.nM E.cw
  refine ⟨h', r, hS', F, SolE_frame_trans hF (SolE_frame_mono F (by decide) ?_), hw⟩
  intro o ho; simp at ho; subst ho; exact ho2'

theorem SolE_zero (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) :
    ∃ h', Runs L O (zeroArr aDHI) h h' ∧ SetArr h' aDHI (∅ : Finset (Fin n)) ∧
      Frame h h' [rE] [aDHI] ∧
      Frame h0 h' SolE_RS SolE_AS ∧ h'.w ≤ h.w + (M + 1000) ^ 3 := by
  obtain ⟨hc, -⟩ := SolE_env_at E hF
  obtain ⟨h', r, hS', F, -, -, hw⟩ := zeroArr_spec L O h hc aDHI (by decide) M E.nM E.cw
  exact ⟨h', r, hS', F, SolE_frame_trans hF (SolE_frame_mono F (by decide) (by decide)), hw⟩

end EnvLemmas

def SolE_Mt {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (cd : Bool) (κ : ℚ) (h : HS)
    (s : SSt n) : Prop :=
  h.sc rLO = s.lo ∧ h.sc rHI = s.hi ∧ SetArr h aDLO s.Dlo ∧ SetArr h aDHI s.Dhi ∧
  h.sc rXLO = Xf O owner cd κ s.Dlo ∧ h.sc rYLO = Yf O owner cd κ s.Dlo ∧
  h.sc rXHI = Xf O owner cd κ s.Dhi ∧ h.sc rYHI = Yf O owner cd κ s.Dhi

theorem SolE_Mt_frame {n k : ℕ} {O : Oracle} {owner : Fin n → Fin k} {cd : Bool} {κ : ℚ}
    {h h' : HS} {s : SSt n} {rs as : List ℕ} (Hm : SolE_Mt O owner cd κ h s) (F : Frame h h' rs as)
    (hr : rLO ∉ rs ∧ rHI ∉ rs ∧ rXLO ∉ rs ∧ rYLO ∉ rs ∧ rXHI ∉ rs ∧ rYHI ∉ rs)
    (ha : aDLO ∉ as ∧ aDHI ∉ as) : SolE_Mt O owner cd κ h' s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Hm
  refine ⟨?_, ?_, SolE_setArr_frame F ha.1 h3, SolE_setArr_frame F ha.2 h4, ?_, ?_, ?_, ?_⟩
  · rw [F.1 _ hr.1]; exact h1
  · rw [F.1 _ hr.2.1]; exact h2
  · rw [F.1 _ hr.2.2.1]; exact h5
  · rw [F.1 _ hr.2.2.2.1]; exact h6
  · rw [F.1 _ hr.2.2.2.2.1]; exact h7
  · rw [F.1 _ hr.2.2.2.2.2]; exact h8

section Branches
variable {L : Lay} {O : Oracle} {n k : ℕ} {owner : Fin n → Fin k} {A : Finset (Fin n)}
  {cd : Bool} {β κ : ℚ} {M σ : ℕ} {h0 : HS}

theorem SolE_BrL (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (D : Finset (Fin n)) (hD : SetArr h aDD D) :
    ∃ h1, Runs L O (seqs [.add rLO rTT rZERO, copyArr aDD aDLO, .add rXLO rXD rZERO,
        .add rYLO rYD rZERO]) h h1 ∧
      h1.sc rLO = h.sc rTT ∧ h1.sc rXLO = h.sc rXD ∧ h1.sc rYLO = h.sc rYD ∧ SetArr h1 aDLO D ∧
      Frame h h1 [rLO, rE, rT1, rXLO, rYLO] [aDLO] ∧ Frame h0 h1 SolE_RS SolE_AS ∧
      h1.w ≤ h.w + (M + 1000) ^ 3 + 63 +
        2 * (bitSizeQ (h.sc rTT) + bitSizeQ (h.sc rXD) + bitSizeQ (h.sc rYD)) := by
  have hz : h.sc rZERO = 0 := (SolE_env_at E hF).1.h0
  have r1 := SolE_mov (L := L) (O := O) (x := rLO) (y := rTT) (by decide) (by decide) h hz
  have F1 : Frame h0 (SolE_set h rLO (h.sc rTT) (20 + bitSizeQ (h.sc rTT) + 1 +
      bitSizeQ (h.sc rTT))) SolE_RS SolE_AS := SolE_frame_trans hF (SolE_frame_set (by decide))
  obtain ⟨h2, r2, hS2, F2s, F2, w2⟩ := SolE_copy E F1 aDD aDLO (by decide) (by decide)
    (by decide) D (fun e => by simpa using hD e)
  have hz2 : h2.sc rZERO = 0 := by rw [F2s.1 rZERO (by decide)]; simp [hz]
  have r3 := SolE_mov (L := L) (O := O) (x := rXLO) (y := rXD) (by decide) (by decide) h2 hz2
  have r4 := SolE_mov (L := L) (O := O) (x := rYLO) (y := rYD) (by decide) (by decide)
    (SolE_set h2 rXLO (h2.sc rXD) (20 + bitSizeQ (h2.sc rXD) + 1 + bitSizeQ (h2.sc rXD)))
    (by simp [hz2])
  have e1 : ∀ j, j ∉ [rLO, rE, rT1] → h2.sc j = h.sc j := by
    intro j hj
    rw [F2s.1 j (fun hh => hj (by simp at hh ⊢; tauto))]
    simp only [SolE_set_sc]; rw [if_neg (fun hh => hj (by simp [hh]))]
  have eXD := e1 rXD (by decide)
  have eYD := e1 rYD (by decide)
  refine ⟨_, SolE_seqs_cons r1 (SolE_seqs_cons r2 (SolE_seqs_cons r3 r4)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SolE_set_sc]; norm_num [rLO, rXLO, rYLO]
    rw [F2s.1 18 (by decide)]; simp
  · simp only [SolE_set_sc]; norm_num [rXLO, rYLO]; exact eXD
  · simp only [SolE_set_sc]; norm_num [rYLO]; rw [e1 rYD (by decide)]
  · intro e; simpa using hS2 e
  · refine ⟨fun j hj => ?_, fun o ho => ?_, ?_, ?_⟩
    · simp only [SolE_set_sc]
      rw [if_neg (fun hh => hj (by simp [hh])), if_neg (fun hh => hj (by simp [hh]))]
      exact e1 j (fun hh => hj (by simp at hh ⊢; tauto))
    · simp only [SolE_set_ar]; rw [F2s.2.1 o ho]; rfl
    · simp only [SolE_set_out]; rw [F2s.2.2.1]; rfl
    · simp only [SolE_set_olen]; rw [F2s.2.2.2]; rfl
  · exact SolE_frame_trans F2 (SolE_frame_trans (SolE_frame_set (by decide))
      (SolE_frame_set (by decide)))
  · simp only [SolE_set_w, SolE_set_sc]
    norm_num [rXLO, rYLO]
    rw [eXD, eYD]
    simp only [SolE_set_w] at w2
    simp only [rTT, rXD, rYD] at w2 ⊢
    omega

theorem SolE_BrH (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (D : Finset (Fin n)) (hD : SetArr h aDD D) :
    ∃ h1, Runs L O (seqs [.add rHI rTT rZERO, copyArr aDD aDHI, .add rXHI rXD rZERO,
        .add rYHI rYD rZERO]) h h1 ∧
      h1.sc rHI = h.sc rTT ∧ h1.sc rXHI = h.sc rXD ∧ h1.sc rYHI = h.sc rYD ∧ SetArr h1 aDHI D ∧
      Frame h h1 [rHI, rE, rT1, rXHI, rYHI] [aDHI] ∧ Frame h0 h1 SolE_RS SolE_AS ∧
      h1.w ≤ h.w + (M + 1000) ^ 3 + 63 +
        2 * (bitSizeQ (h.sc rTT) + bitSizeQ (h.sc rXD) + bitSizeQ (h.sc rYD)) := by
  have hz : h.sc rZERO = 0 := (SolE_env_at E hF).1.h0
  have r1 := SolE_mov (L := L) (O := O) (x := rHI) (y := rTT) (by decide) (by decide) h hz
  have F1 : Frame h0 (SolE_set h rHI (h.sc rTT) (20 + bitSizeQ (h.sc rTT) + 1 +
      bitSizeQ (h.sc rTT))) SolE_RS SolE_AS := SolE_frame_trans hF (SolE_frame_set (by decide))
  obtain ⟨h2, r2, hS2, F2s, F2, w2⟩ := SolE_copy E F1 aDD aDHI (by decide) (by decide)
    (by decide) D (fun e => by simpa using hD e)
  have hz2 : h2.sc rZERO = 0 := by rw [F2s.1 rZERO (by decide)]; simp [hz]
  have r3 := SolE_mov (L := L) (O := O) (x := rXHI) (y := rXD) (by decide) (by decide) h2 hz2
  have r4 := SolE_mov (L := L) (O := O) (x := rYHI) (y := rYD) (by decide) (by decide)
    (SolE_set h2 rXHI (h2.sc rXD) (20 + bitSizeQ (h2.sc rXD) + 1 + bitSizeQ (h2.sc rXD)))
    (by simp [hz2])
  have e1 : ∀ j, j ∉ [rHI, rE, rT1] → h2.sc j = h.sc j := by
    intro j hj
    rw [F2s.1 j (fun hh => hj (by simp at hh ⊢; tauto))]
    simp only [SolE_set_sc]; rw [if_neg (fun hh => hj (by simp [hh]))]
  have eXD := e1 rXD (by decide)
  have eYD := e1 rYD (by decide)
  refine ⟨_, SolE_seqs_cons r1 (SolE_seqs_cons r2 (SolE_seqs_cons r3 r4)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SolE_set_sc]; norm_num [rHI, rXHI, rYHI]
    rw [F2s.1 19 (by decide)]; simp
  · simp only [SolE_set_sc]; norm_num [rXHI, rYHI]; exact eXD
  · simp only [SolE_set_sc]; norm_num [rYHI]; rw [e1 rYD (by decide)]
  · intro e; simpa using hS2 e
  · refine ⟨fun j hj => ?_, fun o ho => ?_, ?_, ?_⟩
    · simp only [SolE_set_sc]
      rw [if_neg (fun hh => hj (by simp [hh])), if_neg (fun hh => hj (by simp [hh]))]
      exact e1 j (fun hh => hj (by simp at hh ⊢; tauto))
    · simp only [SolE_set_ar]; rw [F2s.2.1 o ho]; rfl
    · simp only [SolE_set_out]; rw [F2s.2.2.1]; rfl
    · simp only [SolE_set_olen]; rw [F2s.2.2.2]; rfl
  · exact SolE_frame_trans F2 (SolE_frame_trans (SolE_frame_set (by decide))
      (SolE_frame_set (by decide)))
  · simp only [SolE_set_w, SolE_set_sc]
    norm_num [rXHI, rYHI]
    rw [eXD, eYD]
    simp only [SolE_set_w] at w2
    simp only [rTT, rXD, rYD] at w2 ⊢
    omega

end Branches

section Bis
variable {L : Lay} {O : Oracle} {n k : ℕ} {owner : Fin n → Fin k} {A : Finset (Fin n)}
  {cd : Bool} {β κ : ℚ} {M σ : ℕ} {h0 : HS}

theorem SolE_Bis (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (s : SSt n) (Hm : SolE_Mt O owner cd κ h s)
    (hlo0 : 0 ≤ s.lo) (hlohi : s.lo < s.hi) (hhi1 : cd = true → s.hi ≤ 1)
    (hlob : bitSizeQ s.lo ≤ (M + 1000) ^ 4) (hhib : bitSizeQ s.hi ≤ (M + 1000) ^ 4)
    (hmidb : bitSizeQ ((s.lo + s.hi) / 2) ≤ (M + 1000) ^ 4) :
    ∃ h1, Runs L O (seqs [.add rT1 rLO rHI, .const rT2 2, .div rTT rT1 rT2, probe,
        .ite rBETA rXD
          (seqs [.add rLO rTT rZERO, copyArr aDD aDLO, .add rXLO rXD rZERO, .add rYLO rYD rZERO])
          (seqs [.add rHI rTT rZERO, copyArr aDD aDHI, .add rXHI rXD rZERO, .add rYHI rYD rZERO])])
        h h1 ∧
      Frame h0 h1 SolE_RS SolE_AS ∧ h1.sc rDN = h.sc rDN ∧
      h1.w ≤ h.w + (M + 1000) ^ 8 + 2 * (M + 1000) ^ 5 ∧
      SolE_Mt O owner cd κ h1
        (if β < Xf O owner cd κ (ansF O cd κ A ((s.lo + s.hi) / 2)) then
          ⟨(s.lo + s.hi) / 2, s.hi, ansF O cd κ A ((s.lo + s.hi) / 2), s.Dhi⟩
         else ⟨s.lo, (s.lo + s.hi) / 2, s.Dlo, ansF O cd κ A ((s.lo + s.hi) / 2)⟩) := by
  obtain ⟨eLO, eHI, hDLO, hDHI, eXLO, eYLO, eXHI, eYHI⟩ := Hm
  set mid := (s.lo + s.hi) / 2 with hmid
  have K1 : 1000 ≤ M + 1000 := by omega
  have p45 := SolE_pow_le (M + 1000) 4 5 K1 (by omega)
  have p35 := SolE_pow_le (M + 1000) 3 5 K1 (by omega)
  have p34 := SolE_pow_le (M + 1000) 3 4 K1 (by omega)
  have p15 := SolE_pow_le (M + 1000) 1 5 K1 (by omega)
  rw [pow_one] at p15
  have hCW := E.cw
  obtain ⟨hb, rb, eTT, Fbs, wb⟩ := SolE_B3 (L := L) (O := O) h
  rw [eLO, eHI, ← hmid] at eTT wb
  have Fb : Frame h0 hb SolE_RS SolE_AS := SolE_frame_trans hF (SolE_frame_mono Fbs (by decide)
    (by decide))
  have hmid0 : 0 ≤ mid := by rw [hmid]; linarith
  obtain ⟨hp, rp, hDp, eXp, eYp, Fps, Fp, wp⟩ := SolE_probe E Fb mid eTT hmid0
    (fun hc => by have := hhi1 hc; rw [hmid]; linarith) (by omega)
  have hbt : hp.sc rBETA = β := (SolE_env_at E Fp).2.2.2.2.1
  have eTTp : hp.sc rTT = mid := by rw [Fps.1 rTT (by decide)]; exact eTT

  have keep : ∀ j, j ∉ [rT1, rT2, rTT] → j ∉ [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, rXD, rYD, rPR] →
      hp.sc j = h.sc j := fun j h1 h2 => by rw [Fps.1 j h2, Fbs.1 j h1]
  have keepA : ∀ o, o ≠ aDD → hp.ar o = h.ar o := fun o ho => by
    rw [Fps.2.1 o (by simpa using ho), Fbs.2.1 o (by simp)]
  have wq : (testW L hp rBETA rXD).w ≤ hp.w + (100 * M + 1000) + 2 * (M + 1000) ^ 3 +
      (M + 1000) ^ 4 := by
    simp only [SolE_testW_w]; rw [hbt, eXp]; have := (E.xyb (ansF O cd κ A mid)).1
    have := E.βb; omega
  have Fq : Frame h0 (testW L hp rBETA rXD) SolE_RS SolE_AS := SolE_frame_trans Fp SolE_frame_testW
  have hDq : SetArr (testW L hp rBETA rXD) aDD (ansF O cd κ A mid) := fun e => by simpa using hDp e
  have hbx := (E.xyb (ansF O cd κ A mid))
  by_cases hc : β < Xf O owner cd κ (ansF O cd κ A mid)
  · obtain ⟨h1, r1, e1LO, e1X, e1Y, hD1, F1s, F1, w1⟩ := SolE_BrL E Fq _ hDq
    refine ⟨h1, SolE_seqs_append [_, _, _] [_, _] rb (SolE_seqs_cons rp
      (Runs.ite_t (by decide) (by decide) (by rw [hbt, eXp]; exact hc) r1)), F1, ?_, ?_, ?_⟩
    · rw [F1s.1 rDN (by decide)]; simp only [SolE_testW_sc]; exact keep rDN (by decide) (by decide)
    · simp only [SolE_testW_sc, eTTp, eXp, eYp] at w1
      omega
    · rw [if_pos hc]
      refine ⟨?_, ?_, hD1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e1LO]; exact eTTp
      · rw [F1s.1 rHI (by decide)]; simp only [SolE_testW_sc]
        rw [keep rHI (by decide) (by decide)]; exact eHI
      · intro e; rw [F1s.2.1 aDHI (by decide)]; simp only [SolE_testW_ar]
        rw [keepA aDHI (by decide)]; exact hDHI e
      · rw [e1X]; exact eXp
      · rw [e1Y]; exact eYp
      · rw [F1s.1 rXHI (by decide)]; simp only [SolE_testW_sc]
        rw [keep rXHI (by decide) (by decide)]; exact eXHI
      · rw [F1s.1 rYHI (by decide)]; simp only [SolE_testW_sc]
        rw [keep rYHI (by decide) (by decide)]; exact eYHI
  · obtain ⟨h1, r1, e1HI, e1X, e1Y, hD1, F1s, F1, w1⟩ := SolE_BrH E Fq _ hDq
    refine ⟨h1, SolE_seqs_append [_, _, _] [_, _] rb (SolE_seqs_cons rp
      (Runs.ite_f (by decide) (by decide) (by rw [hbt, eXp]; exact hc) r1)), F1, ?_, ?_, ?_⟩
    · rw [F1s.1 rDN (by decide)]; simp only [SolE_testW_sc]; exact keep rDN (by decide) (by decide)
    · simp only [SolE_testW_sc, eTTp, eXp, eYp] at w1
      omega
    · rw [if_neg hc]
      refine ⟨?_, ?_, ?_, hD1, ?_, ?_, ?_, ?_⟩
      · rw [F1s.1 rLO (by decide)]; simp only [SolE_testW_sc]
        rw [keep rLO (by decide) (by decide)]; exact eLO
      · rw [e1HI]; exact eTTp
      · intro e; rw [F1s.2.1 aDLO (by decide)]; simp only [SolE_testW_ar]
        rw [keepA aDLO (by decide)]; exact hDLO e
      · rw [F1s.1 rXLO (by decide)]; simp only [SolE_testW_sc]
        rw [keep rXLO (by decide) (by decide)]; exact eXLO
      · rw [F1s.1 rYLO (by decide)]; simp only [SolE_testW_sc]
        rw [keep rYLO (by decide) (by decide)]; exact eYLO
      · rw [e1X]; exact eXp
      · rw [e1Y]; exact eYp

end Bis

section Body
variable {L : Lay} {O : Oracle} {n k : ℕ} {owner : Fin n → Fin k} {A : Finset (Fin n)}
  {cd : Bool} {β κ : ℚ} {M σ : ℕ} {h0 : HS}

theorem SolE_ite1 (h : HS) (hMD : h.sc rMD = if cd then 1 else 0) (hONE : h.sc rONE = 1) :
    ∃ h2, Runs L O (.ite rMD rONE .skip (.ite rMU rONE .skip (.const rFL 1))) h h2 ∧
      h2.sc rFL = (if cd = true ∧ ¬ h.sc rMU < 1 then 1 else h.sc rFL) ∧ Frame h h2 [rFL] [] ∧
      h2.w ≤ h.w + 2 * L.CW + 30 + bitSizeQ (h.sc rMU) := by
  cases cd with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hMD
    refine ⟨testW L h rMD rONE, Runs.ite_t (by decide) (by decide) (by rw [hMD, hONE]; norm_num)
      Runs.skip, by simp, SolE_frame_testW, ?_⟩
    simp only [SolE_testW_w, hMD, hONE, SolE_bQ_zero, SolE_bQ_one]; omega
  | true =>
    simp only [if_true] at hMD
    by_cases hμ : h.sc rMU < 1
    · refine ⟨testW L (testW L h rMD rONE) rMU rONE, Runs.ite_f (by decide) (by decide)
        (by rw [hMD, hONE]; norm_num) (Runs.ite_t (by decide) (by decide)
          (by simp only [SolE_testW_sc, hONE]; exact hμ) Runs.skip), by simp [hμ],
        SolE_frame_trans SolE_frame_testW SolE_frame_testW, ?_⟩
      simp only [SolE_testW_w, SolE_testW_sc, hMD, hONE, SolE_bQ_one]; omega
    · refine ⟨SolE_set (testW L (testW L h rMD rONE) rMU rONE) rFL 1 (20 + bitSizeQ 1),
        Runs.ite_f (by decide) (by decide)
        (by rw [hMD, hONE]; norm_num) (Runs.ite_f (by decide) (by decide)
          (by simp only [SolE_testW_sc, hONE]; exact hμ) (SolE_r_const 1 (by decide))),
        by simp [hμ], SolE_frame_trans SolE_frame_testW (SolE_frame_trans SolE_frame_testW
          (SolE_frame_set (by simp))), ?_⟩
      simp only [SolE_set_w, SolE_testW_w, SolE_testW_sc, hMD, hONE, SolE_bQ_one]; omega

theorem SolE_A (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (s : SSt n) (Hm : SolE_Mt O owner cd κ h s)
    (hDN : h.sc rDN = 0)
    (hMU : h.sc rMU = slope (Xf O owner cd κ) (Yf O owner cd κ) s)
    (hncd : ¬ (cd = true ∧ ¬ slope (Xf O owner cd κ) (Yf O owner cd κ) s < 1))
    (hμ0 : 0 ≤ slope (Xf O owner cd κ) (Yf O owner cd κ) s)
    (hμb : bitSizeQ (slope (Xf O owner cd κ) (Yf O owner cd κ) s) ≤ (M + 1000) ^ 5)
    (hlo0 : 0 ≤ s.lo) (hlohi : s.lo < s.hi) (hhi1 : cd = true → s.hi ≤ 1)
    (hlob : bitSizeQ s.lo ≤ (M + 1000) ^ 4) (hhib : bitSizeQ s.hi ≤ (M + 1000) ^ 4)
    (hnext : ∀ s', round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd s = some s' →
      bitSizeQ ((s.lo + s.hi) / 2) ≤ (M + 1000) ^ 4) :
    ∃ h1, Runs L O (seqs [.add rTT rMU rZERO, probe,
        .mul rT1 rMU rXD, .sub rT1 rYD rT1, .mul rT2 rMU rXLO, .sub rT2 rYLO rT2,
        .ite rT2 rT1
         (seqs [.add rT1 rLO rHI, .const rT2 2, .div rTT rT1 rT2, probe,
            .ite rBETA rXD
              (seqs [.add rLO rTT rZERO, copyArr aDD aDLO, .add rXLO rXD rZERO, .add rYLO rYD rZERO])
              (seqs [.add rHI rTT rZERO, copyArr aDD aDHI, .add rXHI rXD rZERO, .add rYHI rYD rZERO])])
         (.const rDN 1)]) h h1 ∧
      Frame h0 h1 SolE_RS SolE_AS ∧ h1.w ≤ h.w + 2 * (M + 1000) ^ 8 + 40 * (M + 1000) ^ 5 ∧
      (match round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd s with
       | none => SolE_Mt O owner cd κ h1 s ∧ h1.sc rDN = 1
       | some s' => SolE_Mt O owner cd κ h1 s' ∧ h1.sc rDN = 0) := by
  set μ := slope (Xf O owner cd κ) (Yf O owner cd κ) s with hμdef
  have K1 : 1000 ≤ M + 1000 := by omega
  have p45 := SolE_pow_le (M + 1000) 4 5 K1 (by omega)
  have p15 := SolE_pow_le (M + 1000) 1 5 K1 (by omega)
  rw [pow_one] at p15
  have hCW := E.cw
  have hz : h.sc rZERO = 0 := (SolE_env_at E hF).1.h0
  have ra := SolE_mov (L := L) (O := O) (x := rTT) (y := rMU) (by decide) (by decide) h hz
  set ha := SolE_set h rTT (h.sc rMU) (20 + bitSizeQ (h.sc rMU) + 1 + bitSizeQ (h.sc rMU)) with eha
  have Fas : Frame h ha [rTT] [] := SolE_frame_set (by simp)
  have Fa : Frame h0 ha SolE_RS SolE_AS := SolE_frame_trans hF (SolE_frame_set (by decide))
  have eTTa : ha.sc rTT = μ := by rw [eha]; simp [hMU]
  obtain ⟨hp, rp, hDp, eXp, eYp, Fps, Fp, wp⟩ := SolE_probe E Fa μ eTTa hμ0
    (fun hc => by by_contra hh; exact hncd ⟨hc, hh⟩) hμb
  obtain ⟨hq, rq, eT1, eT2, Fqs, wq⟩ := SolE_B2 (L := L) (O := O) hp
  have Fq : Frame h0 hq SolE_RS SolE_AS := SolE_frame_trans Fp (SolE_frame_mono Fqs (by decide)
    (by decide))
  have eMUp : hp.sc rMU = μ := by rw [Fps.1 rMU (by decide), Fas.1 rMU (by decide), hMU]
  have Hmq : SolE_Mt O owner cd κ hq s :=
    SolE_Mt_frame (SolE_Mt_frame (SolE_Mt_frame Hm Fas (by decide) (by decide)) Fps (by decide)
      (by decide)) Fqs (by decide) (by decide)
  obtain ⟨-, -, -, -, eXLOq, eYLOq, -, -⟩ := Hmq
  have eXLOp : hp.sc rXLO = Xf O owner cd κ s.Dlo := by rwa [Fqs.1 rXLO (by decide)] at eXLOq
  have eYLOp : hp.sc rYLO = Yf O owner cd κ s.Dlo := by rwa [Fqs.1 rYLO (by decide)] at eYLOq
  rw [eYp, eMUp, eXp] at eT1
  rw [eYLOp, eMUp, eXLOp] at eT2
  have hbD := E.xyb s.Dlo
  have hbA := E.xyb (ansF O cd κ A μ)
  rw [eYp, eMUp, eXp, eYLOp, eXLOp] at wq
  have wa : ha.w ≤ h.w + 21 + 2 * (M + 1000) ^ 5 := by
    rw [eha]; simp only [SolE_set_w]; rw [hMU]; omega
  have hDNq : hq.sc rDN = 0 := by
    rw [Fqs.1 rDN (by decide), Fps.1 rDN (by decide), Fas.1 rDN (by decide), hDN]
  have b1 := SolE_bQ_sub (Yf O owner cd κ (ansF O cd κ A μ)) (μ * Xf O owner cd κ (ansF O cd κ A μ))
  have b2 := SolE_bQ_sub (Yf O owner cd κ s.Dlo) (μ * Xf O owner cd κ s.Dlo)
  have b3 := SolE_bQ_mul μ (Xf O owner cd κ (ansF O cd κ A μ))
  have b4 := SolE_bQ_mul μ (Xf O owner cd κ s.Dlo)
  have wt : (testW L hq rT2 rT1).w ≤ hq.w + 100 * (M + 1000) + 12 * (M + 1000) ^ 5 := by
    simp only [SolE_testW_w]; rw [eT1, eT2]; omega
  have Ft : Frame h0 (testW L hq rT2 rT1) SolE_RS SolE_AS := SolE_frame_trans Fq SolE_frame_testW
  rw [round, if_neg hncd]
  by_cases himp : Yf O owner cd κ s.Dlo - μ * Xf O owner cd κ s.Dlo <
      Yf O owner cd κ (ansF O cd κ A μ) - μ * Xf O owner cd κ (ansF O cd κ A μ)
  · rw [if_pos himp]
    have hmidb : bitSizeQ ((s.lo + s.hi) / 2) ≤ (M + 1000) ^ 4 := by
      by_cases hb : β < Xf O owner cd κ (ansF O cd κ A ((s.lo + s.hi) / 2))
      · exact hnext _ (by rw [round, if_neg hncd, ← hμdef, if_pos himp, if_pos hb])
      · exact hnext _ (by rw [round, if_neg hncd, ← hμdef, if_pos himp, if_neg hb])
    have Hmt : SolE_Mt O owner cd κ (testW L hq rT2 rT1) s :=
      SolE_Mt_frame (SolE_Mt_frame (SolE_Mt_frame (SolE_Mt_frame Hm Fas (by decide) (by decide))
        Fps (by decide) (by decide)) Fqs (by decide) (by decide)) (SolE_frame_testW (rs := []) (as := [])) (by decide)
        (by decide)
    obtain ⟨h1, r1, F1, eDN1, w1, Hm1⟩ := SolE_Bis E Ft s Hmt hlo0 hlohi hhi1 hlob hhib hmidb
    refine ⟨h1, SolE_seqs_cons ra (SolE_seqs_cons rp (SolE_seqs_append [_, _, _, _] [_] rq
      (Runs.ite_t (by decide) (by decide) (by rw [eT1, eT2]; exact himp) r1))), F1, ?_, ?_⟩
    · omega
    · have eDN : h1.sc rDN = 0 := by rw [eDN1]; simpa using hDNq
      split_ifs with hc
      · exact ⟨by simpa [hc] using Hm1, eDN⟩
      · exact ⟨by simpa [hc] using Hm1, eDN⟩
  · rw [if_neg himp]
    refine ⟨SolE_set (testW L hq rT2 rT1) rDN 1 (20 + bitSizeQ 1),
      SolE_seqs_cons ra (SolE_seqs_cons rp (SolE_seqs_append [_, _, _, _] [_] rq
      (Runs.ite_f (by decide) (by decide) (by rw [eT1, eT2]; exact himp)
        (SolE_r_const 1 (by decide))))),
      SolE_frame_trans Ft (SolE_frame_set (by decide)), ?_, ?_, ?_⟩
    · simp only [SolE_set_w, SolE_bQ_one]; omega
    · exact SolE_Mt_frame (SolE_Mt_frame (SolE_Mt_frame (SolE_Mt_frame (SolE_Mt_frame Hm Fas
        (by decide) (by decide)) Fps (by decide) (by decide)) Fqs (by decide) (by decide))
        (SolE_frame_testW (rs := []) (as := [])) (by decide) (by decide))
        (SolE_frame_set (rs := [rDN]) (as := []) (by simp))
        (by decide) (by decide)
    · simp

theorem SolE_body (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (s : SSt n) (Hm : SolE_Mt O owner cd κ h s)
    (hDN : h.sc rDN = 0)
    (hμ0 : 0 ≤ slope (Xf O owner cd κ) (Yf O owner cd κ) s)
    (hμb : bitSizeQ (slope (Xf O owner cd κ) (Yf O owner cd κ) s) ≤ (M + 1000) ^ 5)
    (hlo0 : 0 ≤ s.lo) (hlohi : s.lo < s.hi) (hhi1 : cd = true → s.hi ≤ 1)
    (hlob : bitSizeQ s.lo ≤ (M + 1000) ^ 4) (hhib : bitSizeQ s.hi ≤ (M + 1000) ^ 4)
    (hnext : ∀ s', round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd s = some s' →
      bitSizeQ ((s.lo + s.hi) / 2) ≤ (M + 1000) ^ 4) :
    ∃ h1, Runs L O solveBody (testW L h rDN rONE) h1 ∧
      Frame h0 h1 SolE_RS SolE_AS ∧ h1.w ≤ h.w + 3 * (M + 1000) ^ 8 ∧
      (match round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd s with
       | none => SolE_Mt O owner cd κ h1 s ∧ h1.sc rDN = 1
       | some s' => SolE_Mt O owner cd κ h1 s' ∧ h1.sc rDN = 0) := by
  set μ := slope (Xf O owner cd κ) (Yf O owner cd κ) s with hμdef
  have K1 : 1000 ≤ M + 1000 := by omega
  have p45 := SolE_pow_le (M + 1000) 4 5 K1 (by omega)
  have p58 := SolE_pow_le (M + 1000) 5 8 K1 (by omega)
  have p15 := SolE_pow_le (M + 1000) 1 5 K1 (by omega)
  rw [pow_one] at p15
  have hCW := E.cw
  obtain ⟨hc0, -, -, hMD0, -, -⟩ := SolE_env_at E hF
  have Ft : Frame h0 (testW L h rDN rONE) SolE_RS SolE_AS := SolE_frame_trans hF SolE_frame_testW
  obtain ⟨hb, rb, eMU, eFL, Fbs, wb⟩ := SolE_B1 (L := L) (O := O) (testW L h rDN rONE)
  obtain ⟨eLO, eHI, hDLO, hDHI, eXLO, eYLO, eXHI, eYHI⟩ := Hm
  simp only [SolE_testW_sc] at eMU wb
  rw [eXLO, eYLO, eXHI, eYHI] at eMU wb
  change hb.sc rMU = μ at eMU
  change _ ≤ _ + _ + _ + bitSizeQ μ at wb
  have Fb : Frame h0 hb SolE_RS SolE_AS := SolE_frame_trans Ft (SolE_frame_mono Fbs (by decide)
    (by decide))
  have hMDb : hb.sc rMD = if cd then 1 else 0 := by rw [Fbs.1 rMD (by decide)]; simpa using hMD0
  have hONEb : hb.sc rONE = 1 := by rw [Fbs.1 rONE (by decide)]; simpa using hc0.h1
  obtain ⟨hc, rc, eFLc, Fcs, wc⟩ := SolE_ite1 (L := L) (O := O) (cd := cd) hb hMDb hONEb
  rw [eMU, eFL] at eFLc
  rw [eMU] at wc
  have Fc : Frame h0 hc SolE_RS SolE_AS := SolE_frame_trans Fb (SolE_frame_mono Fcs (by decide)
    (by decide))
  have hONEc : hc.sc rONE = 1 := by rw [Fcs.1 rONE (by decide)]; exact hONEb
  have Hmc : SolE_Mt O owner cd κ hc s :=
    SolE_Mt_frame (SolE_Mt_frame (SolE_Mt_frame ⟨eLO, eHI, hDLO, hDHI, eXLO, eYLO, eXHI, eYHI⟩
      (SolE_frame_testW (rs := []) (as := [])) (by decide) (by decide)) Fbs (by decide)
      (by decide)) Fcs (by decide) (by decide)
  have hDNc : hc.sc rDN = 0 := by
    rw [Fcs.1 rDN (by decide), Fbs.1 rDN (by decide)]; simpa using hDN
  have bDN : bitSizeQ (h.sc rDN) + bitSizeQ (h.sc rONE) ≤ 3 := by
    rw [hDN, hc0.h1, SolE_bQ_zero, SolE_bQ_one]
  have Fct : Frame h0 (testW L hc rFL rONE) SolE_RS SolE_AS := SolE_frame_trans Fc SolE_frame_testW
  obtain ⟨x1, x2⟩ := E.xyb s.Dlo
  obtain ⟨x3, x4⟩ := E.xyb s.Dhi
  by_cases hP : cd = true ∧ ¬ μ < 1
  · rw [if_pos hP] at eFLc
    refine ⟨SolE_set (testW L hc rFL rONE) rDN 1 (20 + bitSizeQ 1),
      SolE_seqs_append [_, _, _, _] [_, _] rb (SolE_seqs_cons rc
        (Runs.ite_f (by decide) (by decide) (by rw [eFLc, hONEc]; norm_num)
          (SolE_r_const 1 (by decide)))),
      SolE_frame_trans Fct (SolE_frame_set (by decide)), ?_, ?_⟩
    · simp only [SolE_set_w, SolE_testW_w, SolE_bQ_one, eFLc, hONEc] at wb wc ⊢
      omega
    · rw [round, if_pos hP]
      exact ⟨SolE_Mt_frame (SolE_Mt_frame Hmc (SolE_frame_testW (rs := []) (as := []))
        (by decide) (by decide)) (SolE_frame_set (rs := [rDN]) (as := []) (by simp)) (by decide)
        (by decide), by simp⟩
  · rw [if_neg hP] at eFLc
    have Hmt : SolE_Mt O owner cd κ (testW L hc rFL rONE) s :=
      SolE_Mt_frame Hmc (SolE_frame_testW (rs := []) (as := [])) (by decide) (by decide)
    have eMUc : (testW L hc rFL rONE).sc rMU = μ := by
      simp only [SolE_testW_sc]; rw [Fcs.1 rMU (by decide)]; exact eMU
    obtain ⟨h1, r1, F1, w1, H1⟩ := SolE_A E Fct s Hmt (by simpa using hDNc) eMUc hP hμ0 hμb
      hlo0 hlohi hhi1 hlob hhib hnext
    refine ⟨h1, SolE_seqs_append [_, _, _, _] [_, _] rb (SolE_seqs_cons rc
        (Runs.ite_t (by decide) (by decide) (by rw [eFLc, hONEc]; norm_num) r1)), F1, ?_, H1⟩
    simp only [SolE_testW_w, eFLc, hONEc, SolE_bQ_zero, SolE_bQ_one] at wb wc w1
    omega

theorem SolE_round_some {ans : ℚ → Finset (Fin n)} {X Y : Finset (Fin n) → ℚ} {β : ℚ} {cd : Bool}
    {s s' : SSt n} (h : round ans X Y β cd s = some s') :
    s'.lo = (s.lo + s.hi) / 2 ∨ s'.hi = (s.lo + s.hi) / 2 := by
  unfold round at h
  split_ifs at h <;> (try simp at h) <;> (cases h; simp)

theorem SolE_mainloop (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (s0 : SSt n) (R : ℕ)
    (hR : round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd
      (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R s0) = none)
    (hsome : ∀ j < R, (round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd
      (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0)).isSome)
    (htraj : ∀ j ≤ R,
      0 ≤ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0).lo ∧
      (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0).lo <
        (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0).hi ∧
      (cd = true → (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0).hi ≤ 1) ∧
      bitSizeQ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0).lo ≤
        (M + 1000) ^ 4 ∧
      bitSizeQ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0).hi ≤
        (M + 1000) ^ 4 ∧
      0 ≤ slope (Xf O owner cd κ) (Yf O owner cd κ)
        (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0) ∧
      bitSizeQ (slope (Xf O owner cd κ) (Yf O owner cd κ)
        (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd j s0)) ≤ (M + 1000) ^ 5)
    (Hm : SolE_Mt O owner cd κ h s0) (hDN : h.sc rDN = 0) :
    ∃ hf, Runs L O (.loop rDN rONE solveBody) h hf ∧ Frame h0 hf SolE_RS SolE_AS ∧
      SolE_Mt O owner cd κ hf
        (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R s0) ∧
      hf.w ≤ h.w + (2 * R + 1) * (3 * (M + 1000) ^ 8) + L.CW + 4 := by
  set it := iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd with hit
  set rd := round (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd with hrd
  set C := 3 * (M + 1000) ^ 8 with hC
  let I : ℕ → HS → Prop := fun m h' => ∃ j, j ≤ R ∧ Frame h0 h' SolE_RS SolE_AS ∧
    SolE_Mt O owner cd κ h' (it j s0) ∧ m ≤ 2 * R + 1 ∧ h'.w + m * C ≤ h.w + (2 * R + 1) * C ∧
    ((h'.sc rDN = 0 ∧ m = 2 * (R - j) + 1) ∨ (h'.sc rDN = 1 ∧ rd (it j s0) = none ∧ m = 0))
  have hI0 : I (2 * R + 1) h := ⟨0, Nat.zero_le _, hF, Hm, le_rfl, by simp, Or.inl ⟨hDN, by simp⟩⟩
  have hstep : ∀ m h', I m h' → h'.sc rDN < h'.sc rONE →
      ∃ m' h1, m' < m ∧ Runs L O solveBody (testW L h' rDN rONE) h1 ∧ I m' h1 := by
    rintro m h' ⟨j, hjR, F', Hm', hm, hw, hcase⟩ hlt
    have hONE : h'.sc rONE = 1 := (SolE_env_at E F').1.h1
    rcases hcase with ⟨hDN', hmj⟩ | ⟨hDN', -, -⟩
    swap
    · rw [hDN', hONE] at hlt; norm_num at hlt
    obtain ⟨t0, t1, t2, t3, t4, t5, t6⟩ := htraj j hjR
    have hnext : ∀ s', rd (it j s0) = some s' →
        bitSizeQ (((it j s0).lo + (it j s0).hi) / 2) ≤ (M + 1000) ^ 4 := by
      intro s' hs'
      have hjR' : j + 1 ≤ R := by
        rcases Nat.lt_or_ge j R with h1 | h1
        · omega
        · have : j = R := by omega
          subst this; rw [hR] at hs'; simp at hs'
      have e : it (j + 1) s0 = s' := by
        rw [hit, SolE_iter_succ]; simp only [← hrd]; rw [hs']
      obtain ⟨-, -, -, b1, b2, -, -⟩ := htraj (j + 1) hjR'
      rw [e] at b1 b2
      rcases SolE_round_some hs' with h1 | h1 <;> rw [← h1] <;> assumption
    obtain ⟨h1, r1, F1, w1, H1⟩ := SolE_body E F' (it j s0) Hm' hDN' t5 t6 t0 t1 t2 t3 t4 hnext
    cases e : rd (it j s0) with
    | none =>
      have H1' : SolE_Mt O owner cd κ h1 (it j s0) ∧ h1.sc rDN = 1 := by
        simp only [← hrd] at H1; rw [e] at H1; exact H1
      refine ⟨0, h1, by omega, r1, j, hjR, F1, H1'.1, by omega, ?_, Or.inr ⟨H1'.2, e, rfl⟩⟩
      have : C ≤ m * C := Nat.le_mul_of_pos_left C (by omega)
      simp only [zero_mul, add_zero]
      linarith
    | some s' =>
      have H1' : SolE_Mt O owner cd κ h1 s' ∧ h1.sc rDN = 0 := by
        simp only [← hrd] at H1; rw [e] at H1; exact H1
      have hjR' : j + 1 ≤ R := by
        rcases Nat.lt_or_ge j R with h2 | h2
        · omega
        · have : j = R := by omega
          subst this; rw [hR] at e; simp at e
      have e2 : it (j + 1) s0 = s' := by
        rw [hit, SolE_iter_succ]; simp only [← hrd]; rw [e]
      refine ⟨2 * (R - (j + 1)) + 1, h1, by omega, r1, j + 1, hjR', F1, e2 ▸ H1'.1, by omega, ?_,
        Or.inl ⟨H1'.2, rfl⟩⟩
      have : m = 2 * (R - (j + 1)) + 1 + 2 := by omega
      rw [this, add_mul] at hw
      linarith
  obtain ⟨m', hf, ⟨j, hjR, Ff, Hmf, -, hwf, hcase⟩, hnot, rloop⟩ :=
    SolE_loop_var (L := L) (O := O) (by decide) (by decide) I hstep (2 * R + 1) h hI0
  have hONE : hf.sc rONE = 1 := (SolE_env_at E Ff).1.h1
  rcases hcase with ⟨hDN', -⟩ | ⟨hDN', hnone, -⟩
  · rw [hDN', hONE] at hnot; norm_num at hnot
  have hjR' : j = R := by
    by_contra hne
    have := hsome j (by omega)
    rw [hnone] at this; simp at this
  subst hjR'
  refine ⟨testW L hf rDN rONE, rloop, SolE_frame_trans Ff SolE_frame_testW,
    SolE_Mt_frame Hmf (SolE_frame_testW (rs := []) (as := [])) (by decide) (by decide), ?_⟩
  simp only [SolE_testW_w, hDN', hONE, SolE_bQ_one]
  omega

theorem SolE_tail (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (o x y : ℕ) (ho : o < 16) (hoAS : o ∈ SolE_AS)
    (hx : x < 32) (hy : y < 32) (hxR : x ∈ SolE_RS) (hyR : y ∈ SolE_RS) (hxy : x ≠ y)
    (hxYD : x ≠ rYD) (D : Finset (Fin n)) (hD : SetArr h aDD D) :
    ∃ h1, Runs L O (seqs [copyArr aDD o, .add x rXD rZERO, .add y rYD rZERO]) h h1 ∧
      h1.sc x = h.sc rXD ∧ h1.sc y = h.sc rYD ∧ SetArr h1 o D ∧
      Frame h h1 [rE, rT1, x, y] [o] ∧ Frame h0 h1 SolE_RS SolE_AS ∧
      h1.w ≤ h.w + (M + 1000) ^ 3 + 42 + 2 * (bitSizeQ (h.sc rXD) + bitSizeQ (h.sc rYD)) := by
  have hz : h.sc rZERO = 0 := (SolE_env_at E hF).1.h0
  obtain ⟨h2, r2, hS2, F2s, F2, w2⟩ := SolE_copy E hF aDD o (by decide) ho hoAS D hD
  have e1 : ∀ j, j ∉ [rE, rT1] → h2.sc j = h.sc j := fun j hj => F2s.1 j hj
  have hz2 : h2.sc rZERO = 0 := by rw [e1 rZERO (by decide), hz]
  have r3 := SolE_mov (L := L) (O := O) (x := x) (y := rXD) hx (by decide) h2 hz2
  have r4 := SolE_mov (L := L) (O := O) (x := y) (y := rYD) hy (by decide)
    (SolE_set h2 x (h2.sc rXD) (20 + bitSizeQ (h2.sc rXD) + 1 + bitSizeQ (h2.sc rXD)))
    (by simp only [SolE_set_sc]; split_ifs with hh
        · exact absurd hh.symm (by intro h'; subst h'; revert hxR; decide)
        · exact hz2)
  have eXD := e1 rXD (by decide)
  have eYD := e1 rYD (by decide)
  refine ⟨_, SolE_seqs_cons r2 (SolE_seqs_cons r3 r4), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hxy, eXD]
  · simp [Ne.symm hxYD, eYD]
  · intro e; simpa using hS2 e
  · refine ⟨fun j hj => ?_, fun o' ho' => ?_, ?_, ?_⟩
    · simp only [SolE_set_sc]
      rw [if_neg (fun hh => hj (by simp [hh])), if_neg (fun hh => hj (by simp [hh]))]
      exact e1 j (fun hh => hj (by simp at hh ⊢; tauto))
    · simp only [SolE_set_ar]; rw [F2s.2.1 o' ho']
    · simp only [SolE_set_out]; rw [F2s.2.2.1]
    · simp only [SolE_set_olen]; rw [F2s.2.2.2]
  · exact SolE_frame_trans F2 (SolE_frame_trans (SolE_frame_set hxR) (SolE_frame_set hyR))
  · simp only [SolE_set_w, SolE_set_sc]
    rw [if_neg (Ne.symm hxYD), eXD, eYD]
    omega

theorem SolE_pre (E : SolE_Env L O owner A cd β κ M σ h0) :
    ∃ h1, Runs L O (seqs [.const rLO 0, .add rTT rLO rZERO, probe,
        copyArr aDD aDLO, .add rXLO rXD rZERO, .add rYLO rYD rZERO]) h0 h1 ∧
      Frame h0 h1 SolE_RS SolE_AS ∧ h1.sc rLO = 0 ∧ SetArr h1 aDLO (ansF O cd κ A 0) ∧
      h1.sc rXLO = Xf O owner cd κ (ansF O cd κ A 0) ∧
      h1.sc rYLO = Yf O owner cd κ (ansF O cd κ A 0) ∧
      h1.w ≤ h0.w + (M + 1000) ^ 8 + (M + 1000) ^ 5 := by
  have K1 : 1000 ≤ M + 1000 := by omega
  have p45 := SolE_pow_le (M + 1000) 4 5 K1 (by omega)
  have p35 := SolE_pow_le (M + 1000) 3 5 K1 (by omega)
  have hz : h0.sc rZERO = 0 := E.ctx.h0
  have r1 := SolE_r_const (L := L) (O := O) (h := h0) (x := rLO) 0 (by decide)
  set ha := SolE_set h0 rLO 0 (20 + bitSizeQ 0) with eha
  have hza : ha.sc rZERO = 0 := by rw [eha]; simp [hz]
  have r2 := SolE_mov (L := L) (O := O) (x := rTT) (y := rLO) (by decide) (by decide) ha hza
  set hb := SolE_set ha rTT (ha.sc rLO) (20 + bitSizeQ (ha.sc rLO) + 1 + bitSizeQ (ha.sc rLO))
    with ehb
  have Fbs : Frame h0 hb [rLO, rTT] [] :=
    SolE_frame_trans (SolE_frame_set (by simp)) (SolE_frame_set (by simp))
  have Fb : Frame h0 hb SolE_RS SolE_AS := SolE_frame_mono Fbs (by decide) (by decide)
  have eTT : hb.sc rTT = 0 := by rw [ehb, eha]; simp
  have hb5 : bitSizeQ (0 : ℚ) ≤ (M + 1000) ^ 5 := by
    rw [SolE_bQ_zero]; exact Nat.one_le_pow 5 (M + 1000) (by omega)
  obtain ⟨hp, rp, hDp, eXp, eYp, Fps, Fp, wp⟩ := SolE_probe E Fb 0 eTT le_rfl
    (fun _ => by norm_num) hb5
  obtain ⟨h1, r3, eX, eY, hD1, F1s, F1, w1⟩ := SolE_tail E Fp aDLO rXLO rYLO (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ hDp
  refine ⟨h1, SolE_seqs_cons r1 (SolE_seqs_cons r2 (SolE_seqs_cons rp r3)), F1, ?_, hD1,
    by rw [eX, eXp], by rw [eY, eYp], ?_⟩
  · rw [F1s.1 rLO (by decide), Fps.1 rLO (by decide), ehb, eha]; simp
  · have := E.xyb (ansF O cd κ A 0)
    rw [eXp, eYp] at w1
    have wb : hb.w ≤ h0.w + 50 := by
      rw [ehb, eha]; simp [SolE_bQ_zero]
    have := Nat.one_le_pow 4 (M + 1000) (by omega)
    omega

theorem SolE_B4 (h : HS) : ∃ h1, Runs L O (seqs [.sub rT1 rBETA rXHI, .sub rT2 rXLO rXHI,
      .div rTH rT1 rT2, .mul rT1 rTH rYLO, .sub rT2 rONE rTH, .mul rT2 rT2 rYHI,
      .add rVAL rT1 rT2]) h h1 ∧
    h1.sc rTH = (h.sc rBETA - h.sc rXHI) / (h.sc rXLO - h.sc rXHI) ∧
    h1.sc rVAL = (h.sc rBETA - h.sc rXHI) / (h.sc rXLO - h.sc rXHI) * h.sc rYLO +
      (h.sc rONE - (h.sc rBETA - h.sc rXHI) / (h.sc rXLO - h.sc rXHI)) * h.sc rYHI ∧
    Frame h h1 [rT1, rT2, rTH, rVAL] [] ∧
    h1.w ≤ h.w + 500 + 300 * (bitSizeQ (h.sc rBETA) + bitSizeQ (h.sc rXHI) +
      bitSizeQ (h.sc rXLO) + bitSizeQ (h.sc rYLO) + bitSizeQ (h.sc rYHI) +
      bitSizeQ (h.sc rONE)) := by
  refine ⟨_, SolE_seqs_cons (SolE_r_sub (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_sub (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_div (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_mul (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_sub (by decide) (by decide) (by decide))
    (SolE_seqs_cons (SolE_r_mul (by decide) (by decide) (by decide))
      (SolE_r_add (by decide) (by decide) (by decide))))))), ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact SolE_frame_mono (SolE_frame_trans (SolE_frame_set (by simp))
      (SolE_frame_trans (SolE_frame_set (by simp)) (SolE_frame_trans (SolE_frame_set (by simp))
      (SolE_frame_trans (SolE_frame_set (by simp)) (SolE_frame_trans (SolE_frame_set (by simp))
      (SolE_frame_trans (SolE_frame_set (by simp)) (SolE_frame_set (by simp))))))))
      (fun _ h => h) (fun _ h => h)
  · simp only [SolE_set_w, SolE_set_sc]
    simp only [rT1, rT2, rTH, rVAL, rBETA, rXHI, rXLO, rYLO, rYHI, rONE]
    norm_num
    set b := h.sc 14
    set xh := h.sc 23
    set xl := h.sc 21
    set yl := h.sc 22
    set yh := h.sc 24
    set o := h.sc 7
    have a1 := SolE_bQ_sub b xh
    have a2 := SolE_bQ_sub xl xh
    have a3 := SolE_bQ_div (b - xh) (xl - xh)
    have a4 := SolE_bQ_mul ((b - xh) / (xl - xh)) yl
    have a5 := SolE_bQ_sub o ((b - xh) / (xl - xh))
    have a6 := SolE_bQ_mul (o - (b - xh) / (xl - xh)) yh
    have a7 := SolE_bQ_add ((b - xh) / (xl - xh) * yl) ((o - (b - xh) / (xl - xh)) * yh)
    omega

def SolE_Lo (O : Oracle) (owner : Fin n → Fin k) (cd : Bool) (κ : ℚ) (h : HS)
    (D : Finset (Fin n)) : Prop :=
  h.sc rLO = 0 ∧ SetArr h aDLO D ∧ h.sc rXLO = Xf O owner cd κ D ∧ h.sc rYLO = Yf O owner cd κ D

theorem SolE_Lo_frame {h h' : HS} {D : Finset (Fin n)} {rs as : List ℕ}
    (H : SolE_Lo O owner cd κ h D) (F : Frame h h' rs as)
    (hr : rLO ∉ rs ∧ rXLO ∉ rs ∧ rYLO ∉ rs) (ha : aDLO ∉ as) : SolE_Lo O owner cd κ h' D := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  exact ⟨by rw [F.1 _ hr.1]; exact h1, SolE_setArr_frame F ha h2, by rw [F.1 _ hr.2.1]; exact h3,
    by rw [F.1 _ hr.2.2]; exact h4⟩

theorem SolE_hiBF (E : SolE_Env L O owner A cd β κ M σ h0) (hcd : cd = false) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (D0 : Finset (Fin n)) (Hl : SolE_Lo O owner cd κ h D0)
    (hHI : h.sc rHI = 1) (d : ℕ) (hd1 : ∀ j < d, β < Xf O owner cd κ (ansF O cd κ A (2 ^ j)))
    (hd2 : ¬ β < Xf O owner cd κ (ansF O cd κ A (2 ^ d))) (hdM : d ≤ 3 * M + 3) :
    ∃ h2, Runs L O (seqs [.add rTT rHI rZERO, probe,
        .loop rBETA rXD (seqs [.add rHI rHI rHI, .add rTT rHI rZERO, probe]),
        copyArr aDD aDHI, .add rXHI rXD rZERO, .add rYHI rYD rZERO]) h h2 ∧
      Frame h0 h2 SolE_RS SolE_AS ∧ SolE_Lo O owner cd κ h2 D0 ∧ h2.sc rHI = 2 ^ d ∧
      SetArr h2 aDHI (ansF O cd κ A (2 ^ d)) ∧
      h2.sc rXHI = Xf O owner cd κ (ansF O cd κ A (2 ^ d)) ∧
      h2.sc rYHI = Yf O owner cd κ (ansF O cd κ A (2 ^ d)) ∧
      h2.w ≤ h.w + 6 * (M + 1000) ^ 9 := by
  have K1 : 1000 ≤ M + 1000 := by omega
  have p45 := SolE_pow_le (M + 1000) 4 5 K1 (by omega)
  have p35 := SolE_pow_le (M + 1000) 3 5 K1 (by omega)
  have p58 := SolE_pow_le (M + 1000) 5 8 K1 (by omega)
  have p15 := SolE_pow_le (M + 1000) 1 5 K1 (by omega)
  rw [pow_one] at p15
  have hCW := E.cw
  have hβb := E.βb
  set C := 2 * (M + 1000) ^ 8 with hC
  have hz : h.sc rZERO = 0 := (SolE_env_at E hF).1.h0
  have ra := SolE_mov (L := L) (O := O) (x := rTT) (y := rHI) (by decide) (by decide) h hz
  set ha := SolE_set h rTT (h.sc rHI) (20 + bitSizeQ (h.sc rHI) + 1 + bitSizeQ (h.sc rHI)) with eha
  have Fa : Frame h0 ha SolE_RS SolE_AS := SolE_frame_trans hF (SolE_frame_set (by decide))
  have eTTa : ha.sc rTT = 1 := by rw [eha]; simp [hHI]
  have b1 : bitSizeQ (1 : ℚ) ≤ (M + 1000) ^ 5 := by
    rw [SolE_bQ_one]; have := Nat.one_le_pow 4 (M + 1000) (by omega); omega
  obtain ⟨hp, rp, hDp, eXp, eYp, Fps, Fp, wp⟩ := SolE_probe E Fa 1 eTTa zero_le_one
    (fun hc => by rw [hcd] at hc; exact absurd hc (by decide)) b1
  let I : ℕ → HS → Prop := fun m h' => ∃ j, j ≤ d ∧ m = d - j ∧ Frame h0 h' SolE_RS SolE_AS ∧
    SolE_Lo O owner cd κ h' D0 ∧ h'.sc rHI = 2 ^ j ∧ SetArr h' aDD (ansF O cd κ A (2 ^ j)) ∧
    h'.sc rXD = Xf O owner cd κ (ansF O cd κ A (2 ^ j)) ∧
    h'.sc rYD = Yf O owner cd κ (ansF O cd κ A (2 ^ j)) ∧ h'.w + m * C ≤ hp.w + d * C
  have Hlp : SolE_Lo O owner cd κ hp D0 :=
    SolE_Lo_frame (SolE_Lo_frame Hl (SolE_frame_set (rs := [rTT]) (as := []) (by simp))
      (by decide) (by decide)) Fps (by decide) (by decide)
  have hHIp : hp.sc rHI = 1 := by rw [Fps.1 rHI (by decide), eha]; simp [hHI]
  have hI0 : I d hp := ⟨0, Nat.zero_le _, by simp, Fp, Hlp, by simp [hHIp], by simpa using hDp,
    by simpa using eXp, by simpa using eYp, by simp⟩
  have hstep : ∀ m h', I m h' → h'.sc rBETA < h'.sc rXD →
      ∃ m' h1, m' < m ∧ Runs L O (seqs [.add rHI rHI rHI, .add rTT rHI rZERO, probe])
        (testW L h' rBETA rXD) h1 ∧ I m' h1 := by
    rintro m h' ⟨j, hjd, hm, F', Hl', eHI', hD', eX', eY', hw'⟩ hlt
    have hbt : h'.sc rBETA = β := (SolE_env_at E F').2.2.2.2.1
    have hjd' : j < d := by
      rcases Nat.lt_or_ge j d with h1 | h1
      · exact h1
      · exfalso; have : j = d := by omega
        subst this; rw [hbt, eX'] at hlt; exact hd2 hlt
    have Ft : Frame h0 (testW L h' rBETA rXD) SolE_RS SolE_AS := SolE_frame_trans F' SolE_frame_testW
    have r1 := SolE_r_add (L := L) (O := O) (h := testW L h' rBETA rXD) (x := rHI) (y := rHI)
      (z := rHI) (by decide) (by decide) (by decide)
    set hu := SolE_set (testW L h' rBETA rXD) rHI ((testW L h' rBETA rXD).sc rHI +
      (testW L h' rBETA rXD).sc rHI) (20 + bitSizeQ ((testW L h' rBETA rXD).sc rHI) +
      bitSizeQ ((testW L h' rBETA rXD).sc rHI) + bitSizeQ ((testW L h' rBETA rXD).sc rHI +
      (testW L h' rBETA rXD).sc rHI)) with ehu
    have hzu : hu.sc rZERO = 0 := by
      rw [ehu]; simp only [SolE_set_sc, SolE_testW_sc]; exact (SolE_env_at E F').1.h0
    have r2 := SolE_mov (L := L) (O := O) (x := rTT) (y := rHI) (by decide) (by decide) hu hzu
    set hv := SolE_set hu rTT (hu.sc rHI) (20 + bitSizeQ (hu.sc rHI) + 1 + bitSizeQ (hu.sc rHI))
      with ehv
    have eHIu : hu.sc rHI = 2 ^ (j + 1) := by
      rw [ehu]; simp only [SolE_set_sc, SolE_testW_sc, if_true]; rw [eHI']; ring
    have Fv : Frame h0 hv SolE_RS SolE_AS := SolE_frame_trans (SolE_frame_trans Ft
      (SolE_frame_set (by decide))) (SolE_frame_set (by decide))
    have eTTv : hv.sc rTT = 2 ^ (j + 1) := by rw [ehv]; simp [eHIu]
    have bj : bitSizeQ ((2 : ℚ) ^ (j + 1)) ≤ (M + 1000) ^ 5 := by
      rw [SolE_bQ_pow2]; omega
    obtain ⟨hq, rq, hDq, eXq, eYq, Fqs, Fq, wq⟩ := SolE_probe E Fv _ eTTv (by positivity)
      (fun hc => by rw [hcd] at hc; exact absurd hc (by decide)) bj
    refine ⟨d - (j + 1), hq, by omega, SolE_seqs_cons r1 (SolE_seqs_cons r2 rq),
      j + 1, hjd', rfl, Fq, ?_, ?_, hDq, eXq, eYq, ?_⟩
    · exact SolE_Lo_frame (SolE_Lo_frame (SolE_Lo_frame (SolE_Lo_frame Hl'
        (SolE_frame_testW (rs := []) (as := [])) (by decide) (by decide))
        (SolE_frame_set (rs := [rHI]) (as := []) (by simp)) (by decide) (by decide))
        (SolE_frame_set (rs := [rTT]) (as := []) (by simp)) (by decide) (by decide)) Fqs
        (by decide) (by decide)
    · rw [Fqs.1 rHI (by decide), ehv]; simp only [SolE_set_sc]; norm_num [rHI, rTT]
      exact eHIu
    · have hXb := (E.xyb (ansF O cd κ A (2 ^ j))).1
      have wv : hv.w ≤ h'.w + L.CW + bitSizeQ β + (M + 1000) ^ 4 + 100 + 6 * (j + 3) := by
        rw [ehv, ehu]
        simp only [SolE_set_w, SolE_set_sc, SolE_testW_w, SolE_testW_sc, if_true]
        rw [hbt, eX', eHI', show (2 : ℚ) ^ j + 2 ^ j = 2 ^ (j + 1) by ring]
        simp only [SolE_bQ_pow2]
        omega
      have hm' : m = d - (j + 1) + 1 := by omega
      rw [hm', add_mul, one_mul] at hw'
      omega
  obtain ⟨m', hf, ⟨j, hjd, hm, Ff, Hlf, eHIf, hDf, eXf, eYf, hwf⟩, hnot, rloop⟩ :=
    SolE_loop_var (L := L) (O := O) (by decide) (by decide) I hstep d hp hI0
  have hbtf : hf.sc rBETA = β := (SolE_env_at E Ff).2.2.2.2.1
  have hjd' : j = d := by
    by_contra hne
    exact hnot (by rw [hbtf, eXf]; exact hd1 j (by omega))
  subst j
  have Fft : Frame h0 (testW L hf rBETA rXD) SolE_RS SolE_AS := SolE_frame_trans Ff SolE_frame_testW
  obtain ⟨h2, r2, eX2, eY2, hD2, F2s, F2, w2⟩ := SolE_tail E Fft aDHI rXHI rYHI (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (fun e => by simpa using hDf e)
  refine ⟨h2, SolE_seqs_cons ra (SolE_seqs_cons rp (SolE_seqs_cons rloop r2)), F2,
    SolE_Lo_frame (SolE_Lo_frame Hlf (SolE_frame_testW (rs := []) (as := [])) (by decide)
      (by decide)) F2s (by decide) (by decide),
    by rw [F2s.1 rHI (by decide)]; simpa using eHIf, hD2,
    by rw [eX2]; simpa using eXf, by rw [eY2]; simpa using eYf, ?_⟩
  simp only [SolE_testW_w, SolE_testW_sc] at w2
  rw [eXf, eYf, hbtf] at w2
  have hx := E.xyb (ansF O cd κ A (2 ^ d))
  have wa : ha.w ≤ h.w + 30 := by rw [eha]; simp [hHI, SolE_bQ_one]
  have hm0 : m' = 0 := by omega
  rw [hm0, zero_mul, add_zero] at hwf
  have hdC : (d + 2) * C ≤ 6 * (M + 1000) ^ 9 := by
    rw [hC, show (M + 1000) ^ 9 = (M + 1000) * (M + 1000) ^ 8 by ring]
    have : d + 2 ≤ 3 * (M + 1000) := by omega
    calc (d + 2) * (2 * (M + 1000) ^ 8) ≤ (3 * (M + 1000)) * (2 * (M + 1000) ^ 8) :=
          Nat.mul_le_mul_right _ this
      _ = 6 * ((M + 1000) * (M + 1000) ^ 8) := by ring
  have : (d + 2) * C = d * C + C + C := by ring
  omega

theorem SolE_hiCD (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (D0 : Finset (Fin n)) (Hl : SolE_Lo O owner cd κ h D0) :
    ∃ h2, Runs L O (seqs [zeroArr aDHI, .const rXHI 0, .const rYHI 0]) h h2 ∧
      Frame h0 h2 SolE_RS SolE_AS ∧ SolE_Lo O owner cd κ h2 D0 ∧ h2.sc rHI = h.sc rHI ∧
      SetArr h2 aDHI (∅ : Finset (Fin n)) ∧ h2.sc rXHI = 0 ∧ h2.sc rYHI = 0 ∧
      h2.w ≤ h.w + (M + 1000) ^ 3 + 42 := by
  obtain ⟨h1, r1, hD1, F1s, F1, w1⟩ := SolE_zero E hF
  refine ⟨_, SolE_seqs_cons r1 (SolE_seqs_cons (SolE_r_const 0 (by decide))
    (SolE_r_const 0 (by decide))), SolE_frame_trans F1 (SolE_frame_trans
      (SolE_frame_set (by decide)) (SolE_frame_set (by decide))), ?_, ?_, ?_, by simp, by simp, ?_⟩
  · exact SolE_Lo_frame (SolE_Lo_frame (SolE_Lo_frame Hl F1s (by decide) (by decide))
      (SolE_frame_set (rs := [rXHI]) (as := []) (by simp)) (by decide) (by decide))
      (SolE_frame_set (rs := [rYHI]) (as := []) (by simp)) (by decide) (by decide)
  · simp only [SolE_set_sc]; norm_num [rHI, rXHI, rYHI]; exact F1s.1 19 (by decide)
  · intro e; simpa using hD1 e
  · simp only [SolE_set_w, SolE_bQ_zero]; omega

theorem SolE_hi (E : SolE_Env L O owner A cd β κ M σ h0) {h : HS}
    (hF : Frame h0 h SolE_RS SolE_AS) (Hl : SolE_Lo O owner cd κ h (ansF O cd κ A 0)) (d : ℕ)
    (hd : cd = false → (∀ j < d, β < Xf O owner cd κ (ansF O cd κ A (2 ^ j))) ∧
      ¬ β < Xf O owner cd κ (ansF O cd κ A (2 ^ d)))
    (hdM : d ≤ 3 * M + 3) (hX0 : Xf O owner cd κ ∅ = 0) (hY0 : Yf O owner cd κ ∅ = 0) :
    ∃ h2, Runs L O (seqs [.const rHI 1,
        .ite rMD rONE
          (seqs [.add rTT rHI rZERO, probe,
                 .loop rBETA rXD (seqs [.add rHI rHI rHI, .add rTT rHI rZERO, probe]),
                 copyArr aDD aDHI, .add rXHI rXD rZERO, .add rYHI rYD rZERO])
          (seqs [zeroArr aDHI, .const rXHI 0, .const rYHI 0])]) h h2 ∧
      Frame h0 h2 SolE_RS SolE_AS ∧ SolE_Mt O owner cd κ h2 (st0 O owner cd A β κ d) ∧
      h2.w ≤ h.w + 7 * (M + 1000) ^ 9 := by
  have hCW := E.cw
  have K1 : 1000 ≤ M + 1000 := by omega
  have p39 := SolE_pow_le (M + 1000) 3 9 K1 (by omega)
  have p19 := SolE_pow_le (M + 1000) 1 9 K1 (by omega)
  rw [pow_one] at p19
  have r1 := SolE_r_const (L := L) (O := O) (h := h) (x := rHI) 1 (by decide)
  set hc := SolE_set h rHI 1 (20 + bitSizeQ 1) with ehc
  have Fc : Frame h0 hc SolE_RS SolE_AS := SolE_frame_trans hF (SolE_frame_set (by decide))
  obtain ⟨-, -, -, hMD, -, -⟩ := SolE_env_at E Fc
  have hONE : hc.sc rONE = 1 := (SolE_env_at E Fc).1.h1
  have Ft : Frame h0 (testW L hc rMD rONE) SolE_RS SolE_AS := SolE_frame_trans Fc SolE_frame_testW
  have Hlt : SolE_Lo O owner cd κ (testW L hc rMD rONE) (ansF O cd κ A 0) :=
    SolE_Lo_frame (SolE_Lo_frame Hl (SolE_frame_set (rs := [rHI]) (as := []) (by simp))
      (by decide) (by decide)) (SolE_frame_testW (rs := []) (as := [])) (by decide) (by decide)
  have wt : (testW L hc rMD rONE).w ≤ h.w + 30 + L.CW := by
    rw [ehc]; simp only [SolE_testW_w, SolE_set_w]
    rw [← ehc, hMD, hONE]; split_ifs <;> simp [SolE_bQ_one, SolE_bQ_zero] <;> omega
  cases cd with
  | false =>
    obtain ⟨hd1, hd2⟩ := hd rfl
    obtain ⟨h2, r2, F2, ⟨eLO, hDLO, eXLO, eYLO⟩, eHI, hDHI, eXHI, eYHI, w2⟩ :=
      SolE_hiBF E rfl Ft (ansF O false κ A 0) Hlt (by simp [ehc]) d hd1 hd2 hdM
    have hdbl : dbl (ansF O false κ A) (Xf O owner false κ) β d 1 = 2 ^ d := by
      have := SolE_dbl (ansF O false κ A) (Xf O owner false κ) β d hd1 hd2 d 0 (by omega)
        (by omega)
      rwa [pow_zero] at this
    refine ⟨h2, SolE_seqs_cons r1 (Runs.ite_t (by decide) (by decide)
      (by rw [hMD, hONE]; norm_num) r2), F2, ?_, by omega⟩
    simp only [st0, Bool.false_eq_true, if_false, hdbl]
    exact ⟨eLO, eHI, hDLO, hDHI, eXLO, eYLO, eXHI, eYHI⟩
  | true =>
    obtain ⟨h2, r2, F2, ⟨eLO, hDLO, eXLO, eYLO⟩, eHI, hDHI, eXHI, eYHI, w2⟩ :=
      SolE_hiCD E Ft (ansF O true κ A 0) Hlt
    refine ⟨h2, SolE_seqs_cons r1 (Runs.ite_f (by decide) (by decide)
      (by rw [hMD, hONE]; norm_num) r2), F2, ?_, by omega⟩
    simp only [st0, if_true]
    refine ⟨eLO, ?_, hDLO, hDHI, eXLO, eYLO, by rw [eXHI, hX0], by rw [eYHI, hY0]⟩
    rw [eHI]; simp [ehc]

theorem SolE_st0_eq (O : Oracle) (owner : Fin n → Fin k) (cd : Bool) (A : Finset (Fin n))
    (β κ : ℚ) (d R : ℕ)
    (hd : cd = false → (∀ j < d, β < Xf O owner cd κ (ansF O cd κ A (2 ^ j))) ∧
      ¬ β < Xf O owner cd κ (ansF O cd κ A (2 ^ d))) :
    st0 O owner cd A β κ (d + R) = st0 O owner cd A β κ d := by
  cases cd with
  | true => simp [st0]
  | false =>
    obtain ⟨hd1, hd2⟩ := hd rfl
    have e1 := SolE_dbl (ansF O false κ A) (Xf O owner false κ) β d hd1 hd2 (d + R) 0 (by omega)
      (by omega)
    have e2 := SolE_dbl (ansF O false κ A) (Xf O owner false κ) β d hd1 hd2 d 0 (by omega)
      (by omega)
    rw [pow_zero] at e1 e2
    simp only [st0, Bool.false_eq_true, if_false, e1, e2]

end Body

theorem solve_spec (L : Lay) {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (hv : IsValuation v) (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (σ : ℕ)
    (hrat : IsRatInstance σ v c) (O : Oracle) (hO : IsInstanceOracle owner v c O)
    (h : HS) (hctx : Ctx L n h) (hown : OwnArr h owner) (A : Finset (Fin n)) (hA : SetArr h aSA A)
    (cd : Bool) (β κ : ℚ) (hMD : h.sc rMD = if cd then 1 else 0) (hβ : h.sc rBETA = β)
    (hκ : h.sc rKAP = κ) (hβpos : 0 < β) (hκpos : cd = true → 0 < κ) (hκ0 : cd = false → κ = 0)
    (M : ℕ) (hnM : n ≤ M) (hσM : σ ≤ M) (hCW : L.CW ≤ 100 * M + 1000)
    (hβb : if cd then bitSizeQ β ≤ 2 * (M + 1000) ^ 3 else bitSizeQ β ≤ M)
    (hκb : bitSizeQ κ ≤ 2 * (M + 1000) ^ 3)
    (hownb : ∀ e : Fin n, bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M) :
    ∃ h', Runs L O solve h h' ∧
      h'.sc rTH = (solveL O owner cd A β κ).th ∧ h'.sc rVAL = (solveL O owner cd A β κ).val ∧
      SetArr h' aDLO (solveL O owner cd A β κ).D1 ∧ SetArr h' aDHI (solveL O owner cd A β κ).D2 ∧
      Frame h h' [rE, rF, rT1, rT2, rVD, rCD, rPI, rFL, rPR, rTT, rLO, rHI, rMU, rXLO, rYLO, rXHI,
        rYHI, rXD, rYD, rDN, rTH, rVAL] [aDD, aDLO, aDHI] ∧
      h'.w ≤ h.w + (M + 1000) ^ 14 := by
  have hOK := OK_of_correct owner v c σ hrat O hO
  obtain ⟨hxy, hX0, hY0, d, R, hdM, hRb, hstab, hcond, -, -⟩ :=
    solve_bounds owner v hv c hc σ hrat O hO A cd β κ hβpos hκpos hκ0 M hnM hσM hβb hκb
  have K1 : 1000 ≤ M + 1000 := by omega
  have hβb' : bitSizeQ β ≤ 2 * (M + 1000) ^ 3 := by
    split_ifs at hβb
    · exact hβb
    · have : M ≤ (M + 1000) ^ 3 := by
        calc M ≤ M + 1000 := by omega
          _ = (M + 1000) ^ 1 := (pow_one _).symm
          _ ≤ (M + 1000) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hκnn : 0 ≤ κ := by
    cases cd with
    | true => exact le_of_lt (hκpos rfl)
    | false => rw [hκ0 rfl]
  have E : SolE_Env L O owner A cd β κ M σ h :=
    { ctx := hctx, own := hown, sa := hA, md := hMD, bt := hβ, kp := hκ, ok := hOK, σM := hσM,
      nM := hnM, cw := hCW, κ0 := hκnn, βpos := hβpos, βb := hβb', κb := hκb, xyb := hxy, ob := hownb }
  have p34 := SolE_pow_le (M + 1000) 3 4 K1 (by omega)
  have p48 := SolE_pow_le (M + 1000) 4 8 K1 (by omega)
  have p58 := SolE_pow_le (M + 1000) 5 8 K1 (by omega)
  have p89 := SolE_pow_le (M + 1000) 8 9 K1 (by omega)
  have p912 := SolE_pow_le (M + 1000) 9 12 K1 (by omega)
  have p1214 := SolE_pow_le (M + 1000) 12 14 K1 (by omega)
  have p18 := SolE_pow_le (M + 1000) 1 8 K1 (by omega)
  rw [pow_one] at p18
  have one4 := Nat.one_le_pow 4 (M + 1000) (by omega)
  have hsL : solveL O owner cd A β κ = solveF O owner cd A β κ (d + R) := (hstab (d + R) le_rfl).symm
  obtain ⟨h1, rpre, F1, eLO1, hDLO1, eXLO1, eYLO1, w1⟩ := SolE_pre E
  have hbt1 : h1.sc rBETA = β := (SolE_env_at E F1).2.2.2.2.1
  have Ft : Frame h (testW L h1 rBETA rXLO) SolE_RS SolE_AS := SolE_frame_trans F1 SolE_frame_testW
  have wt : (testW L h1 rBETA rXLO).w ≤ h1.w + L.CW + 2 * (M + 1000) ^ 3 + (M + 1000) ^ 4 := by
    simp only [SolE_testW_w]; rw [hbt1, eXLO1]; have := (hxy (ansF O cd κ A 0)).1; omega
  by_cases hlt : β < Xf O owner cd κ (ansF O cd κ A 0)
  · obtain ⟨hdbl, hsome, hR, htraj⟩ := hcond hlt
    have Hlt : SolE_Lo O owner cd κ (testW L h1 rBETA rXLO) (ansF O cd κ A 0) :=
      ⟨by simpa using eLO1, fun e => by simpa using hDLO1 e, by simpa using eXLO1,
        by simpa using eYLO1⟩
    obtain ⟨h2, r2, F2, Hm2, w2⟩ := SolE_hi E Ft Hlt d hdbl hdM hX0 hY0
    have r3 := SolE_r_const (L := L) (O := O) (h := h2) (x := rDN) 0 (by decide)
    set h3 := SolE_set h2 rDN 0 (20 + bitSizeQ 0) with eh3
    have F3 : Frame h h3 SolE_RS SolE_AS := SolE_frame_trans F2 (SolE_frame_set (by decide))
    have Hm3 : SolE_Mt O owner cd κ h3 (st0 O owner cd A β κ d) :=
      SolE_Mt_frame Hm2 (SolE_frame_set (rs := [rDN]) (as := []) (by simp)) (by decide) (by decide)
    obtain ⟨h4, r4, F4, Hm4, w4⟩ := SolE_mainloop E F3 (st0 O owner cd A β κ d) R hR hsome htraj
      Hm3 (by simp [eh3])
    obtain ⟨h5, r5, eTH, eVAL, F5s, w5⟩ := SolE_B4 (L := L) (O := O) h4
    obtain ⟨-, -, hDLO4, hDHI4, eXLO4, eYLO4, eXHI4, eYHI4⟩ := Hm4
    have hbt4 : h4.sc rBETA = β := (SolE_env_at E F4).2.2.2.2.1
    have hone4 : h4.sc rONE = 1 := (SolE_env_at E F4).1.h1
    simp only [hbt4, eXLO4, eYLO4, eXHI4, eYHI4, hone4] at eTH eVAL w5
    have hiter : iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd (d + R)
        (st0 O owner cd A β κ (d + R)) =
        iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
          (st0 O owner cd A β κ d) := by
      rw [SolE_st0_eq O owner cd A β κ d R hdbl, add_comm]
      exact SolE_iter_stable _ _ _ _ _ _ R hR d
    have hF : solveL O owner cd A β κ =
        ⟨(β - Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dhi) /
          (Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dlo -
           Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dhi),
         (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dlo,
         (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dhi,
         (β - Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dhi) /
          (Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dlo -
           Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dhi) *
          Yf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dlo +
         (1 - (β - Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dhi) /
          (Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dlo -
           Xf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dhi)) *
          Yf O owner cd κ (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
            (st0 O owner cd A β κ d)).Dhi⟩ := by
      rw [hsL, solveF, if_pos hlt]
      simp only [hiter]
    have F5 : Frame h h5 SolE_RS SolE_AS :=
      SolE_frame_trans F4 (SolE_frame_mono F5s (by decide) (by decide))
    refine ⟨h5, ?_, ?_, ?_, ?_, ?_, F5, ?_⟩
    · exact SolE_seqs_append [_, _, _, _, _, _] [_] rpre
        (Runs.ite_t (by decide) (by decide) (by rw [hbt1, eXLO1]; exact hlt)
          (SolE_seqs_append [_, _] _ r2 (SolE_seqs_cons r3 (SolE_seqs_cons r4 r5))))
    · rw [eTH, hF]
    · rw [eVAL, hF]
    · rw [hF]; exact SolE_setArr_frame F5s (by decide) hDLO4
    · rw [hF]; exact SolE_setArr_frame F5s (by decide) hDHI4
    · have hx1 := hxy (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
        (st0 O owner cd A β κ d)).Dlo
      have hx2 := hxy (iter (ansF O cd κ A) (Xf O owner cd κ) (Yf O owner cd κ) β cd R
        (st0 O owner cd A β κ d)).Dhi
      rw [SolE_bQ_one] at w5
      have w3 : h3.w = h2.w + 21 := by rw [eh3]; simp [SolE_bQ_zero]
      have hRC : (2 * R + 1) * (3 * (M + 1000) ^ 8) ≤ 9 * (M + 1000) ^ 12 := by
        have : 2 * R + 1 ≤ 3 * (M + 1000) ^ 4 := by omega
        calc (2 * R + 1) * (3 * (M + 1000) ^ 8) ≤ (3 * (M + 1000) ^ 4) * (3 * (M + 1000) ^ 8) :=
              Nat.mul_le_mul_right _ this
          _ = 9 * (M + 1000) ^ 12 := by ring
      omega
  · have Fte := Ft
    have hz : (testW L h1 rBETA rXLO).sc rZERO = 0 := (SolE_env_at E Ft).1.h0
    have ra := SolE_r_const (L := L) (O := O) (h := testW L h1 rBETA rXLO) (x := rTH) 1 (by decide)
    set ha := SolE_set (testW L h1 rBETA rXLO) rTH 1 (20 + bitSizeQ 1) with eha
    have hza : ha.sc rZERO = 0 := by rw [eha]; simpa using hz
    have rb := SolE_mov (L := L) (O := O) (x := rVAL) (y := rYLO) (by decide) (by decide) ha hza
    set hb := SolE_set ha rVAL (ha.sc rYLO) (20 + bitSizeQ (ha.sc rYLO) + 1 + bitSizeQ (ha.sc rYLO))
      with ehb
    have Fb : Frame h hb SolE_RS SolE_AS := SolE_frame_trans (SolE_frame_trans Ft
      (SolE_frame_set (by decide))) (SolE_frame_set (by decide))
    have eYb : ha.sc rYLO = Yf O owner cd κ (ansF O cd κ A 0) := by rw [eha]; simpa using eYLO1
    have hDb : SetArr hb aDLO (ansF O cd κ A 0) := fun e => by rw [ehb, eha]; simpa using hDLO1 e
    obtain ⟨hc', rc, hDc, Fcs, Fc, wc⟩ := SolE_copy E Fb aDLO aDHI (by decide) (by decide)
      (by decide) _ hDb
    have hF : solveL O owner cd A β κ =
        ⟨1, ansF O cd κ A 0, ansF O cd κ A 0, Yf O owner cd κ (ansF O cd κ A 0)⟩ := by
      rw [hsL, solveF, if_neg hlt]
    refine ⟨hc', ?_, ?_, ?_, ?_, ?_, Fc, ?_⟩
    · exact SolE_seqs_append [_, _, _, _, _, _] [_] rpre
        (Runs.ite_f (by decide) (by decide) (by rw [hbt1, eXLO1]; exact hlt)
          (SolE_seqs_cons ra (SolE_seqs_cons rb rc)))
    · rw [Fcs.1 rTH (by decide), hF, ehb, eha]; simp
    · rw [Fcs.1 rVAL (by decide), hF, ehb]; simp only [SolE_set_sc, if_true]; exact eYb
    · rw [hF]; exact SolE_setArr_frame Fcs (by decide) hDb
    · rw [hF]; exact hDc
    · have := (hxy (ansF O cd κ A 0)).2
      have wb : hb.w ≤ (testW L h1 rBETA rXLO).w + 50 + 2 * (M + 1000) ^ 4 := by
        rw [ehb, eha]; simp only [SolE_set_w, SolE_set_sc]; norm_num [rVAL, rTH, rYLO]
        have e22 : h1.sc 22 = Yf O owner cd κ (ansF O cd κ A 0) := eYLO1
        rw [SolE_bQ_one, e22]; omega
      omega

end P47



namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

section RefRun
variable {n k : ℕ}

def leader (owner : Fin n → Fin k) (e : Fin n) : Fin n :=
  (univ.filter (fun f => owner f = owner e)).min' ⟨e, by simp⟩

noncomputable def splitOf (owner : Fin n → Fin k) (r : Fin n → Bool) : Split k := fun i =>
  by classical exact if h : ∃ e, owner e = i then r (leader owner h.choose) else false

noncomputable def V1r (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) : ℚ :=
  (solveL O owner false (U1 owner ω) B 0).val

noncomputable def kapr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) : ℚ :=
  V1r O owner B ω / (2 * B)

noncomputable def valr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) : ℚ :=
  V1r O owner B ω / 2

noncomputable def mainr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) : SRes n :=
  solveL O owner true (U2 owner ω) (valr O owner B ω) (kapr O owner B ω)

noncomputable def Rr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) (i : Fin k) : ℚ :=
  (solveL O owner true (U2 owner ω \ G owner i) (valr O owner B ω) (kapr O owner B ω)).val

noncomputable def Tr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) (t : ℤ) :
    Finset (Fin n) :=
  if 0 < V1r O owner B ω then (if t = 0 then (mainr O owner B ω).D1 else (mainr O owner B ω).D2)
  else ∅

noncomputable def hitQ (S : Finset (Fin n)) (owner : Fin n → Fin k) (i : Fin k) : ℚ :=
  if (S ∩ G owner i).Nonempty then 1 else 0

noncomputable def Pr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) (i : Fin k) : ℚ :=
  (mainr O owner B ω).th * hitQ (mainr O owner B ω).D1 owner i +
    (1 - (mainr O owner B ω).th) * hitQ (mainr O owner B ω).D2 owner i

noncomputable def sr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) (i : Fin k) : ℚ :=
  ((mainr O owner B ω).val - Rr O owner B ω i) / kapr O owner B ω

open Classical in
noncomputable def payr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) (t : ℤ)
    (i : Fin k) : ℚ :=
  if 0 < V1r O owner B ω ∧ ω i = true ∧ (∃ e, owner e = i) then
    costQ O (i : ℕ) (Tr O owner B ω t ∩ G owner i) +
      (if (Tr O owner B ω t ∩ G owner i).Nonempty ∧ 0 < Pr O owner B ω i then
        sr O owner B ω i / Pr O owner B ω i else 0)
  else 0

noncomputable def distr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) : List ℚ :=
  if 0 < V1r O owner B ω then [(mainr O owner B ω).th, 1 - (mainr O owner B ω).th] else [1]

noncomputable def outr (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) (t : ℤ) :
    List ℚ :=
  encSet (Tr O owner B ω t) ++ List.ofFn (payr O owner B ω t)

end RefRun

def S2Post (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (B : ℚ) (r : Fin n → Bool)
    (h : HS) : Prop :=
  Ctx L n h ∧ h.sc rK = (k : ℚ) ∧ h.sc rB = B ∧ OwnArr h owner ∧
  (∀ e : Fin n, h.ar aLD e = ((leader owner e : ℕ) : ℚ)) ∧
  (∀ e : Fin n, h.ar aOM e = if r (leader owner e) then 1 else 0) ∧
  h.ar aSV 0 = V1r O owner B (splitOf owner r) ∧ h.sc rKAP = kapr O owner B (splitOf owner r) ∧
  (0 < V1r O owner B (splitOf owner r) →
    h.ar aSV 1 = (mainr O owner B (splitOf owner r)).val ∧
    h.ar aSV 2 = (mainr O owner B (splitOf owner r)).th ∧
    SetArr h aX1 (mainr O owner B (splitOf owner r)).D1 ∧
    SetArr h aX2 (mainr O owner B (splitOf owner r)).D2 ∧
    ∀ e : Fin n, leader owner e = e → r e = true →
      h.ar aRR e = Rr O owner B (splitOf owner r) (owner e)) ∧
  h.sc rDN = ((distr O owner B (splitOf owner r)).length : ℚ) ∧
  (∀ t < (distr O owner B (splitOf owner r)).length,
    h.qb t = (distr O owner B (splitOf owner r)).getD t 0) ∧
  h.out = (fun _ => 0) ∧ h.olen = 0

end P47


def MBFM47_C3_marker : ℕ := 0


