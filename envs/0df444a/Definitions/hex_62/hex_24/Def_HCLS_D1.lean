-- Prove2me | Definitions.hex_62.hex_24.Def_HCLS_D1
-- name    : HCLS_D1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:22:10.816715+00:00
-- url     : https://prove2.me/theorems/6224ddda-d050-58ec-b366-35f2af3a0643
-- title:
--   HCLS factory library, part 1
-- statement:
--   Part 1 of the factory-loop library for the hard-core local sampler: the sampling distribution of the signed factory categories, the generating-function identities for the geometric tail with rejection, and the first register-machine lemmas for the factory subroutine (frame reads and the coin-tree semantics of one factory step).
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_91.hex_4e.Def_HCLS_B2
import Definitions.hex_74.hex_9c.Def_HCLS_B3

section
namespace HCLS
namespace FAC
open Finset

noncomputable def gG (x z : ℝ) : ℝ := (1 - x) / (1 + x * z)

section Samp
variable (d : ℕ) (x z : ℕ → ℝ)

noncomputable def Ap (s : ℕ) : ℝ := ∏ i ∈ Ico s d, gG (x i) (z i)
noncomputable def Bp (s : ℕ) : ℝ := ∏ i ∈ Ico s d, (1 - x i)
noncomputable def Tv : ℝ := (Ap d x z 0 - Bp d x 0) / (1 - Bp d x 0)
noncomputable def samp (s nz : ℕ) : ℝ :=
  if nz = 0 then Ap d x z s - Bp d x s + Bp d x s * Tv d x z else Ap d x z s
noncomputable def Xs (s : ℕ) : ℝ := ∑ i ∈ Ico s d, x i / (1 - x i)
noncomputable def Ys (s : ℕ) : ℝ := ∑ i ∈ Ico s d, 1 / (1 - x i) + 1
noncomputable def m00 : ℝ := Xs d x 0 / (1 - Bp d x 0)
noncomputable def it00 : ℝ := Ys d x 0 / (1 - Bp d x 0)
noncomputable def mm (s nz : ℕ) : ℝ := Xs d x s + if nz = 0 then Bp d x s * m00 d x else 0
noncomputable def itt (s nz : ℕ) : ℝ := Ys d x s + if nz = 0 then Bp d x s * it00 d x else 0

def Good : Prop := ∀ i < d, 0 < x i ∧ x i ≤ 1 / 2 ∧ |z i| ≤ 1

end Samp

section Lemmas
variable {d : ℕ} {x z : ℕ → ℝ}

theorem gG_facts {x z : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hz : |z| ≤ 1) :
    0 < 1 + x * z ∧ 0 < gG x z ∧ gG x z ≤ 1 ∧ |gG x z - (1 - x)| ≤ x ∧
      gG x z * (1 + x * z) = 1 - x := by
  have hz1 := (abs_le.mp hz).1
  have hz2 := (abs_le.mp hz).2
  have hd : 0 < 1 + x * z := by nlinarith
  have hG : gG x z * (1 + x * z) = 1 - x := by unfold gG; field_simp
  refine ⟨hd, by unfold gG; apply div_pos <;> linarith, ?_, ?_, hG⟩
  · unfold gG; rw [div_le_one hd]; nlinarith
  · have : gG x z - (1 - x) = -(x * z * gG x z) := by nlinarith
    rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos hx0]
    have hg0 : 0 < gG x z := by unfold gG; apply div_pos <;> linarith
    have hg1 : gG x z ≤ 1 := by unfold gG; rw [div_le_one hd]; nlinarith
    rw [abs_of_pos hg0]
    calc x * |z| * gG x z ≤ x * 1 * 1 := by gcongr
      _ = x := by ring

theorem Ap_succ (s : ℕ) (hs : s < d) : Ap d x z s = gG (x s) (z s) * Ap d x z (s + 1) := by
  unfold Ap; rw [Finset.prod_eq_prod_Ico_succ_bot hs]

theorem Bp_succ (s : ℕ) (hs : s < d) : Bp d x s = (1 - x s) * Bp d x (s + 1) := by
  unfold Bp; rw [Finset.prod_eq_prod_Ico_succ_bot hs]

theorem Xs_succ (s : ℕ) (hs : s < d) : Xs d x s = x s / (1 - x s) + Xs d x (s + 1) := by
  unfold Xs; rw [Finset.sum_eq_sum_Ico_succ_bot hs]

theorem Ys_succ (s : ℕ) (hs : s < d) : Ys d x s = 1 / (1 - x s) + Ys d x (s + 1) := by
  unfold Ys; rw [Finset.sum_eq_sum_Ico_succ_bot hs]; ring

theorem Ap_end : Ap d x z d = 1 := by unfold Ap; simp
theorem Bp_end : Bp d x d = 1 := by unfold Bp; simp
theorem Xs_end : Xs d x d = 0 := by unfold Xs; simp
theorem Ys_end : Ys d x d = 1 := by unfold Ys; simp

theorem prod_close_aux (hg : Good d x z) (n : ℕ) : ∀ s, d - s = n →
    0 < Bp d x s ∧ Bp d x s ≤ 1 ∧ |Ap d x z s| ≤ 1 ∧ |Ap d x z s - Bp d x s| ≤ 1 - Bp d x s := by
  induction n with
  | zero =>
    intro s hsn
    have hds : Ico s d = ∅ := Finset.Ico_eq_empty (by omega)
    simp [Ap, Bp, hds]
  | succ n ih =>
    intro s hsn
    have hs : s < d := by omega
    obtain ⟨hB0, hB1, hA1, hAB⟩ := ih (s + 1) (by omega)
    obtain ⟨hx0, hx1, hz⟩ := hg s hs
    obtain ⟨-, hG0, hG1, hGd, -⟩ := gG_facts hx0 hx1 hz
    rw [Ap_succ s hs, Bp_succ s hs]
    refine ⟨by apply mul_pos <;> linarith, by nlinarith, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hG0]; nlinarith [abs_nonneg (Ap d x z (s + 1))]
    · have : gG (x s) (z s) * Ap d x z (s + 1) - (1 - x s) * Bp d x (s + 1) =
          gG (x s) (z s) * (Ap d x z (s + 1) - Bp d x (s + 1)) +
            (gG (x s) (z s) - (1 - x s)) * Bp d x (s + 1) := by ring
      rw [this]
      calc _ ≤ |gG (x s) (z s) * (Ap d x z (s + 1) - Bp d x (s + 1))| +
            |(gG (x s) (z s) - (1 - x s)) * Bp d x (s + 1)| := abs_add_le _ _
        _ = gG (x s) (z s) * |Ap d x z (s + 1) - Bp d x (s + 1)| +
            |gG (x s) (z s) - (1 - x s)| * Bp d x (s + 1) := by
              rw [abs_mul, abs_mul, abs_of_pos hG0, abs_of_pos hB0]
        _ ≤ 1 * (1 - Bp d x (s + 1)) + x s * Bp d x (s + 1) := by gcongr
        _ = 1 - (1 - x s) * Bp d x (s + 1) := by ring

theorem prod_close (s : ℕ) (hg : Good d x z) :
    0 < Bp d x s ∧ Bp d x s ≤ 1 ∧ |Ap d x z s| ≤ 1 ∧ |Ap d x z s - Bp d x s| ≤ 1 - Bp d x s :=
  prod_close_aux hg (d - s) s rfl

theorem Bp_lt_one (hg : Good d x z) (hd : 1 ≤ d) : Bp d x 0 < 1 := by
  rw [Bp_succ 0 (by omega)]
  obtain ⟨hB0, hB1, -⟩ := prod_close (z := z) 1 hg
  obtain ⟨hx0, -⟩ := hg 0 (by omega)
  nlinarith

theorem Tv_abs (hg : Good d x z) : |Tv d x z| ≤ 1 := by
  obtain ⟨hB0, hB1, -, hAB⟩ := prod_close 0 hg
  unfold Tv
  rcases eq_or_lt_of_le hB1 with h | h
  · rw [h]; simp
  · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - Bp d x 0)]
    rw [div_le_one (by linarith)]; exact hAB

theorem samp_abs (hg : Good d x z) (s nz : ℕ) : |samp d x z s nz| ≤ 1 := by
  obtain ⟨hB0, hB1, hA, hAB⟩ := prod_close s hg
  have hT := Tv_abs hg
  unfold samp; split_ifs
  · calc _ = |(Ap d x z s - Bp d x s) + Bp d x s * Tv d x z| := by ring_nf
      _ ≤ |Ap d x z s - Bp d x s| + |Bp d x s * Tv d x z| := abs_add_le _ _
      _ ≤ (1 - Bp d x s) + Bp d x s * 1 := by
          rw [abs_mul, abs_of_pos hB0]; gcongr
      _ = 1 := by ring
  · exact hA

theorem samp_step (hg : Good d x z) (s nz : ℕ) (hs : s < d) :
    x s * (-(z s) * samp d x z s 1) + (1 - x s) * samp d x z (s + 1) nz = samp d x z s nz := by
  obtain ⟨hx0, hx1, hz⟩ := hg s hs
  obtain ⟨hd0, -, -, -, hGe⟩ := gG_facts hx0 hx1 hz
  unfold samp
  simp only [one_ne_zero, if_false]
  rw [Ap_succ s hs, Bp_succ s hs]
  split_ifs <;> linear_combination (-Ap d x z (s + 1)) * hGe

theorem samp_end (s nz : ℕ) (hnz : nz ≠ 0) (hs : d ≤ s) : samp d x z s nz = 1 := by
  unfold samp; rw [if_neg hnz]; unfold Ap; rw [Finset.Ico_eq_empty (by omega)]; simp

theorem samp_restart (hg : Good d x z) (hd : 1 ≤ d) : samp d x z d 0 = samp d x z 0 0 := by
  have hB := Bp_lt_one hg hd
  have hne : 1 - Bp d x 0 ≠ 0 := by linarith
  have hT : Tv d x z * (1 - Bp d x 0) = Ap d x z 0 - Bp d x 0 := by
    unfold Tv; field_simp
  unfold samp; simp only [if_true, Ap_end, Bp_end]
  linarith

theorem Xs_nonneg (hg : Good d x z) (s : ℕ) : 0 ≤ Xs d x s := by
  unfold Xs; apply Finset.sum_nonneg; intro i hi
  obtain ⟨hx0, hx1, -⟩ := hg i (Finset.mem_Ico.mp hi).2
  apply div_nonneg <;> linarith

theorem Ys_nonneg (hg : Good d x z) (s : ℕ) : 1 ≤ Ys d x s := by
  unfold Ys
  have : 0 ≤ ∑ i ∈ Ico s d, 1 / (1 - x i) := by
    apply Finset.sum_nonneg; intro i hi
    obtain ⟨hx0, hx1, -⟩ := hg i (Finset.mem_Ico.mp hi).2
    apply div_nonneg <;> linarith
  linarith

theorem m00_nonneg (hg : Good d x z) : 0 ≤ m00 d x := by
  obtain ⟨-, hB1, -⟩ := prod_close (z := z) 0 hg
  unfold m00; apply div_nonneg (Xs_nonneg hg 0); linarith

theorem it00_nonneg (hg : Good d x z) : 0 ≤ it00 d x := by
  obtain ⟨-, hB1, -⟩ := prod_close (z := z) 0 hg
  unfold it00; apply div_nonneg (by linarith [Ys_nonneg hg 0]); linarith

theorem mm_nonneg (hg : Good d x z) (s nz : ℕ) : 0 ≤ mm d x s nz := by
  obtain ⟨hB0, -⟩ := prod_close (z := z) s hg
  unfold mm; have := Xs_nonneg hg s; have := m00_nonneg hg
  split_ifs <;> nlinarith

theorem itt_ge (hg : Good d x z) (s nz : ℕ) : 1 ≤ itt d x s nz := by
  obtain ⟨hB0, -⟩ := prod_close (z := z) s hg
  unfold itt; have := Ys_nonneg hg s; have := it00_nonneg hg
  split_ifs <;> nlinarith

theorem mm_step (hg : Good d x z) (s nz : ℕ) (hs : s < d) :
    x s * (1 + mm d x s 1) + (1 - x s) * mm d x (s + 1) nz = mm d x s nz := by
  obtain ⟨hx0, hx1, -⟩ := hg s hs
  have h1 : (1 - x s) ≠ 0 := by linarith
  unfold mm; simp only [one_ne_zero, if_false, add_zero]
  rw [Xs_succ s hs, Bp_succ s hs]
  split_ifs
  · field_simp; ring
  · field_simp; ring

theorem itt_step (hg : Good d x z) (s nz : ℕ) (hs : s < d) :
    x s * itt d x s 1 + (1 - x s) * itt d x (s + 1) nz = itt d x s nz - 1 := by
  obtain ⟨hx0, hx1, -⟩ := hg s hs
  have h1 : (1 - x s) ≠ 0 := by linarith
  unfold itt; simp only [one_ne_zero, if_false, add_zero]
  rw [Ys_succ s hs, Bp_succ s hs]
  split_ifs
  · field_simp; ring
  · field_simp; ring

theorem mm_end (nz : ℕ) : mm d x d nz = if nz = 0 then m00 d x else 0 := by
  unfold mm; rw [Xs_end, Bp_end]; split_ifs <;> simp

theorem itt_end (nz : ℕ) : itt d x d nz = 1 + if nz = 0 then it00 d x else 0 := by
  unfold itt; rw [Ys_end, Bp_end]; split_ifs <;> simp

theorem mm_restart (hg : Good d x z) (hd : 1 ≤ d) : mm d x 0 0 = m00 d x := by
  have hB := Bp_lt_one hg hd
  have hne : 1 - Bp d x 0 ≠ 0 := by linarith
  unfold mm m00; simp only [if_true]; field_simp; ring

theorem itt_restart (hg : Good d x z) (hd : 1 ≤ d) : itt d x 0 0 = it00 d x := by
  have hB := Bp_lt_one hg hd
  have hne : 1 - Bp d x 0 ≠ 0 := by linarith
  unfold itt it00; simp only [if_true]; field_simp; ring

end Lemmas

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

section Conv
variable (eta lam : ℚ) (k : ℕ)

theorem cQ_cast {n m : ℕ} (h : n = m) (r : ℕ) (F : Fin n → ℕ) (F' : Fin m → ℕ)
    (hF : ∀ i : Fin n, F i = F' (Fin.cast h i)) :
    RstarQ lam k F = RstarQ lam k F' ∧ c0Q eta lam k r F = c0Q eta lam k r F' ∧
      c1Q eta lam k r F = c1Q eta lam k r F' ∧ PtQ eta lam k r F = PtQ eta lam k r F' ∧
      offspringQ eta lam k r F = offspringQ eta lam k r F' := by
  subst h
  have : F = F' := funext fun i => by simpa using hF i
  subst this
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem prod_fin_range {n : ℕ} {M : Type*} [CommMonoid M] (F : Fin n → M) (G : ℕ → M)
    (h : ∀ i : Fin n, F i = G i) : ∏ i, F i = ∏ i ∈ range n, G i := by
  rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun i _ => h i

theorem sum_fin_range {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin n → M) (G : ℕ → M)
    (h : ∀ i : Fin n, F i = G i) : ∑ i, F i = ∑ i ∈ range n, G i := by
  rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => h i

end Conv

section Tail
variable {d : ℕ} {x z : ℕ → ℝ}

theorem Bp0_eq : Bp d x 0 = ∏ i ∈ range d, (1 - x i) := by
  unfold Bp; rw [Finset.range_eq_Ico]

theorem Ap0_eq (hg : Good d x z) :
    Ap d x z 0 = Bp d x 0 * ∏ i ∈ range d, (1 + x i * z i)⁻¹ := by
  rw [Bp0_eq]; unfold Ap; rw [Finset.range_eq_Ico, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i hi
  unfold gG; rw [div_eq_mul_inv]

theorem pt_samp (hg : Good d x z) (c1 : ℝ) :
    c1 * ((Bp d x 0)⁻¹ - 1) * samp d x z 0 0 = c1 * (∏ i ∈ range d, (1 + x i * z i)⁻¹ - 1) := by
  obtain ⟨hB0, hB1, -⟩ := prod_close (z := z) 0 hg
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Bp, samp, Ap]
  · have hB := Bp_lt_one hg hd
    have hne : 1 - Bp d x 0 ≠ 0 := by linarith
    have h0 : samp d x z 0 0 = Tv d x z := by
      rw [← samp_restart hg hd]; unfold samp; simp [Ap_end, Bp_end]
    rw [h0]; unfold Tv; rw [Ap0_eq hg]
    field_simp

theorem pt_m00 (hg : Good d x z) (c1 : ℝ) :
    c1 * ((Bp d x 0)⁻¹ - 1) * m00 d x = c1 * (Bp d x 0)⁻¹ * Xs d x 0 := by
  obtain ⟨hB0, hB1, -⟩ := prod_close (z := z) 0 hg
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Bp, m00, Xs]
  · have hB := Bp_lt_one hg hd
    have hne : 1 - Bp d x 0 ≠ 0 := by linarith
    unfold m00; field_simp

theorem pt_it00 (hg : Good d x z) (c1 : ℝ) (hc1 : 0 ≤ c1) :
    c1 * ((Bp d x 0)⁻¹ - 1) * it00 d x ≤ c1 * (Bp d x 0)⁻¹ * Ys d x 0 := by
  obtain ⟨hB0, hB1, -⟩ := prod_close (z := z) 0 hg
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Bp, it00, Ys]; exact hc1
  · have hB := Bp_lt_one hg hd
    have hne : 1 - Bp d x 0 ≠ 0 := by linarith
    unfold it00; apply le_of_eq; field_simp

theorem Bp0_ge (hg : Good d x z) : (1 / 2 : ℝ) ^ d ≤ Bp d x 0 := by
  rw [Bp0_eq]
  calc (1 / 2 : ℝ) ^ d = ∏ i ∈ range d, (1 / 2 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun _ _ => by norm_num)
      intro i hi; have := (hg i (Finset.mem_range.mp hi)).2.1; linarith

theorem Ys0_le (hg : Good d x z) : Ys d x 0 ≤ 2 * d + 1 := by
  unfold Ys
  have : ∑ i ∈ Ico 0 d, 1 / (1 - x i) ≤ ∑ i ∈ Ico 0 d, (2 : ℝ) := by
    apply Finset.sum_le_sum; intro i hi
    obtain ⟨hx0, hx1, -⟩ := hg i (Finset.mem_Ico.mp hi).2
    rw [div_le_iff₀ (by linarith)]; linarith
  calc _ ≤ (∑ i ∈ Ico 0 d, (2 : ℝ)) + 1 := by linarith
    _ = 2 * d + 1 := by simp; ring

end Tail

section Node
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance)

noncomputable def Rodds (D : Finset I.vertices) (u : ℕ) : ℝ :=
  if h : u ∈ I.vertices then deletionOdds I.graph (lam : ℝ) D ⟨u, h⟩ else 0

def NodeOK (L : List ℕ) (v own : ℕ) : Prop :=
  ∃ hv : v ∈ I.vertices, (⟨v, hv⟩ : I.vertices) ∉ ctxD I L ∧
    residualDegree I.graph (ctxD I L) ⟨v, hv⟩ ≤ Δ - 1 ∧
    own = unfoldR I.graph lam (kP Δ lam) (hP Δ lam) (ctxD I L) ⟨v, hv⟩

noncomputable def zF (L : List ℕ) (v own : ℕ) : ℝ :=
  zOf (etaQ Δ lam) (kP Δ lam) own (Rodds lam I (ctxD I L) v)

noncomputable def xC (rs : List ℕ) (i : ℕ) : ℝ := (xQ (etaQ Δ lam) (kP Δ lam) (rs.getD i 0) : ℝ)

noncomputable def zC (L : List ℕ) (v : ℕ) (us rs : List ℕ) (i : ℕ) : ℝ :=
  zF Δ lam I (L ++ v :: us.take i) (us.getD i 0) (rs.getD i 0)

noncomputable def usO (L : List ℕ) (v : ℕ) : List ℕ := residO I.oracle Δ L v

noncomputable def rsO (L : List ℕ) (v : ℕ) : List ℕ :=
  (childrenO I.oracle Δ L v).map fun cu => unfoldO I.oracle Δ lam (kP Δ lam) (hP Δ lam) cu.1 cu.2

noncomputable def locO (L : List ℕ) (v own : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  locQ lam.num.toNat lam.den (kP Δ lam) (etaN Δ lam.num.toNat lam.den)
    (etaD Δ lam.num.toNat lam.den) own (scaleS (kP Δ lam) own) (rsO Δ lam I L v)
    ((rsO Δ lam I L v).map (scaleS (kP Δ lam)))

def Qmax : ℕ :=
  lam.den * (2 ^ kP Δ lam + maxR Δ lam) ^ Δ * etaN Δ lam.num.toNat lam.den *
    (2 * maxR Δ lam + 2 ^ kP Δ lam) *
      (etaD Δ lam.num.toNat lam.den * (2 ^ kP Δ lam + maxR Δ lam)) ^ Δ

noncomputable def ItQ : ℝ :=
  ((lam : ℝ) + deltaQ Δ lam) / deltaQ Δ lam * 2 ^ Δ * (2 * Δ + 1)

theorem rsO_length (L : List ℕ) (v : ℕ) : (rsO Δ lam I L v).length = (usO Δ I L v).length := by
  simp [rsO, childrenO, usO]

theorem rsO_getD (L : List ℕ) (v : ℕ) (i : ℕ) (hi : i < (usO Δ I L v).length) :
    (rsO Δ lam I L v).getD i 0 = unfoldO I.oracle Δ lam (kP Δ lam) (hP Δ lam)
      (L ++ v :: (usO Δ I L v).take i) ((usO Δ I L v).getD i 0) := by
  simp [rsO, childrenO, usO, List.getD_eq_getElem?_getD, hi]
  simp [usO] at hi; simp [hi]

end Node

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

def CRange (Δ : ℕ) (lam : ℚ) (r : ℕ) : Prop :=
  (RloQ Δ lam / 2 : ℚ) ≤ (r : ℚ) / 2 ^ kP Δ lam ∧ (r : ℚ) / 2 ^ kP Δ lam ≤ lam

theorem zOf_abs (eta : ℚ) (k r : ℕ) (R : ℝ) (δ : ℚ) (hδ : 0 < δ)
    (h1 : |R - (r : ℝ) / 2 ^ k| ≤ δ) (h2 : δ ≤ etaDQ eta k r) : |zOf eta k r R| ≤ 1 := by
  unfold zOf
  have h2' : (δ : ℝ) ≤ (etaDQ eta k r : ℝ) := by exact_mod_cast h2
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hE : (0 : ℝ) < (etaDQ eta k r : ℝ) := by linarith
  rw [abs_div, abs_of_pos hE, div_le_one hE]
  linarith

theorem RstarQ_nonneg (lam : ℚ) (hl : 0 ≤ lam) (k : ℕ) {n : ℕ} (F : Fin n → ℕ) :
    0 ≤ RstarQ lam k F := by
  unfold RstarQ; apply mul_nonneg hl; apply Finset.prod_nonneg; intro i _; positivity

theorem list_prod_le_pow (l : List ℕ) (B : ℕ) (h : ∀ a ∈ l, a ≤ B) : l.prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    rw [mul_comm]
    exact Nat.mul_le_mul (ih fun b hb => h b (by simp [hb])) (h a (by simp))

theorem pow_mono_len {B n m : ℕ} (hB : 1 ≤ B) (h : n ≤ m) : B ^ n ≤ B ^ m :=
  Nat.pow_le_pow_right hB h

section Facts
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance)

theorem locQ_Q_le (hs : Standing Δ lam) (own : ℕ) (rs : List ℕ) (hown : own ≤ maxR Δ lam)
    (hrs : ∀ r ∈ rs, r ≤ maxR Δ lam) (hd : rs.length ≤ Δ) :
    (locQ lam.num.toNat lam.den (kP Δ lam) (etaN Δ lam.num.toNat lam.den)
      (etaD Δ lam.num.toNat lam.den) own (scaleS (kP Δ lam) own) rs
        (rs.map (scaleS (kP Δ lam)))).2.2.2 ≤ Qmax Δ lam := by
  set K := 2 ^ kP Δ lam
  set M := maxR Δ lam
  set EN := etaN Δ lam.num.toNat lam.den
  set ED := etaD Δ lam.num.toNat lam.den
  have hK : 1 ≤ K := Nat.one_le_two_pow
  have hP1 : (rs.map (K + ·)).prod ≤ (K + M) ^ Δ := by
    refine (list_prod_le_pow _ (K + M) ?_).trans ?_
    · intro a ha; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha; have := hrs r hr; omega
    · simp only [List.length_map]; exact pow_mono_len (by omega) hd
  have hS0 : scaleS (kP Δ lam) own ≤ 2 * M + K := by
    have := (mc_scale_facts (kP Δ lam) own).2.1; omega
  have hPm : (List.zipWith (fun r S => ED * (K + r) - EN * S) rs (rs.map (scaleS (kP Δ lam)))).prod
      ≤ (ED * (K + M)) ^ Δ := by
    refine (list_prod_le_pow _ (ED * (K + M)) ?_).trans ?_
    · intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      simp only [List.getElem_zipWith, List.getElem_map]
      have hi' : i < rs.length := by simp at hi; omega
      have := hrs _ (List.getElem_mem hi')
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
    · apply pow_mono_len
      · have := (etaND_pos Δ lam hs).2; nlinarith
      · simp; omega
  unfold locQ Qmax
  simp only
  calc lam.den * (rs.map (K + ·)).prod * EN * scaleS (kP Δ lam) own *
        (List.zipWith (fun r S => ED * (K + r) - EN * S) rs (rs.map (scaleS (kP Δ lam)))).prod
      ≤ lam.den * (K + M) ^ Δ * EN * (2 * M + K) * (ED * (K + M)) ^ Δ := by gcongr
    _ = _ := rfl

end Facts

section NodeFacts
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance)

theorem node_struct (hs : Standing Δ lam) (hI : ValidInput I Δ) (L : List ℕ) (v own : ℕ)
    (hN : NodeOK Δ lam I L v own) :
    ∃ (hv : v ∈ I.vertices),
      let vv : I.vertices := ⟨v, hv⟩
      let ON := orderedNeighbors I.graph (ctxD I L) vv
      usO Δ I L v = ON.map Subtype.val ∧ ON.length ≤ Δ - 1 ∧
      (rsO Δ lam I L v).length = ON.length ∧
      (∀ i (hi : i < ON.length), (usO Δ I L v).getD i 0 = ON[i].val ∧
        ctxD I (L ++ v :: (usO Δ I L v).take i) = childDeleted I.graph (ctxD I L) vv ⟨i, hi⟩ ∧
        (rsO Δ lam I L v).getD i 0 = unfoldR I.graph lam (kP Δ lam) (hP Δ lam)
          (childDeleted I.graph (ctxD I L) vv ⟨i, hi⟩) ON[i]) := by
  obtain ⟨hv, hvD, hdeg, hown⟩ := hN
  have hG : MaxDegreeLE I.graph Δ := hI.1
  refine ⟨hv, ?_⟩
  intro vv ON
  have hus : usO Δ I L v = ON.map Subtype.val := residO_eq I Δ hG L vv
  have hlen : (usO Δ I L v).length = ON.length := by rw [hus, List.length_map]
  refine ⟨hus, ?_, by rw [rsO_length, hlen], ?_⟩
  · rw [MBAux.length_eq]; exact hdeg
  · intro i hi
    have hgi : (usO Δ I L v).getD i 0 = ON[i].val := by
      rw [hus]; simp [List.getD_eq_getElem?_getD, hi]
    have hctx : ctxD I (L ++ v :: (usO Δ I L v).take i) =
        childDeleted I.graph (ctxD I L) vv ⟨i, hi⟩ := ctxD_child I Δ hG L vv i hi
    refine ⟨hgi, hctx, ?_⟩
    rw [rsO_getD Δ lam I L v i (by omega), hgi]
    rw [unfoldO_eq I Δ hG lam (kP Δ lam) (hP Δ lam) _ ON[i], hctx]

theorem Rodds_val (D : Finset I.vertices) (u : I.vertices) :
    Rodds lam I D u.val = deletionOdds I.graph (lam : ℝ) D u := by
  simp [Rodds, u.prop]

theorem node_facts (hs : Standing Δ lam) (hI : ValidInput I Δ) (L : List ℕ) (v own : ℕ)
    (hN : NodeOK Δ lam I L v own) :
    (rsO Δ lam I L v).length = (usO Δ I L v).length ∧ (usO Δ I L v).length ≤ Δ - 1 ∧
    own ≤ maxR Δ lam ∧ CRange Δ lam own ∧
    Good (usO Δ I L v).length (xC Δ lam (rsO Δ lam I L v))
      (zC Δ lam I L v (usO Δ I L v) (rsO Δ lam I L v)) ∧
    |zF Δ lam I L v own| ≤ 1 ∧
    0 < (locO Δ lam I L v own).2.2.2 ∧
    (locO Δ lam I L v own).2.1 ≤ (locO Δ lam I L v own).2.2.1 ∧
    (locO Δ lam I L v own).2.2.1 ≤ (locO Δ lam I L v own).2.2.2 ∧
    (locO Δ lam I L v own).1 ≤ 1 ∧ (locO Δ lam I L v own).2.2.2 ≤ Qmax Δ lam ∧
    ((locO Δ lam I L v own).2.1 : ℝ) / (locO Δ lam I L v own).2.2.2 *
        (if (locO Δ lam I L v own).1 = 1 then 1 else -1) +
      (((locO Δ lam I L v own).2.2.1 - (locO Δ lam I L v own).2.1 : ℕ) : ℝ) /
          (locO Δ lam I L v own).2.2.2 *
        samp (usO Δ I L v).length (xC Δ lam (rsO Δ lam I L v))
          (zC Δ lam I L v (usO Δ I L v) (rsO Δ lam I L v)) 0 0 = zF Δ lam I L v own ∧
    ((locO Δ lam I L v own).2.1 < (locO Δ lam I L v own).2.2.1 → 1 ≤ (usO Δ I L v).length) ∧
    (((locO Δ lam I L v own).2.2.1 - (locO Δ lam I L v own).2.1 : ℕ) : ℝ) /
        (locO Δ lam I L v own).2.2.2 * m00 (usO Δ I L v).length (xC Δ lam (rsO Δ lam I L v)) ≤
      1 - (gQ Δ lam : ℝ) / 2 ∧
    (((locO Δ lam I L v own).2.2.1 - (locO Δ lam I L v own).2.1 : ℕ) : ℝ) /
        (locO Δ lam I L v own).2.2.2 * it00 (usO Δ I L v).length (xC Δ lam (rsO Δ lam I L v)) ≤
      ItQ Δ lam ∧
    ∀ i < (usO Δ I L v).length,
      NodeOK Δ lam I (L ++ v :: (usO Δ I L v).take i) ((usO Δ I L v).getD i 0)
        ((rsO Δ lam I L v).getD i 0) ∧
      CRange Δ lam ((rsO Δ lam I L v).getD i 0) ∧ (rsO Δ lam I L v).getD i 0 ≤ maxR Δ lam := by
  obtain ⟨hv, hus, hON, hrsl, hch⟩ := node_struct Δ lam I hs hI L v own hN
  obtain ⟨hv', hvD, hdeg, hown⟩ := hN
  have hG : MaxDegreeLE I.graph Δ := hI.1
  set vv : I.vertices := ⟨v, hv⟩ with hvv
  set D := ctxD I L with hD
  set ON := orderedNeighbors I.graph D vv with hONdef
  set k := kP Δ lam with hk
  set η := etaQ Δ lam with hη
  set us := usO Δ I L v with hus_def
  set rs := rsO Δ lam I L v with hrs_def
  set d := us.length with hd_def
  have hlen : d = ON.length := by rw [hd_def, hus, List.length_map]
  have hrsl' : rs.length = d := by rw [hrsl, hlen]

  obtain ⟨hg0, hg1, hR0, hR1, he0, hδ0, -, -, -⟩ := params_facts Δ lam hs
  have hl0 : (0 : ℚ) < lam := hs.2.1

  have hcf := center_facts Δ lam hs I.graph hG D vv hvD hdeg
  dsimp only at hcf
  obtain ⟨hr0, hrsR, hstar, hRv⟩ := hcf
  have hown' : own = unfoldR I.graph lam k (hP Δ lam) D vv := hown
  rw [← hown'] at hr0 hstar hRv
  obtain ⟨hS0, hδE0, hE0le, -, -⟩ := center_scale Δ lam hs own hr0

  set rsF : Fin ON.length → ℕ := fun i =>
    unfoldR I.graph lam k (hP Δ lam) (childDeleted I.graph D vv i) ON[i.val] with hrsF_def
  have hrsF : ∀ i : Fin ON.length, rsF i = rs.getD i 0 := fun i => ((hch i i.2).2.2).symm

  have hchild : ∀ i (hi : i < ON.length),
      zC Δ lam I L v us rs i = zOf η k (rsF ⟨i, hi⟩)
        (deletionOdds I.graph lam (childDeleted I.graph D vv ⟨i, hi⟩) ON[i]) ∧
      xC Δ lam rs i = (xQ η k (rsF ⟨i, hi⟩) : ℝ) ∧
      0 < xQ η k (rsF ⟨i, hi⟩) ∧ xQ η k (rsF ⟨i, hi⟩) ≤ 1 / 2 ∧
      |zOf η k (rsF ⟨i, hi⟩)
        (deletionOdds I.graph lam (childDeleted I.graph D vv ⟨i, hi⟩) ON[i])| ≤ 1 ∧
      0 < scaleS k (rsF ⟨i, hi⟩) := by
    intro i hi
    obtain ⟨hgi, hctx, hrsi⟩ := hch i hi
    have hnot := MBAux.child_not_mem I.graph D vv ⟨i, hi⟩
    have hcdeg := (exact_recursion I.graph lam hs.1 hs.2.1 hs.2.2 hG D vv hvD).2 ⟨i, hi⟩
    have hcf' := center_facts Δ lam hs I.graph hG _ _ hnot hcdeg
    dsimp only at hcf'
    obtain ⟨hrc, -, -, hRc⟩ := hcf'
    obtain ⟨hSc, hδc, -, hxc0, hxc1⟩ := center_scale Δ lam hs _ hrc
    refine ⟨?_, ?_, hxc0, hxc1, zOf_abs η k _ _ (deltaQ Δ lam) hδ0 hRc hδc, hSc⟩
    · unfold zC zF
      rw [hgi, hctx, Rodds_val, ← hrsF ⟨i, hi⟩]
    · unfold xC; rw [← hrsF ⟨i, hi⟩]

  have hownM : own ≤ maxR Δ lam := by
    have h1 := unfoldO_le I.oracle Δ lam k (hP Δ lam) L vv.val
    rw [unfoldO_eq I Δ hG lam k (hP Δ lam) L vv] at h1
    rw [hown']; exact h1
  have hrsC : ∀ i, i < d → CRange Δ lam (rs.getD i 0) ∧ rs.getD i 0 ≤ maxR Δ lam := by
    intro i hi
    have hi' : i < ON.length := by omega
    refine ⟨?_, ?_⟩
    · rw [← hrsF ⟨i, hi'⟩]; exact hrsR ⟨i, hi'⟩
    · rw [rsO_getD Δ lam I L v i hi]; exact unfoldO_le _ _ _ _ _ _ _
  have hGood : Good d (xC Δ lam rs) (zC Δ lam I L v us rs) := by
    intro i hi
    have hi' : i < ON.length := by omega
    obtain ⟨hz, hx, hx0, hx1, hza, -⟩ := hchild i hi'
    rw [hx, hz]
    refine ⟨by exact_mod_cast hx0, ?_, hza⟩
    have : ((xQ η k (rsF ⟨i, hi'⟩) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hx1
    simpa using this
  have hzF : zF Δ lam I L v own = zOf η k own (deletionOdds I.graph lam D vv) := by
    unfold zF; exact congrArg (zOf (etaQ Δ lam) (kP Δ lam) own) (Rodds_val lam I D vv)
  have hzFabs : |zF Δ lam I L v own| ≤ 1 := by
    rw [hzF]; exact zOf_abs η k own _ (deltaQ Δ lam) hδ0 hRv hδE0

  have hrsList : ∀ r ∈ rs, CRange Δ lam r := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    have := (hrsC j (by omega)).1
    simpa [List.getD_eq_getElem?_getD, hj] using this
  have hcast := cQ_cast η lam k (hrsl'.trans hlen) own (fun i : Fin rs.length => rs[i]) rsF
    (by
      intro i
      rw [hrsF]
      simp [List.getD_eq_getElem?_getD])
  have hstar' : |RstarQ lam k (fun i : Fin rs.length => rs[i]) - (own : ℚ) / 2 ^ k| ≤
      deltaQ Δ lam := by rw [hcast.1]; exact hstar
  have hq := locQ_facts Δ lam hs own rs (by omega) hr0 hrsList hstar'
  dsimp only at hq
  set q := locO Δ lam I L v own with hq_def
  obtain ⟨hQ0, hT12, hT2Q, hsg, hT1eq, hPteq, hsgiff⟩ := hq
  have hQ0' : 0 < q.2.2.2 := hQ0
  have hT12' : q.2.1 ≤ q.2.2.1 := hT12
  have hT2Q' : q.2.2.1 ≤ q.2.2.2 := hT2Q
  have hsg' : q.1 ≤ 1 := hsg
  have hc0Q : ((q.2.1 : ℚ) / q.2.2.2) = |c0Q η lam k own rsF| := by
    rw [← hcast.2.1]; exact hT1eq
  have hPtQ : (((q.2.2.1 - q.2.1 : ℕ) : ℚ) / q.2.2.2) = PtQ η lam k own rsF := by
    rw [← hcast.2.2.2.1]; exact hPteq
  have hsgQ : q.1 = 1 ↔ 0 ≤ c0Q η lam k own rsF := by rw [← hcast.2.1]; exact hsgiff
  have hQmax : q.2.2.2 ≤ Qmax Δ lam :=
    locQ_Q_le Δ lam hs own rs hownM (fun r hr => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      have := (hrsC j (by omega)).2
      simpa [List.getD_eq_getElem?_getD, hj] using this) (by omega)

  have hc0R : (q.2.1 : ℝ) / q.2.2.2 * (if q.1 = 1 then 1 else -1) =
      ((c0Q η lam k own rsF : ℚ) : ℝ) := by
    have h1 : ((q.2.1 : ℝ) / q.2.2.2) = ((|c0Q η lam k own rsF| : ℚ) : ℝ) := by
      rw [← hc0Q]; simp only [Rat.cast_div, Rat.cast_natCast]
    rw [h1]
    split_ifs with h
    · rw [abs_of_nonneg (hsgQ.1 h)]; ring
    · have hneg : c0Q η lam k own rsF < 0 := lt_of_not_ge (fun h' => h (hsgQ.2 h'))
      rw [abs_of_neg hneg]; push_cast; ring
  have hBinv : (Bp d (xC Δ lam rs) 0)⁻¹ =
      ∏ i : Fin ON.length, ((1 : ℝ) - (xQ η k (rsF i) : ℝ))⁻¹ := by
    rw [Bp0_eq, ← Finset.prod_inv_distrib, hlen]; symm
    exact prod_fin_range _ (fun i => (1 - xC Δ lam rs i)⁻¹)
      (fun i => by rw [(hchild i i.2).2.1])
  have hPtR : ((PtQ η lam k own rsF : ℚ) : ℝ) =
      ((c1Q η lam k own rsF : ℚ) : ℝ) * ((Bp d (xC Δ lam rs) 0)⁻¹ - 1) := by
    rw [hBinv]
    simp only [PtQ, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_prod, Rat.cast_inv]
  have hPtR' : ((q.2.2.1 - q.2.1 : ℕ) : ℝ) / q.2.2.2 =
      ((c1Q η lam k own rsF : ℚ) : ℝ) * ((Bp d (xC Δ lam rs) 0)⁻¹ - 1) := by
    rw [← hPtR, ← hPtQ]; simp only [Rat.cast_div, Rat.cast_natCast]
  have hrsS : ∀ i, 0 < scaleS k (rsF i) := fun i => (hchild i i.2).2.2.2.2.2
  have hprodZ : ∏ i : Fin ON.length, (1 + (xQ η k (rsF i) : ℝ) * zOf η k (rsF i)
      (deletionOdds I.graph lam (childDeleted I.graph D vv i) ON[i.val]))⁻¹ =
      ∏ i ∈ range d, (1 + xC Δ lam rs i * zC Δ lam I L v us rs i)⁻¹ := by
    rw [hlen]
    exact prod_fin_range _ _ (fun i => by rw [(hchild i i.2).1, (hchild i i.2).2.1])
  have hId : (q.2.1 : ℝ) / q.2.2.2 * (if q.1 = 1 then 1 else -1) +
      ((q.2.2.1 - q.2.1 : ℕ) : ℝ) / q.2.2.2 * samp d (xC Δ lam rs) (zC Δ lam I L v us rs) 0 0 =
      zF Δ lam I L v own := by
    rw [hc0R, hPtR', pt_samp hGood, hzF,
      z_identity Δ lam hs I.graph hG D vv hvD η he0 k own hS0 rsF hrsS, hprodZ]
  have hd1 : q.2.1 < q.2.2.1 → 1 ≤ d := by
    intro hlt
    by_contra h0
    have hd0 : d = 0 := by omega
    have hB1 : Bp d (xC Δ lam rs) 0 = 1 := by rw [hd0]; simp [Bp]
    have hz : ((q.2.2.1 - q.2.1 : ℕ) : ℝ) / q.2.2.2 = 0 := by rw [hPtR', hB1]; simp
    have hQpos : (0 : ℝ) < q.2.2.2 := by exact_mod_cast hQ0'
    rw [div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have : q.2.2.1 - q.2.1 = 0 := by exact_mod_cast hz
      omega
    · linarith

  have hXs : Xs d (xC Δ lam rs) 0 =
      ∑ i : Fin ON.length, ((xQ η k (rsF i) : ℝ) / (1 - (xQ η k (rsF i) : ℝ))) := by
    unfold Xs; rw [← Finset.range_eq_Ico, hlen]; symm
    exact sum_fin_range _ (fun i => xC Δ lam rs i / (1 - xC Δ lam rs i))
      (fun i => by rw [(hchild i i.2).2.1])
  have hoffR : ((offspringQ η lam k own rsF : ℚ) : ℝ) =
      ((c1Q η lam k own rsF : ℚ) : ℝ) * (Bp d (xC Δ lam rs) 0)⁻¹ * Xs d (xC Δ lam rs) 0 := by
    rw [hBinv, hXs]
    simp only [offspringQ, Rat.cast_mul, Rat.cast_sum, Rat.cast_prod, Rat.cast_div,
      Rat.cast_sub, Rat.cast_one, Rat.cast_inv]
  have hbud := local_budget Δ lam hs ON.length hON own rsF hr0 hrsR hstar
  have hm : ((q.2.2.1 - q.2.1 : ℕ) : ℝ) / q.2.2.2 * m00 d (xC Δ lam rs) ≤
      1 - (gQ Δ lam : ℝ) / 2 := by
    rw [hPtR', pt_m00 hGood, ← hoffR]
    have := hbud.2.2
    exact_mod_cast this

  have hc1nn : 0 ≤ c1Q η lam k own rsF := by
    unfold c1Q; exact div_nonneg (RstarQ_nonneg lam hl0.le k rsF) (by linarith)
  have hc1le : c1Q η lam k own rsF ≤ (lam + deltaQ Δ lam) / deltaQ Δ lam := by
    have hRs : RstarQ lam k rsF ≤ lam + deltaQ Δ lam := by
      have := (abs_le.mp hstar).2; linarith [hr0.2]
    have hRs0 : 0 ≤ RstarQ lam k rsF := RstarQ_nonneg lam hl0.le k rsF
    unfold c1Q
    exact div_le_div₀ (by linarith) hRs hδ0 hδE0
  have hit : ((q.2.2.1 - q.2.1 : ℕ) : ℝ) / q.2.2.2 * it00 d (xC Δ lam rs) ≤ ItQ Δ lam := by
    rw [hPtR']
    have hc1R : (0 : ℝ) ≤ ((c1Q η lam k own rsF : ℚ) : ℝ) := by exact_mod_cast hc1nn
    have hc1R' : ((c1Q η lam k own rsF : ℚ) : ℝ) ≤
        ((lam : ℝ) + (deltaQ Δ lam : ℝ)) / (deltaQ Δ lam : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hc1le; push_cast at this; exact this
    obtain ⟨hB0, -, -⟩ := prod_close (z := zC Δ lam I L v us rs) 0 hGood
    have hBi : (Bp d (xC Δ lam rs) 0)⁻¹ ≤ 2 ^ Δ := by
      have h1 := Bp0_ge hGood
      calc (Bp d (xC Δ lam rs) 0)⁻¹ ≤ ((1 / 2 : ℝ) ^ d)⁻¹ := inv_anti₀ (by positivity) h1
        _ = 2 ^ d := by rw [one_div, inv_pow, inv_inv]
        _ ≤ 2 ^ Δ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hYs' : Ys d (xC Δ lam rs) 0 ≤ 2 * Δ + 1 := by
      have h1 := Ys0_le hGood
      have : (d : ℝ) ≤ Δ := by exact_mod_cast (show d ≤ Δ by omega)
      linarith
    have hYs0 : 0 ≤ Ys d (xC Δ lam rs) 0 := le_trans zero_le_one (Ys_nonneg hGood 0)
    have hl0R : (0 : ℝ) < lam := by exact_mod_cast hl0
    have hδR : (0 : ℝ) < deltaQ Δ lam := by exact_mod_cast hδ0
    have hC0 : (0 : ℝ) ≤ ((lam : ℝ) + (deltaQ Δ lam : ℝ)) / (deltaQ Δ lam : ℝ) :=
      div_nonneg (by linarith) hδR.le
    calc _ ≤ ((c1Q η lam k own rsF : ℚ) : ℝ) * (Bp d (xC Δ lam rs) 0)⁻¹ *
          Ys d (xC Δ lam rs) 0 := pt_it00 hGood _ hc1R
      _ ≤ (((lam : ℝ) + (deltaQ Δ lam : ℝ)) / (deltaQ Δ lam : ℝ)) * 2 ^ Δ * (2 * Δ + 1) :=
          mul_le_mul (mul_le_mul hc1R' hBi (inv_nonneg.mpr hB0.le) hC0) hYs' hYs0
            (by positivity)
      _ = ItQ Δ lam := by unfold ItQ; rfl

  have hkids : ∀ i < d,
      NodeOK Δ lam I (L ++ v :: us.take i) (us.getD i 0) (rs.getD i 0) ∧
      CRange Δ lam (rs.getD i 0) ∧ rs.getD i 0 ≤ maxR Δ lam := by
    intro i hi
    have hi' : i < ON.length := by omega
    obtain ⟨hgi, hctx, hrsi⟩ := hch i hi'
    have hmem : us.getD i 0 ∈ I.vertices := by rw [hgi]; exact ON[i].2
    have hsub : (⟨us.getD i 0, hmem⟩ : I.vertices) = ON[i] := Subtype.ext hgi
    refine ⟨⟨hmem, ?_, ?_, ?_⟩, (hrsC i hi).1, (hrsC i hi).2⟩
    · rw [hsub, hctx]; exact MBAux.child_not_mem I.graph D vv ⟨i, hi'⟩
    · rw [hsub, hctx]
      exact (exact_recursion I.graph lam hs.1 hs.2.1 hs.2.2 hG D vv hvD).2 ⟨i, hi'⟩
    · rw [hsub, hctx, hrsi]
  exact ⟨hrsl', by omega, hownM, hr0, hGood, hzFabs, hQ0', hT12', hT2Q', hsg', hQmax, hId, hd1,
    hm, hit, hkids⟩

end NodeFacts

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local

def fSeq : List Instr → Stmt
  | [] => .skip
  | i :: l => .seq (.ins i) (fSeq l)

section Generic
variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

theorem fSeq_dexec (l : List Instr) (hl : ∀ i ∈ l, ∀ d, i ≠ .flip d) (c : Config) :
    DExec O ξ (fSeq l) c (l.foldl (exec O (fun _ => false) ξ) c) := by
  induction l generalizing c with
  | nil => exact DExec.skip c
  | cons i l ih =>
    exact DExec.seq _ _ _ _ _ (DExec.ins i c (hl i (by simp)))
      (ih (fun j hj => hl j (by simp [hj])) _)

theorem fSeq_wf (l : List Instr) (hl : ∀ i ∈ l, instrPlain i = true) : (fSeq l).WF = true := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [fSeq, Stmt.WF, Bool.and_eq_true]
    exact ⟨hl i (by simp), ih (fun j hj => hl j (by simp [hj]))⟩

theorem call_le {s t : Stmt} {c : Config} {P : Config → Prop} {bs outs : List ℕ} {lo out : ℕ}
    (hout : out ∈ outs) {p1 p0 : ENNReal}
    (hall : ∀ n, AllDone P (sem O ξ s n c))
    (hlaw : ∀ F, Insens bs outs lo F → Ep O ξ s F c ≤ p1 * F (setN c out 1) + p0 * F (setN c out 0))
    {f : Config → ENNReal} {A1 A0 : ENNReal}
    (hleaf : ∀ c', P c' → Ep O ξ t f c' ≤ if c'.N out = 1 then A1 else A0) :
    Ep O ξ (.seq s t) f c ≤ p1 * A1 + p0 * A0 := by
  rw [Ep_seq]
  calc Ep O ξ s (fun c' => Ep O ξ t f c') c
      ≤ Ep O ξ s (fun c' => if c'.N out = 1 then A1 else A0) c := Ep_mono_all s c hall hleaf
    _ ≤ p1 * (if (setN c out 1).N out = 1 then A1 else A0) +
          p0 * (if (setN c out 0).N out = 1 then A1 else A0) := by
        apply hlaw
        intro c₁ c₂ h
        simp only [h.1 out (Or.inr hout)]
    _ = p1 * A1 + p0 * A0 := by simp [setN]

theorem E_split (S : Stmt) (n : ℕ) (c : Config) (acc : Config → ℕ) (H : Config → ENNReal) :
    E O ξ S n (fun y => (acc y : ENNReal) + H y) (fun y => (acc y : ENNReal)) c ≤
      E O ξ S n (fun y => (acc y : ENNReal)) (fun y => (acc y : ENNReal)) c + Ep O ξ S H c := by
  have h1 := E_add (O := O) (ξ := ξ) S n (fun y => (acc y : ENNReal)) H
    (fun y => (acc y : ENNReal)) (fun _ => 0) c
  simp only [add_zero] at h1
  rw [h1]
  gcongr
  exact le_iSup (fun m => E O ξ S m H 0 c) n

theorem E_acc_ge (S : Stmt) (n : ℕ) (c : Config) (acc : Config → ℕ)
    (hacc : acc = Config.word ∨ acc = Config.bit) (f g : Config → ENNReal)
    (hf : ∀ x, (acc x : ENNReal) ≤ f x) (hg : ∀ x, (acc x : ENNReal) ≤ g x) :
    (acc c : ENNReal) ≤ E O ξ S n f g c := by
  rcases hacc with rfl | rfl
  · exact (E_word_ge S n c).trans (E_mono S n hf hg c)
  · exact (E_bit_ge S n c).trans (E_mono S n hf hg c)

end Generic

theorem lc_mul (a b d : ℝ) (ha : 0 ≤ a) (x y : ENNReal) :
    ENNReal.ofReal a * (ENNReal.ofReal b * x + ENNReal.ofReal d * y) =
      ENNReal.ofReal (a * b) * x + ENNReal.ofReal (a * d) * y := by
  rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul ha]

theorem lc_add (a b d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (x y : ENNReal) :
    (ENNReal.ofReal a * x + ENNReal.ofReal b * y) + (ENNReal.ofReal d * x + ENNReal.ofReal e * y) =
      ENNReal.ofReal (a + d) * x + ENNReal.ofReal (b + e) * y := by
  rw [ENNReal.ofReal_add ha hd, ENNReal.ofReal_add hb he, add_mul, add_mul]
  ring

theorem div_ofReal (p q : ℕ) (hq : 0 < q) :
    (p : ENNReal) / (q : ENNReal) = ENNReal.ofReal ((p : ℝ) / q) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hq)]
  simp

theorem sub_div_ofReal (p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) :
    ((q - p : ℕ) : ENNReal) / (q : ENNReal) = ENNReal.ofReal (1 - (p : ℝ) / q) := by
  rw [div_ofReal _ _ hq]
  congr 1
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Nat.cast_sub hpq]; field_simp

theorem mix_val (w a b : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (F1 F0 : ENNReal) :
    ENNReal.ofReal w * (ENNReal.ofReal a * F1 + ENNReal.ofReal (1 - a) * F0) +
      ENNReal.ofReal (1 - w) * (ENNReal.ofReal b * F1 + ENNReal.ofReal (1 - b) * F0) =
    ENNReal.ofReal (w * a + (1 - w) * b) * F1 +
      ENNReal.ofReal (1 - (w * a + (1 - w) * b)) * F0 := by
  rw [lc_mul _ _ _ hw0, lc_mul _ _ _ (by linarith),
    lc_add _ _ _ _ (by positivity) (mul_nonneg hw0 (by linarith)) (mul_nonneg (by linarith) hb0)
      (mul_nonneg (by linarith) (by linarith))]
  congr 3; ring

def gl : Instr → Bool
  | .nconst .. => true
  | .ncopy .. => true
  | .add .. => true
  | .sub .. => true
  | .mul .. => true
  | .nload .. => true
  | .nstore .. => true
  | .n2a .. => true
  | .lload .. => true
  | .lstore .. => true
  | _ => false

def wN : Instr → List ℕ
  | .nconst d _ => [d]
  | .ncopy d _ => [d]
  | .add d _ _ => [d]
  | .sub d _ _ => [d]
  | .mul d _ _ => [d]
  | .nload d _ => [d]
  | _ => []

def wL : Instr → List ℕ
  | .lload d _ => [d]
  | _ => []

def wA : Instr → List ℕ
  | .n2a d _ => [d]
  | _ => []

def wNm : Instr → Bool
  | .nstore .. => true
  | _ => false

def wLm : Instr → Bool
  | .lstore .. => true
  | _ => false

section GlueLemmas
variable {O : Oracle} {ω : ℕ → Bool} {ξ : ℕ → ℕ → Bool}

theorem exec_frame (i : Instr) (hg : gl i = true) (c : Config) :
    (∀ r, r ∉ wN i → (exec O ω ξ c i).N r = c.N r) ∧
    (∀ r, r ∉ wL i → (exec O ω ξ c i).L r = c.L r) ∧
    (∀ r, r ∉ wA i → (exec O ω ξ c i).A r = c.A r) ∧
    (exec O ω ξ c i).result = c.result ∧ (exec O ω ξ c i).Am = c.Am ∧
    (wLm i = false → (exec O ω ξ c i).Lm = c.Lm) ∧
    (wNm i = false → (exec O ω ξ c i).Nm = c.Nm) := by
  cases i <;> simp_all [gl, wN, wL, wA, wNm, wLm, exec, Config.next, Config.charge,
    Function.update_apply]

theorem fold_frame (l : List Instr) (hg : ∀ i ∈ l, gl i = true) (c : Config) :
    (∀ r, (∀ i ∈ l, r ∉ wN i) → (l.foldl (exec O ω ξ) c).N r = c.N r) ∧
    (∀ r, (∀ i ∈ l, r ∉ wL i) → (l.foldl (exec O ω ξ) c).L r = c.L r) ∧
    (∀ r, (∀ i ∈ l, r ∉ wA i) → (l.foldl (exec O ω ξ) c).A r = c.A r) ∧
    (l.foldl (exec O ω ξ) c).result = c.result ∧ (l.foldl (exec O ω ξ) c).Am = c.Am ∧
    ((∀ i ∈ l, wLm i = false) → (l.foldl (exec O ω ξ) c).Lm = c.Lm) ∧
    ((∀ i ∈ l, wNm i = false) → (l.foldl (exec O ω ξ) c).Nm = c.Nm) := by
  induction l generalizing c with
  | nil => simp
  | cons i l ih =>
    have h1 := exec_frame (O := O) (ω := ω) (ξ := ξ) i (hg i (by simp)) c
    have h2 := ih (fun j hj => hg j (by simp [hj])) (exec O ω ξ c i)
    simp only [List.foldl_cons]
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, fun hm => ?_, fun hm => ?_⟩
    · rw [h2.1 r (fun j hj => hr j (by simp [hj])), h1.1 r (hr i (by simp))]
    · rw [h2.2.1 r (fun j hj => hr j (by simp [hj])), h1.2.1 r (hr i (by simp))]
    · rw [h2.2.2.1 r (fun j hj => hr j (by simp [hj])), h1.2.2.1 r (hr i (by simp))]
    · rw [h2.2.2.2.1, h1.2.2.2.1]
    · rw [h2.2.2.2.2.1, h1.2.2.2.2.1]
    · rw [h2.2.2.2.2.2.1 (fun j hj => hm j (by simp [hj])), h1.2.2.2.2.2.1 (hm i (by simp))]
    · rw [h2.2.2.2.2.2.2 (fun j hj => hm j (by simp [hj])), h1.2.2.2.2.2.2 (hm i (by simp))]

def OpsLe (V lb : ℕ) (c : Config) : Instr → Prop
  | .nconst _ v => v ≤ V
  | .ncopy _ s => c.N s ≤ V
  | .add _ x y => c.N x + c.N y ≤ V
  | .sub _ x y => c.N x ≤ V ∧ c.N y ≤ V
  | .mul _ x y => c.N x ≤ V ∧ c.N y ≤ V
  | .nload _ a => c.A a ≤ V ∧ c.Nm (c.A a) ≤ V
  | .nstore a s => c.A a ≤ V ∧ c.N s ≤ V
  | .n2a _ s => c.N s ≤ V
  | .lload _ a => c.A a ≤ V ∧ Nat.size (c.Lm (c.A a)) ≤ lb
  | .lstore a s => c.A a ≤ V ∧ Nat.size (c.L s) ≤ lb
  | _ => False

def Ch (V : ℕ) : ℕ := 1 + 3 * (Nat.size V + 1) ^ 2

theorem exec_cost (V lb : ℕ) (c : Config) (i : Instr) (h : OpsLe V lb c i) :
    (exec O ω ξ c i).word ≤ c.word + Ch V ∧ (exec O ω ξ c i).bit ≤ c.bit + (Ch V + lb) := by
  have hB : ∀ x, x ≤ V → Nat.size x ≤ Nat.size V := fun x hx => Nat.size_le_size hx
  have hsq : Nat.size V + 1 ≤ (Nat.size V + 1) ^ 2 := by nlinarith
  match i, h with
  | .lload d a, ⟨h1, h2⟩ =>
    have := hB _ h1
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .lstore a s', ⟨h1, h2⟩ =>
    have := hB _ h1
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .n2a d s', h =>
    have := hB _ h
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .nconst d v, h =>
    have := hB _ h
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .ncopy d s', h =>
    have := hB _ h
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .nload d a, ⟨h1, h2⟩ =>
    have := hB _ h1; have := hB _ h2
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .nstore a s', ⟨h1, h2⟩ =>
    have := hB _ h1; have := hB _ h2
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .add d x y, h =>
    have := hB _ h; have := hB _ (le_trans (Nat.le_add_right _ _) h)
    have := hB _ (le_trans (Nat.le_add_left _ _) h)
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .sub d x y, ⟨h1, h2⟩ =>
    have := hB _ h1; have := hB _ h2; have := hB _ (le_trans (Nat.sub_le (c.N x) (c.N y)) h1)
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega
  | .mul d x y, ⟨h1, h2⟩ =>
    have := hB _ h1; have := hB _ h2
    have hm : (Nat.size (c.N x) + 1) * (Nat.size (c.N y) + 1) ≤ (Nat.size V + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [exec, Config.next, Config.charge, Ch, sz]; constructor <;> omega

theorem fold_cost (V lb : ℕ) (l : List Instr) (c : Config)
    (h : ∀ k (hk : k < l.length), OpsLe V lb ((l.take k).foldl (exec O ω ξ) c) l[k]) :
    (l.foldl (exec O ω ξ) c).word ≤ c.word + l.length * Ch V ∧
      (l.foldl (exec O ω ξ) c).bit ≤ c.bit + l.length * (Ch V + lb) := by
  induction l generalizing c with
  | nil => simp
  | cons i l ih =>
    have h0 := exec_cost (O := O) (ω := ω) (ξ := ξ) V lb c i (h 0 (by simp))
    have h1 := ih (exec O ω ξ c i) (fun k hk => h (k + 1) (by simp; omega))
    simp only [List.foldl_cons, List.length_cons]
    constructor
    · calc _ ≤ (exec O ω ξ c i).word + l.length * Ch V := h1.1
        _ ≤ c.word + Ch V + l.length * Ch V := by omega
        _ = c.word + (l.length + 1) * Ch V := by ring
    · calc _ ≤ (exec O ω ξ c i).bit + l.length * (Ch V + lb) := h1.2
        _ ≤ c.bit + (Ch V + lb) + l.length * (Ch V + lb) := by omega
        _ = c.bit + (l.length + 1) * (Ch V + lb) := by ring

end GlueLemmas

def fcInit : List Instr :=
  [.add 810 800 14, .nconst 811 1, .nconst 813 0, .nconst 850 2, .nconst 851 3, .mul 812 9 800,
    .n2a 899 812, .lstore 899 800, .nconst 840 4, .add 841 812 840, .n2a 899 841,
    .nstore 899 801, .nconst 840 5, .add 841 812 840, .n2a 899 841, .nstore 899 802]

def fcBase : List Instr := [.sub 840 810 14, .mul 812 9 840]

def fcNodeOut : List Instr :=
  [.ncopy 830 501, .ncopy 831 502, .ncopy 832 503, .ncopy 833 504, .ncopy 400 502, .ncopy 401 504]

def fcFreshPre (node : Stmt) : Stmt :=
  .seq (.ins (.ncopy 500 840)) (.seq node (fSeq fcNodeOut))

def fcStage2Pre : Stmt :=
  .seq (fSeq [.sub 400 832 831, .sub 401 833 831]) (.ite (.njz 401) (.ins (.nconst 401 1)) .skip)

def fcFairPre : Stmt := fSeq [.nconst 400 1, .nconst 401 2]

def fcSampLoad : List Instr :=
  [.nconst 844 8, .add 845 812 844, .add 847 1 1, .add 845 845 847, .add 845 845 814,
    .n2a 899 845, .nload 848 899, .mul 400 7 848, .add 849 812 844, .add 849 849 814,
    .n2a 899 849, .nload 852 899, .add 853 5 852, .mul 401 8 853]

def fcSampPre : Stmt :=
  .seq (fSeq [.n2a 899 812, .nload 843 899])
    (.ite (.njlt 814 843) (fSeq fcSampLoad) (fSeq [.nconst 400 0, .nconst 401 1]))

def fcPre (node : Stmt) : Stmt :=
  .seq (fSeq fcBase)
    (.ite (.njz 813) (fcFreshPre node)
      (.ite (.njlt 813 850) fcStage2Pre (.ite (.njlt 813 851) fcFairPre fcSampPre)))

def fcFlip : Stmt := .ins (.sub 811 14 811)

def fcPop : List Instr :=
  [.sub 810 810 14, .nconst 813 3, .nconst 815 1, .sub 859 812 9, .nconst 844 1,
    .add 860 859 844, .n2a 899 860, .nload 861 899, .sub 814 861 14]

def fcPush : List Instr :=
  [.nconst 815 1, .add 854 814 14, .nconst 844 1, .add 855 812 844, .n2a 899 855,
    .nstore 899 854, .add 856 812 9, .add 857 855 814, .n2a 899 857, .lload 801 899,
    .n2a 899 856, .lstore 899 801, .nconst 844 4, .add 858 856 844, .n2a 899 858,
    .nstore 899 852, .nconst 844 5, .add 858 856 844, .n2a 899 858, .nstore 899 848,
    .add 810 810 14, .nconst 813 0]

def fcFreshPost : Stmt :=
  .ite (.njz 402) (.ins (.nconst 813 1)) (.seq (.ite (.njz 830) fcFlip .skip) (fSeq fcPop))

def fcStage2Post : Stmt :=
  .ite (.njz 402) (.ins (.nconst 813 2)) (fSeq [.nconst 813 3, .nconst 814 0, .nconst 815 0])

def fcFairPost : Stmt := .ite (.njz 402) (.seq fcFlip (fSeq fcPop)) (fSeq fcPop)

def fcSampPost : Stmt :=
  .ite (.njlt 814 843)
    (.ite (.njz 402) (.ins (.add 814 814 14)) (.seq fcFlip (fSeq fcPush)))
    (.ite (.njz 815) (.ins (.nconst 814 0)) (fSeq fcPop))

def fcPost : Stmt :=
  .ite (.njz 813) fcFreshPost
    (.ite (.njlt 813 850) fcStage2Post (.ite (.njlt 813 851) fcFairPost fcSampPost))

def fcBody (node bern : Stmt) : Stmt := .seq (fcPre node) (.seq bern fcPost)

def facCode (node bern : Stmt) : Stmt :=
  .seq (fSeq fcInit) (.seq (.loop (.njlt 800 810) (fcBody node bern)) (.ins (.ncopy 803 811)))

theorem facCode_wf (node bern : Stmt) (hn : node.WF = true) (hb : bern.WF = true) :
    (facCode node bern).WF = true := by
  simp only [facCode, fcBody, fcPre, fcPost, fcFreshPre, fcStage2Pre, fcFairPre, fcSampPre,
    fcFreshPost, fcStage2Post, fcFairPost, fcSampPost, fcFlip, Stmt.WF, Bool.and_eq_true, hn, hb]
  refine ⟨?_, ?_⟩
  all_goals first
    | exact fSeq_wf _ (by decide)
    | skip
  all_goals simp [fSeq_wf _ (by decide : ∀ i ∈ fcBase, instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ fcNodeOut, instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ fcSampLoad, instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ fcPop, instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ fcPush, instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ [Instr.sub 400 832 831, .sub 401 833 831], instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ [Instr.nconst 400 1, .nconst 401 2], instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ [Instr.n2a 899 812, .nload 843 899], instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ [Instr.nconst 400 0, .nconst 401 1], instrPlain i = true),
    fSeq_wf _ (by decide : ∀ i ∈ [Instr.nconst 813 3, .nconst 814 0, .nconst 815 0],
      instrPlain i = true), instrPlain]

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

theorem fb_succ (Δ f : ℕ) : fb Δ (f + 1) = fb Δ f + (4 * Δ + 8) := by unfold fb fsz; ring

theorem fb_mono {Δ a b : ℕ} (h : a ≤ b) : fb Δ a ≤ fb Δ b := Nat.mul_le_mul_left _ h

theorem ctxOf_congr (Δ t : ℕ) (c c' : Config) (hcur : ∀ j < t, frCur Δ c j ≤ Δ + 1)
    (hm : MemBelow (fb Δ t) c c') : ctxOf Δ c' t = ctxOf Δ c t := by
  unfold ctxOf
  apply List.flatMap_congr
  intro j hj
  rw [List.mem_range] at hj
  have hfb : fb Δ j + fsz Δ ≤ fb Δ t := by
    unfold fb; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have hcj := hcur j hj
  have hfs : fsz Δ = 4 * Δ + 8 := rfl
  have e1 : c'.Nm (fb Δ j + oCur) = c.Nm (fb Δ j + oCur) := (hm _ (by simp [oCur]; omega)).2.1
  have e2 : c'.Lm (fb Δ j) = c.Lm (fb Δ j) := (hm _ (by omega)).1
  unfold frCtx frCur frV
  rw [e1, e2]
  split_ifs with h0
  · rfl
  · congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    unfold frCur at hcj
    exact (hm _ (by omega)).1

theorem memBelow_mono {lo lo' : ℕ} {c c' : Config} (h : MemBelow lo c c') (hl : lo' ≤ lo) :
    MemBelow lo' c c' := fun a ha => h a (by omega)

theorem memBelow_trans {lo : ℕ} {c₁ c₂ c₃ : Config} (h1 : MemBelow lo c₁ c₂)
    (h2 : MemBelow lo c₂ c₃) : MemBelow lo c₁ c₃ := by
  intro a ha
  obtain ⟨x1, y1, z1⟩ := h1 a ha
  obtain ⟨x2, y2, z2⟩ := h2 a ha
  exact ⟨x2.trans x1, y2.trans y1, z2.trans z1⟩

theorem memBelow_symm {lo : ℕ} {c c' : Config} (h : MemBelow lo c c') : MemBelow lo c' c := by
  intro a ha
  obtain ⟨x, y, z⟩ := h a ha
  exact ⟨x.symm, y.symm, z.symm⟩

theorem frame_congr (Δ f : ℕ) (c c' : Config) (hm : MemBelow (fb Δ (f + 1)) c c')
    (hcur : ∀ i < f, frCur Δ c i ≤ Δ + 1) (hd : frD Δ c f ≤ Δ) :
    ctxOf Δ c' f = ctxOf Δ c f ∧ frV Δ c' f = frV Δ c f ∧ frD Δ c' f = frD Δ c f ∧
    frCur Δ c' f = frCur Δ c f ∧ frOwn Δ c' f = frOwn Δ c f ∧
    frSown Δ c' f = frSown Δ c f ∧ frUs Δ c' f = frUs Δ c f ∧ frRs Δ c' f = frRs Δ c f ∧
    frSs Δ c' f = frSs Δ c f := by
  have hfb := fb_succ Δ f
  have hL : ∀ o, o < 4 * Δ + 8 → c'.Lm (fb Δ f + o) = c.Lm (fb Δ f + o) :=
    fun o ho => (hm _ (by omega)).1
  have hN : ∀ o, o < 4 * Δ + 8 → c'.Nm (fb Δ f + o) = c.Nm (fb Δ f + o) :=
    fun o ho => (hm _ (by omega)).2.1
  have hctx := ctxOf_congr Δ f c c' hcur (memBelow_mono hm (fb_mono (by omega)))
  have hD : frD Δ c' f = frD Δ c f := by
    unfold frD; have := hN 0 (by omega); simpa using this
  refine ⟨hctx, ?_, hD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold frV; have := hL 0 (by omega); simpa using this
  · unfold frCur; exact hN 1 (by omega)
  · unfold frOwn; exact hN 4 (by omega)
  · unfold frSown; exact hN 5 (by omega)
  · unfold frUs; rw [hD]; apply List.map_congr_left; intro i hi
    rw [List.mem_range] at hi
    rw [show fb Δ f + 1 + i = fb Δ f + (1 + i) by ring]; exact hL (1 + i) (by omega)
  · unfold frRs; rw [hD]; apply List.map_congr_left; intro i hi
    rw [List.mem_range] at hi
    unfold oR; exact hN (8 + i) (by omega)
  · unfold frSs; rw [hD]; apply List.map_congr_left; intro i hi
    rw [List.mem_range] at hi
    unfold oS; exact hN (8 + 2 * Δ + i) (by omega)

theorem frUs_length (Δ : ℕ) (c : Config) (f : ℕ) : (frUs Δ c f).length = frD Δ c f := by
  simp [frUs]

theorem frRs_length (Δ : ℕ) (c : Config) (f : ℕ) : (frRs Δ c f).length = frD Δ c f := by
  simp [frRs]

section Inv
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance)

def FrOK (c : Config) (f : ℕ) : Prop :=
  NodeOK Δ lam I (ctxOf Δ c f) (frV Δ c f) (frOwn Δ c f) ∧
  frUs Δ c f = usO Δ I (ctxOf Δ c f) (frV Δ c f) ∧
  frRs Δ c f = rsO Δ lam I (ctxOf Δ c f) (frV Δ c f) ∧
  frSs Δ c f = (frRs Δ c f).map (scaleS (kP Δ lam))

def FrFresh (c : Config) (f : ℕ) : Prop :=
  NodeOK Δ lam I (ctxOf Δ c f) (frV Δ c f) (frOwn Δ c f) ∧
  frSown Δ c f = scaleS (kP Δ lam) (frOwn Δ c f)

def Out (lb j : ℕ) (c₀ c : Config) : Prop :=
  (∀ i, i / 100 ∉ bsFac → c.N i = c₀.N i) ∧
  (∀ i, i / 100 ∉ bsFac → c.L i = c₀.L i ∧ c.A i = c₀.A i) ∧
  c.result = c₀.result ∧ MemBelow (fb Δ j) c₀ c ∧ LabOK lb c

def TopOK (c : Config) : Prop :=
  (c.N 813 = 0 → FrFresh Δ lam I c (c.N 810 - 1)) ∧
  (c.N 813 ≠ 0 → FrOK Δ lam I c (c.N 810 - 1)) ∧
  (c.N 813 = 1 → (c.N 830, c.N 831, c.N 832, c.N 833) =
    locO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1)) (frOwn Δ c (c.N 810 - 1))) ∧
  (c.N 813 = 3 → c.N 814 ≤ frD Δ c (c.N 810 - 1) ∧ c.N 815 ≤ 1) ∧
  (c.N 813 ≠ 0 → frCur Δ c (c.N 810 - 1) ≤ Δ)

def StackOK (j : ℕ) (c : Config) : Prop :=
  ∀ f, j ≤ f → f + 1 < c.N 810 → FrOK Δ lam I c f ∧ 1 ≤ frCur Δ c f ∧ frCur Δ c f ≤ frD Δ c f

def Inv (lb j : ℕ) (c₀ c : Config) : Prop :=
  Out Δ lb j c₀ c ∧ c.N 800 = j ∧ j ≤ c.N 810 ∧ c.N 811 ≤ 1 ∧ c.N 813 ≤ 3 ∧ c.N 850 = 2 ∧
    c.N 851 = 3 ∧ StackOK Δ lam I j c ∧ (j < c.N 810 → TopOK Δ lam I c)

def Valid (j : ℕ) (c : Config) : Prop :=
  j < c.N 810 → c.N 813 = 3 → c.N 815 = 0 → 1 ≤ frD Δ c (c.N 810 - 1)

noncomputable def xs (c : Config) (f : ℕ) : ℕ → ℝ := xC Δ lam (frRs Δ c f)

noncomputable def zs (c : Config) (f : ℕ) : ℕ → ℝ :=
  zC Δ lam I (ctxOf Δ c f) (frV Δ c f) (frUs Δ c f) (frRs Δ c f)

noncomputable def cN (c : Config) (f : ℕ) : ℝ :=
  samp (frD Δ c f) (xs Δ lam c f) (zs Δ lam I c f) (frCur Δ c f - 1) 1

noncomputable def wT (c : Config) : ℝ := ((c.N 832 - c.N 831 : ℕ) : ℝ) / ((c.N 833 - c.N 831 : ℕ) : ℝ)

noncomputable def cT (c : Config) (f : ℕ) : ℝ :=
  if c.N 813 = 0 then zF Δ lam I (ctxOf Δ c f) (frV Δ c f) (frOwn Δ c f)
  else if c.N 813 = 1 then wT c * samp (frD Δ c f) (xs Δ lam c f) (zs Δ lam I c f) 0 0
  else if c.N 813 = 2 then 0
  else samp (frD Δ c f) (xs Δ lam c f) (zs Δ lam I c f) (c.N 814) (c.N 815)

noncomputable def Pi (j : ℕ) (c : Config) : ℝ :=
  (∏ f ∈ Ico j (c.N 810 - 1), cN Δ lam I c f) *
    (if j < c.N 810 then cT Δ lam I c (c.N 810 - 1) else 1)

def sgn (n : ℕ) : ℝ := if n = 1 then 1 else -1

noncomputable def Jv (j : ℕ) (c : Config) : ℝ := (1 + sgn (c.N 811) * Pi Δ lam I j c) / 2

variable (κ Ψ : ℕ → ℝ)

noncomputable def φN (c : Config) (f : ℕ) : ℝ :=
  κ f * itt (frD Δ c f) (xs Δ lam c f) (frCur Δ c f - 1) 1 +
    mm (frD Δ c f) (xs Δ lam c f) (frCur Δ c f - 1) 1 * Ψ (f + 1)

noncomputable def φT (c : Config) (f : ℕ) : ℝ :=
  if c.N 813 = 0 then Ψ f
  else if c.N 813 = 1 then
    2 * κ f + wT c * (κ f * it00 (frD Δ c f) (xs Δ lam c f) +
      m00 (frD Δ c f) (xs Δ lam c f) * Ψ (f + 1))
  else if c.N 813 = 2 then κ f
  else κ f * itt (frD Δ c f) (xs Δ lam c f) (c.N 814) (c.N 815) +
    mm (frD Δ c f) (xs Δ lam c f) (c.N 814) (c.N 815) * Ψ (f + 1)

noncomputable def Phi (j : ℕ) (c : Config) : ℝ :=
  ∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c f +
    (if j < c.N 810 then φT Δ lam κ Ψ c (c.N 810 - 1) else 0)

end Inv

section Facts
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
include hs hI

theorem FrOK_facts (c : Config) (f : ℕ) (h : FrOK Δ lam I c f) :
    frD Δ c f ≤ Δ - 1 ∧ Good (frD Δ c f) (xs Δ lam c f) (zs Δ lam I c f) ∧
    (frRs Δ c f).length = frD Δ c f := by
  obtain ⟨hN, hUs, hRs, -⟩ := h
  have nf := node_facts Δ lam I hs hI _ _ _ hN
  have hd : frD Δ c f = (usO Δ I (ctxOf Δ c f) (frV Δ c f)).length := by
    rw [← frUs_length, hUs]
  refine ⟨hd ▸ nf.2.1, ?_, frRs_length _ _ _⟩
  unfold xs zs; rw [hd, hRs, hUs]; exact nf.2.2.2.2.1

theorem cN_abs (c : Config) (f : ℕ) (h : FrOK Δ lam I c f) : |cN Δ lam I c f| ≤ 1 :=
  samp_abs (FrOK_facts Δ lam I hs hI c f h).2.1 _ _

omit hs hI in
theorem wT_facts (c : Config) (h : c.N 831 ≤ c.N 832 ∧ c.N 832 ≤ c.N 833) :
    0 ≤ wT c ∧ wT c ≤ 1 := by
  unfold wT
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (c.N 833 - c.N 831) with h0 | h0
  · rw [h0]; simp
  · rw [div_le_one (by exact_mod_cast h0)]
    exact_mod_cast (by omega : c.N 832 - c.N 831 ≤ c.N 833 - c.N 831)

end Facts

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

def FEq (Δ : ℕ) (c c' : Config) (f : ℕ) : Prop :=
  ctxOf Δ c' f = ctxOf Δ c f ∧ frV Δ c' f = frV Δ c f ∧ frD Δ c' f = frD Δ c f ∧
    frCur Δ c' f = frCur Δ c f ∧ frOwn Δ c' f = frOwn Δ c f ∧ frSown Δ c' f = frSown Δ c f ∧
    frUs Δ c' f = frUs Δ c f ∧ frRs Δ c' f = frRs Δ c f ∧ frSs Δ c' f = frSs Δ c f

theorem memeq_FEq (Δ : ℕ) {c c' : Config} (hL : c'.Lm = c.Lm) (hN : c'.Nm = c.Nm) (f : ℕ) :
    FEq Δ c c' f := by
  unfold FEq ctxOf frCtx frUs frRs frSs frV frD frCur frOwn frSown
  rw [hL, hN]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section FEqLemmas
variable {Δ : ℕ} (lam : ℚ) (I : LocalInstance) {c c' : Config} {f : ℕ}

theorem FEq.frok (h : FEq Δ c c' f) : FrOK Δ lam I c' f ↔ FrOK Δ lam I c f := by
  obtain ⟨h1, h2, -, -, h5, -, h7, h8, h9⟩ := h
  unfold FrOK; rw [h1, h2, h5, h7, h8, h9]

theorem FEq.fresh (h : FEq Δ c c' f) : FrFresh Δ lam I c' f ↔ FrFresh Δ lam I c f := by
  obtain ⟨h1, h2, -, -, h5, h6, -, -, -⟩ := h
  unfold FrFresh; rw [h1, h2, h5, h6]

theorem FEq.xs_eq (h : FEq Δ c c' f) : xs Δ lam c' f = xs Δ lam c f := by
  unfold xs; rw [h.2.2.2.2.2.2.2.1]

theorem FEq.zs_eq (h : FEq Δ c c' f) : zs Δ lam I c' f = zs Δ lam I c f := by
  obtain ⟨h1, h2, -, -, -, -, h7, h8, -⟩ := h
  unfold zs; rw [h1, h2, h7, h8]

theorem FEq.cN_eq (h : FEq Δ c c' f) : cN Δ lam I c' f = cN Δ lam I c f := by
  unfold cN; rw [h.xs_eq, h.zs_eq, h.2.2.1, h.2.2.2.1]

theorem FEq.φN_eq (κ Ψ : ℕ → ℝ) (h : FEq Δ c c' f) : φN Δ lam κ Ψ c' f = φN Δ lam κ Ψ c f := by
  unfold φN; rw [h.xs_eq, h.2.2.1, h.2.2.2.1]

end FEqLemmas

section Split
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (κ Ψ : ℕ → ℝ) (j : ℕ)

theorem Pi_top (c : Config) (h : j < c.N 810) :
    Pi Δ lam I j c = (∏ f ∈ Ico j (c.N 810 - 1), cN Δ lam I c f) * cT Δ lam I c (c.N 810 - 1) := by
  unfold Pi; rw [if_pos h]

theorem Phi_top (c : Config) (h : j < c.N 810) :
    Phi Δ lam κ Ψ j c = ∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c f +
      φT Δ lam κ Ψ c (c.N 810 - 1) := by
  unfold Phi; rw [if_pos h]

theorem Pi_empty (c : Config) (h : c.N 810 ≤ j) : Pi Δ lam I j c = 1 := by
  unfold Pi; rw [if_neg (by omega), Finset.Ico_eq_empty (by omega)]; simp

theorem Phi_empty (c : Config) (h : c.N 810 ≤ j) : Phi Δ lam κ Ψ j c = 0 := by
  unfold Phi; rw [if_neg (by omega), Finset.Ico_eq_empty (by omega)]; simp

theorem prod_FEq (c c' : Config) (n : ℕ) (h : ∀ f, j ≤ f → f < n → FEq Δ c c' f) :
    ∏ f ∈ Ico j n, cN Δ lam I c' f = ∏ f ∈ Ico j n, cN Δ lam I c f := by
  apply Finset.prod_congr rfl; intro f hf; rw [Finset.mem_Ico] at hf
  exact (h f hf.1 hf.2).cN_eq lam I

theorem sum_FEq (c c' : Config) (n : ℕ) (h : ∀ f, j ≤ f → f < n → FEq Δ c c' f) :
    ∑ f ∈ Ico j n, φN Δ lam κ Ψ c' f = ∑ f ∈ Ico j n, φN Δ lam κ Ψ c f := by
  apply Finset.sum_congr rfl; intro f hf; rw [Finset.mem_Ico] at hf
  exact (h f hf.1 hf.2).φN_eq lam κ Ψ

end Split

section Trans
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)

include hs hI hcur0 in

theorem curB (c : Config) (hout : Out Δ lb j c₀ c) (hst : StackOK Δ lam I j c) :
    ∀ i, i + 1 < c.N 810 → frCur Δ c i ≤ Δ + 1 := by
  intro i hi
  by_cases hij : i < j
  · have h1 : fb Δ i + 1 < fb Δ j := by
      have := fb_mono (Δ := Δ) (show i + 1 ≤ j by omega); rw [fb_succ] at this; omega
    have := (hout.2.2.2.1 _ h1).2.1
    unfold frCur; simp only [oCur]; rw [this]; exact hcur0 i hij
  · obtain ⟨hok, -, hc⟩ := hst i (by omega) hi
    have := (FrOK_facts Δ lam I hs hI c i hok).1
    omega

include hs hI in
theorem dB (c : Config) (f : ℕ) (h : FrOK Δ lam I c f) : frD Δ c f ≤ Δ :=
  le_trans (FrOK_facts Δ lam I hs hI c f h).1 (Nat.sub_le _ _)

include hs hI in

theorem pop_abs (c c'' : Config) (hst : StackOK Δ lam I j c)
    (hjt : j < c.N 810)
    (hout : Out Δ lb j c₀ c'') (hL : c''.Lm = c.Lm) (hN : c''.Nm = c.Nm) (h800 : c''.N 800 = j)
    (h850 : c''.N 850 = 2) (h851 : c''.N 851 = 3) (ht : c''.N 810 = c.N 810 - 1)
    (h813 : c''.N 813 = 3) (h815 : c''.N 815 = 1) (h814 : c''.N 814 = frCur Δ c (c.N 810 - 2) - 1)
    (h811 : c''.N 811 ≤ 1) :
    Inv Δ lam I lb j c₀ c'' ∧ Valid Δ j c'' ∧
      Pi Δ lam I j c'' = ∏ f ∈ Ico j (c.N 810 - 1), cN Δ lam I c f ∧
      Phi Δ lam κ Ψ j c'' = ∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c f := by
  have hF : ∀ f, FEq Δ c c'' f := memeq_FEq Δ hL hN
  set t := c.N 810 with htdef
  refine ⟨⟨hout, h800, by omega, h811, by omega, h850, h851, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro f hf1 hf2
    rw [ht] at hf2
    obtain ⟨a, b, d⟩ := hst f hf1 (by omega)
    rw [(hF f).frok, (hF f).2.2.2.1, (hF f).2.2.1]
    exact ⟨a, b, d⟩
  · intro hj
    rw [ht] at hj
    have e : c''.N 810 - 1 = t - 2 := by omega
    obtain ⟨a, b, d⟩ := hst (t - 2) (by omega) (by omega)
    refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega, fun _ => ?_, fun _ => ?_⟩
    · rw [e, (hF _).frok]; exact a
    · rw [e, h814, h815, (hF _).2.2.1]; exact ⟨by omega, le_rfl⟩
    · rw [e, (hF _).2.2.2.1]
      exact d.trans (le_trans (FrOK_facts Δ lam I hs hI c _ a).1 (Nat.sub_le _ _))
  · intro _ _ h0; omega
  · by_cases hj : j < t - 1
    · rw [Pi_top Δ lam I j c'' (by omega), ht]
      have e : t - 1 - 1 = t - 2 := by omega
      have e2 : t - 1 = t - 2 + 1 := by omega
      rw [e, prod_FEq Δ lam I j c c'' _ (fun f _ _ => hF f), e2,
        Finset.prod_Ico_succ_top (by omega)]
      congr 1
      unfold cT; rw [h813]; simp only [show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
        show (3 : ℕ) ≠ 2 by norm_num, if_false]
      rw [h814, h815]; unfold cN; rw [(hF _).xs_eq, (hF _).zs_eq, (hF _).2.2.1]
    · rw [Pi_empty Δ lam I j c'' (by omega), Finset.Ico_eq_empty (by omega)]; simp
  · by_cases hj : j < t - 1
    · rw [Phi_top Δ lam κ Ψ j c'' (by omega), ht]
      have e : t - 1 - 1 = t - 2 := by omega
      have e2 : t - 1 = t - 2 + 1 := by omega
      rw [e, sum_FEq Δ lam κ Ψ j c c'' _ (fun f _ _ => hF f), e2,
        Finset.sum_Ico_succ_top (by omega)]
      congr 1
      unfold φT; rw [h813]; simp only [show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
        show (3 : ℕ) ≠ 2 by norm_num, if_false]
      rw [h814, h815]; unfold φN; rw [(hF _).xs_eq, (hF _).2.2.1]
    · rw [Phi_empty Δ lam κ Ψ j c'' (by omega), Finset.Ico_eq_empty (by omega)]; simp

end Trans

end FAC
end HCLS

namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

theorem ctxOf_succ (Δ : ℕ) (c : Config) (n : ℕ) :
    ctxOf Δ c (n + 1) = ctxOf Δ c n ++ frCtx Δ c n := by
  simp [ctxOf, List.range_succ, List.flatMap_append]

theorem getD_eq_getElem' {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

section Push
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)

include hs hI hcur0 in

theorem push_abs (c c'' : Config) (hinv : Inv Δ lam I lb j c₀ c) (hjt : j < c.N 810)
    (h3 : c.N 813 = 3) (hsi : c.N 814 < frD Δ c (c.N 810 - 1))
    (hout : Out Δ lb j c₀ c'')
    (hL : c''.Lm = Function.update c.Lm (fb Δ (c.N 810))
      ((frUs Δ c (c.N 810 - 1)).getD (c.N 814) 0))
    (hN : c''.Nm = Function.update (Function.update (Function.update c.Nm
      (fb Δ (c.N 810 - 1) + 1) (c.N 814 + 1)) (fb Δ (c.N 810) + 4)
        ((frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0)) (fb Δ (c.N 810) + 5)
        ((frSs Δ c (c.N 810 - 1)).getD (c.N 814) 0))
    (hA : c''.Am = c.Am)
    (h800 : c''.N 800 = j) (h850 : c''.N 850 = 2) (h851 : c''.N 851 = 3)
    (ht : c''.N 810 = c.N 810 + 1) (h813 : c''.N 813 = 0) (h811 : c''.N 811 ≤ 1) :
    Inv Δ lam I lb j c₀ c'' ∧ Valid Δ j c'' ∧
      Pi Δ lam I j c'' = (∏ f ∈ Ico j (c.N 810 - 1), cN Δ lam I c f) *
        (samp (frD Δ c (c.N 810 - 1)) (xs Δ lam c (c.N 810 - 1)) (zs Δ lam I c (c.N 810 - 1))
          (c.N 814) 1 * zs Δ lam I c (c.N 810 - 1) (c.N 814)) ∧
      Phi Δ lam κ Ψ j c'' = ∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c f +
        ((κ (c.N 810 - 1) * itt (frD Δ c (c.N 810 - 1)) (xs Δ lam c (c.N 810 - 1)) (c.N 814) 1 +
          mm (frD Δ c (c.N 810 - 1)) (xs Δ lam c (c.N 810 - 1)) (c.N 814) 1 * Ψ (c.N 810)) +
        Ψ (c.N 810)) := by
  obtain ⟨hout0, h800c, hjt', h811c, h813c, h850c, h851c, hst, htop⟩ := hinv
  set t := c.N 810 with htdef
  set f0 := t - 1 with hf0
  set si := c.N 814 with hsidef
  have htf : t = f0 + 1 := by omega
  have hfbt : fb Δ t = fb Δ f0 + (4 * Δ + 8) := by rw [htf, fb_succ]
  obtain ⟨-, hok, -, -, -⟩ := htop hjt
  have hok0 := hok (by omega)
  have hdle := (FrOK_facts Δ lam I hs hI c f0 hok0).1
  have hΔ : 3 ≤ Δ := hs.1
  have hcb := curB Δ lam I hs hI lb j c₀ hcur0 c hout0 hst

  have hMB : MemBelow (fb Δ f0 + 1) c c'' := by
    intro a ha
    refine ⟨?_, ?_, by rw [hA]⟩
    · rw [hL, Function.update_of_ne (by omega)]
    · rw [hN, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]

  have hFlow : ∀ f, j ≤ f → f < f0 → FEq Δ c c'' f := by
    intro f hf1 hf2
    obtain ⟨hokf, -, -⟩ := hst f hf1 (by omega)
    have hm : fb Δ (f + 1) ≤ fb Δ f0 := fb_mono (by omega)
    exact frame_congr Δ f c c'' (memBelow_mono hMB (by omega)) (fun i hi => hcb i (by omega))
      (dB Δ lam I hs hI c f hokf)

  have hNo : ∀ o, o ≠ 1 → o < 4 * Δ + 8 → c''.Nm (fb Δ f0 + o) = c.Nm (fb Δ f0 + o) := by
    intro o ho1 ho2
    rw [hN, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hLo : ∀ o, o < 4 * Δ + 8 → c''.Lm (fb Δ f0 + o) = c.Lm (fb Δ f0 + o) := by
    intro o ho; rw [hL, Function.update_of_ne (by omega)]
  have tctx : ctxOf Δ c'' f0 = ctxOf Δ c f0 :=
    ctxOf_congr Δ f0 c c'' (fun i hi => hcb i (by omega)) (memBelow_mono hMB (by omega))
  have tV : frV Δ c'' f0 = frV Δ c f0 := by unfold frV; simpa using hLo 0 (by omega)
  have tD : frD Δ c'' f0 = frD Δ c f0 := by unfold frD; simpa using hNo 0 (by omega) (by omega)
  have tOwn : frOwn Δ c'' f0 = frOwn Δ c f0 := hNo 4 (by omega) (by omega)
  have tCur : frCur Δ c'' f0 = si + 1 := by
    unfold frCur; simp only [oCur]
    rw [hN, Function.update_of_ne (show fb Δ f0 + 1 ≠ fb Δ t + 5 by omega),
      Function.update_of_ne (show fb Δ f0 + 1 ≠ fb Δ t + 4 by omega)]
    simp
  have tUs : frUs Δ c'' f0 = frUs Δ c f0 := by
    unfold frUs; rw [tD]; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    have h1 := tD; have h2 := hdle
    rw [show fb Δ f0 + 1 + i = fb Δ f0 + (1 + i) by ring]; exact hLo (1 + i) (by omega)
  have tRs : frRs Δ c'' f0 = frRs Δ c f0 := by
    unfold frRs; rw [tD]; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    unfold oR; have := tD; exact hNo (8 + i) (by omega) (by omega)
  have tSs : frSs Δ c'' f0 = frSs Δ c f0 := by
    unfold frSs; rw [tD]; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    unfold oS; have := tD; exact hNo (8 + 2 * Δ + i) (by omega) (by omega)
  have tOK : FrOK Δ lam I c'' f0 := by
    unfold FrOK; rw [tctx, tV, tOwn, tUs, tRs, tSs]; exact hok0
  have txs : xs Δ lam c'' f0 = xs Δ lam c f0 := by unfold xs; rw [tRs]
  have tzs : zs Δ lam I c'' f0 = zs Δ lam I c f0 := by unfold zs; rw [tctx, tV, tUs, tRs]

  obtain ⟨hNOK, hUs, hRs, hSs⟩ := hok0
  have nf := node_facts Δ lam I hs hI _ _ _ hNOK
  have hlenU : (frUs Δ c f0).length = frD Δ c f0 := frUs_length _ _ _
  have hsiU : si < (usO Δ I (ctxOf Δ c f0) (frV Δ c f0)).length := by rw [← hUs, hlenU]; exact hsi
  obtain ⟨hkid, -, -⟩ := nf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 si hsiU
  have nV : frV Δ c'' t = (frUs Δ c f0).getD si 0 := by
    unfold frV; rw [hL]; simp
  have nOwn : frOwn Δ c'' t = (frRs Δ c f0).getD si 0 := by
    unfold frOwn; simp only [oOwn]
    rw [hN, Function.update_of_ne (show fb Δ t + 4 ≠ fb Δ t + 5 by omega)]; simp
  have nSown : frSown Δ c'' t = (frSs Δ c f0).getD si 0 := by
    unfold frSown; rw [hN]; simp
  have nctx : ctxOf Δ c'' t = ctxOf Δ c f0 ++ frV Δ c f0 :: (frUs Δ c f0).take si := by
    rw [htf, ctxOf_succ, tctx]
    congr 1
    unfold frCtx; rw [tCur, if_neg (by omega), tV]
    congr 1
    unfold frUs
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega), Nat.add_sub_cancel]
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    have h2 := hdle; have h3 := hsi
    rw [show fb Δ f0 + 1 + i = fb Δ f0 + (1 + i) by ring]; exact hLo (1 + i) (by omega)
  have nFresh : FrFresh Δ lam I c'' t := by
    unfold FrFresh
    rw [nctx, nV, nOwn, nSown, hUs, hRs, hSs, hRs]
    refine ⟨hkid, ?_⟩
    have hl : si < (rsO Δ lam I (ctxOf Δ c f0) (frV Δ c f0)).length := by
      rw [rsO_length]; exact hsiU
    have hl' : si < (rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))).length := hl
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']
  have nzF : zF Δ lam I (ctxOf Δ c'' t) (frV Δ c'' t) (frOwn Δ c'' t) =
      zs Δ lam I c f0 si := by
    rw [nctx, nV, nOwn]; rfl
  refine ⟨⟨hout, h800, by omega, h811, by omega, h850, h851, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro f hf1 hf2
    rw [ht] at hf2
    rcases Nat.lt_or_ge f f0 with hlt | hge
    · obtain ⟨a, b, d⟩ := hst f hf1 (by omega)
      have hF := hFlow f hf1 hlt
      rw [hF.frok, hF.2.2.2.1, hF.2.2.1]; exact ⟨a, b, d⟩
    · have : f = f0 := by omega
      subst this
      rw [tCur, tD]; exact ⟨tOK, by omega, by omega⟩
  · intro _
    have e : c''.N 810 - 1 = t := by omega
    refine ⟨fun _ => by rw [e]; exact nFresh, fun h => absurd h813 h, fun h => by omega,
      fun h => by omega, fun h => absurd h813 h⟩
  · intro _ h; omega
  · have hsplit : ∏ f ∈ Ico j t, cN Δ lam I c'' f =
        (∏ f ∈ Ico j f0, cN Δ lam I c'' f) * cN Δ lam I c'' f0 := by
      rw [htf, Finset.prod_Ico_succ_top (by omega)]
    rw [Pi_top Δ lam I j c'' (by omega), ht, Nat.add_sub_cancel, hsplit,
      prod_FEq Δ lam I j c c'' f0 hFlow, mul_assoc]
    congr 1
    unfold cT; rw [h813, if_pos rfl, nzF]
    unfold cN; rw [tD, txs, tzs, tCur, Nat.add_sub_cancel]
  · have hsplit : ∑ f ∈ Ico j t, φN Δ lam κ Ψ c'' f =
        (∑ f ∈ Ico j f0, φN Δ lam κ Ψ c'' f) + φN Δ lam κ Ψ c'' f0 := by
      rw [htf, Finset.sum_Ico_succ_top (by omega)]
    rw [Phi_top Δ lam κ Ψ j c'' (by omega), ht, Nat.add_sub_cancel, hsplit,
      sum_FEq Δ lam κ Ψ j c c'' f0 hFlow, add_assoc]
    congr 1
    unfold φT φN; rw [h813, if_pos rfl, tD, txs, tCur, Nat.add_sub_cancel, ← htf]

end Push

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

section Regs
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config)

theorem regs_abs (c c'' : Config) (hst : StackOK Δ lam I j c) (hjt : j < c.N 810)
    (hout : Out Δ lb j c₀ c'') (hL : c''.Lm = c.Lm) (hN : c''.Nm = c.Nm) (h800 : c''.N 800 = j)
    (h850 : c''.N 850 = 2) (h851 : c''.N 851 = 3) (ht : c''.N 810 = c.N 810)
    (h811 : c''.N 811 ≤ 1) (h813 : c''.N 813 ≤ 3) (htop : TopOK Δ lam I c'') :
    Inv Δ lam I lb j c₀ c'' ∧
      Pi Δ lam I j c'' = (∏ f ∈ Ico j (c.N 810 - 1), cN Δ lam I c f) *
        cT Δ lam I c'' (c.N 810 - 1) ∧
      Phi Δ lam κ Ψ j c'' = ∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c f +
        φT Δ lam κ Ψ c'' (c.N 810 - 1) := by
  have hF : ∀ f, FEq Δ c c'' f := memeq_FEq Δ hL hN
  refine ⟨⟨hout, h800, by omega, h811, h813, h850, h851, ?_, fun _ => htop⟩, ?_, ?_⟩
  · intro f hf1 hf2
    rw [ht] at hf2
    obtain ⟨a, b, d⟩ := hst f hf1 hf2
    rw [(hF f).frok, (hF f).2.2.2.1, (hF f).2.2.1]; exact ⟨a, b, d⟩
  · rw [Pi_top Δ lam I j c'' (by omega), ht, prod_FEq Δ lam I j c c'' _ (fun f _ _ => hF f)]
  · rw [Phi_top Δ lam κ Ψ j c'' (by omega), ht, sum_FEq Δ lam κ Ψ j c c'' _ (fun f _ _ => hF f)]

end Regs

section Node
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)

include hs hI hcur0 in

theorem node_abs (c c₁ : Config) (hinv : Inv Δ lam I lb j c₀ c) (hjt : j < c.N 810)
    (hmem : MemBelow (fb Δ (c.N 810 - 1)) c c₁) (h810 : c₁.N 810 = c.N 810)
    (hV : frV Δ c₁ (c.N 810 - 1) = frV Δ c (c.N 810 - 1))
    (hOwn : frOwn Δ c₁ (c.N 810 - 1) = frOwn Δ c (c.N 810 - 1))
    (hUs : frUs Δ c₁ (c.N 810 - 1) =
      usO Δ I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1)))
    (hRs : frRs Δ c₁ (c.N 810 - 1) =
      rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1)))
    (hSs : frSs Δ c₁ (c.N 810 - 1) =
      (rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))).map (scaleS (kP Δ lam)))
    (hfresh : FrFresh Δ lam I c (c.N 810 - 1)) :
    (∀ f, j ≤ f → f < c.N 810 - 1 → FEq Δ c c₁ f) ∧
      ctxOf Δ c₁ (c.N 810 - 1) = ctxOf Δ c (c.N 810 - 1) ∧
      FrOK Δ lam I c₁ (c.N 810 - 1) ∧ StackOK Δ lam I j c₁ ∧
      frD Δ c₁ (c.N 810 - 1) = (usO Δ I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))).length ∧
      xs Δ lam c₁ (c.N 810 - 1) = xC Δ lam (rsO Δ lam I (ctxOf Δ c (c.N 810 - 1))
        (frV Δ c (c.N 810 - 1))) ∧
      zs Δ lam I c₁ (c.N 810 - 1) = zC Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))
        (usO Δ I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1)))
        (rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))) := by
  obtain ⟨hout0, -, -, -, -, -, -, hst, -⟩ := hinv
  set t := c.N 810 with htdef
  set f0 := t - 1 with hf0
  have hcb := curB Δ lam I hs hI lb j c₀ hcur0 c hout0 hst
  have hFlow : ∀ f, j ≤ f → f < f0 → FEq Δ c c₁ f := by
    intro f hf1 hf2
    obtain ⟨hokf, -, -⟩ := hst f hf1 (by omega)
    have hm : fb Δ (f + 1) ≤ fb Δ f0 := fb_mono (by omega)
    exact frame_congr Δ f c c₁ (memBelow_mono hmem hm) (fun i hi => hcb i (by omega))
      (dB Δ lam I hs hI c f hokf)
  have hctx : ctxOf Δ c₁ f0 = ctxOf Δ c f0 :=
    ctxOf_congr Δ f0 c c₁ (fun i hi => hcb i (by omega)) hmem
  have hok : FrOK Δ lam I c₁ f0 := by
    unfold FrOK; rw [hctx, hV, hOwn, hUs, hRs, hSs]
    exact ⟨hfresh.1, rfl, rfl, rfl⟩
  have hD : frD Δ c₁ f0 = (usO Δ I (ctxOf Δ c f0) (frV Δ c f0)).length := by
    rw [← frUs_length, hUs]
  refine ⟨hFlow, hctx, hok, ?_, hD, by unfold xs; rw [hRs], by unfold zs; rw [hctx, hV, hUs, hRs]⟩
  intro f hf1 hf2
  rw [h810] at hf2
  obtain ⟨a, b, d⟩ := hst f hf1 hf2
  have hF := hFlow f hf1 (by omega)
  rw [hF.frok, hF.2.2.2.1, hF.2.2.1]; exact ⟨a, b, d⟩

end Node

end FAC
end HCLS

end


