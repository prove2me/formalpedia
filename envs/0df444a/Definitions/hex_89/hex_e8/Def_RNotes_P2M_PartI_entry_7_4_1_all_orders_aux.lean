-- Prove2me | Definitions.hex_89.hex_e8.Def_RNotes_P2M_PartI_entry_7_4_1_all_orders_aux
-- name    : RNotes_P2M_PartI_entry_7_4_1_all_orders_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:40:11.809963+00:00
-- url     : https://prove2.me/theorems/89e8f75c-b34e-5fa4-b5bd-fe3cb48b3b7c
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_7_4_1_all_orders_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_7_4_1_all_orders_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 71 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_7_4_1_all_orders_aux of the rnote repository at a2ae6367.

import Definitions.hex_c9.hex_9e.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Jets
import Definitions.hex_22.hex_c7.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Components
import Definitions.hex_9e.hex_56.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Lemmas
import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_52.hex_a7.Def_RamanujanLostNotebook_PartI_ch07_ch07RLog
import Definitions.hex_a3.hex_4a.Def_RamanujanLostNotebook_PartI_ch07_ch07CoefficientOf
import Definitions.hex_ff.hex_48.Def_RamanujanLostNotebook_PartI_ch07_ch07Residual
import Definitions.hex_d6.hex_d6.Def_RNotes_PartI_Chapter02_Entry_2_2_1
import Mathlib.Analysis.Calculus.DSlope

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! The full-domain continuant bridge and logarithmic contraction.
The bridge is reused from the pinned prefix proof, whose lemmas are private. -/
namespace RamanujanLostNotebook.PartI.Entry741AllOrders

open Filter Topology Asymptotics Set
open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes.PartI.Chapter07.Entry_7_4_1_Components
open Entry741Jets

noncomputable section

private noncomputable def p741shift (a x : ℝ) : ℝ := a * Real.exp (-x)

private lemma p741shift_mem {a b x : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (hx : 0 ≤ x) : p741shift b x ∈ Set.Icc a 0 := by
  have hq : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq0 := (Real.exp_pos (-x)).le
  unfold p741shift
  exact ⟨by nlinarith [mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr hq)],
    mul_nonpos_of_nonpos_of_nonneg hb hq0⟩

private noncomputable def p741approx (a x : ℝ) (n : ℕ) : ℝ :=
  1 / tail a x n 0

private lemma p741approx_succ (a x : ℝ) (n : ℕ) :
    p741approx a x (n + 1) =
      1 / (1 + p741shift a x * p741approx (p741shift a x) x n) := by
  unfold p741approx
  rw [tail_recurrence, tail_shift_param]
  simp [p741shift, div_eq_mul_inv]

private lemma p741den_bounds {a y : ℝ} (ha : -1 / 4 < a) (ha0 : a ≤ 0)
    (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    1 / 2 < 1 + a * y ∧ 1 + a * y ≤ 1 := by
  exact ⟨by nlinarith [mul_nonneg (neg_nonneg.mpr ha0) (sub_nonneg.mpr hy.2)],
    by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0 hy.1]⟩

private lemma p741approx_neg_bounds (x : ℝ) (hx : 0 ≤ x) :
    ∀ (n : ℕ) (a : ℝ), -1 / 4 < a → a ≤ 0 →
      p741approx a x n ∈ Set.Icc (1 : ℝ) 2 := by
  intro n
  induction n with
  | zero =>
      intro a ha ha0
      simp [p741approx, tail]
  | succ n ih =>
      intro a ha ha0
      have hs := p741shift_mem (le_refl a) ha0 hx
      have ht := ih (p741shift a x) (ha.trans_le hs.1) hs.2
      have hd := p741den_bounds (ha.trans_le hs.1) hs.2
        (show p741approx (p741shift a x) x n ∈ Set.Icc (0 : ℝ) 2 from
          ⟨by linarith [ht.1], ht.2⟩)
      rw [p741approx_succ]
      have hp : 0 < 1 + p741shift a x * p741approx (p741shift a x) x n := by
        linarith [hd.1]
      exact ⟨(le_div_iff₀ hp).2 (by linarith [hd.2]),
        (div_le_iff₀ hp).2 (by linarith [hd.1])⟩

private lemma p741approx_neg_mono (x : ℝ) (hx : 0 ≤ x) :
    ∀ (n : ℕ) (a : ℝ), -1 / 4 < a → a ≤ 0 →
      p741approx a x n ≤ p741approx a x (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro a ha ha0
      simpa [p741approx, tail] using (p741approx_neg_bounds x hx 1 a ha ha0).1
  | succ n ih =>
      intro a ha ha0
      have hs := p741shift_mem (le_refl a) ha0 hx
      have hb := ha.trans_le hs.1
      have ht := p741approx_neg_bounds x hx (n + 1) _ hb hs.2
      have hd := p741den_bounds hb hs.2
        (show p741approx (p741shift a x) x (n + 1) ∈ Set.Icc (0 : ℝ) 2 from
          ⟨by linarith [ht.1], ht.2⟩)
      rw [p741approx_succ a x n, p741approx_succ a x (n + 1)]
      apply one_div_le_one_div_of_le (by linarith [hd.1])
      have hle := mul_le_mul_of_nonpos_left (ih _ hb hs.2) hs.2
      linarith only [hle]

private lemma p741tendsto (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    Tendsto (p741approx a x) atTop (nhds (R a x)) := by
  by_cases hp : 0 < a
  · obtain ⟨v, hv⟩ := R_converges a x hp hx
    have he : R a x = v := hv.limUnder_eq
    rw [he]
    exact hv
  · have hm : Monotone (p741approx a x) :=
      monotone_nat_of_le_succ fun n => p741approx_neg_mono x hx.le n a ha (le_of_not_gt hp)
    have hbounded : BddAbove (Set.range (p741approx a x)) :=
      ⟨2, by rintro _ ⟨n, rfl⟩; exact (p741approx_neg_bounds x hx.le n a ha (le_of_not_gt hp)).2⟩
    have ht := tendsto_atTop_ciSup hm hbounded
    have he : R a x = ⨆ n, p741approx a x n := ht.limUnder_eq
    rwa [he]

private lemma p741R_neg_bounds (a x : ℝ) (ha : -1 / 4 < a) (ha0 : a ≤ 0)
    (hx : 0 < x) : R a x ∈ Set.Icc (1 : ℝ) 2 := by
  have ht := p741tendsto a x ha hx
  exact ⟨ge_of_tendsto' ht (fun n => (p741approx_neg_bounds x hx.le n a ha ha0).1),
    le_of_tendsto' ht (fun n => (p741approx_neg_bounds x hx.le n a ha ha0).2)⟩

lemma p741R_pos (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    0 < R a x := by
  by_cases hp : 0 < a
  · have ht := p741tendsto a x ha hx
    have hl : 1 / (1 + a * Real.exp (-x)) ≤ R a x :=
      ge_of_tendsto' ht fun n =>
        (RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas.approx741_bounds a x hp n).1
    exact lt_of_lt_of_le (by positivity) hl
  · linarith [(p741R_neg_bounds a x ha (le_of_not_gt hp) hx).1]

private lemma p741R_eq (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    R a x = 1 / (1 + p741shift a x * R (p741shift a x) x) := by
  by_cases hp : 0 < a
  · exact R_functional_equation a x hp hx (R_converges a x hp hx)
      (R_converges (p741shift a x) x (mul_pos hp (Real.exp_pos _)) hx)
  · have hs := p741shift_mem (le_refl a) (le_of_not_gt hp) hx.le
    have hb := ha.trans_le hs.1
    have hr := p741R_neg_bounds (p741shift a x) x hb hs.2 hx
    have hd := p741den_bounds hb hs.2
      (show R (p741shift a x) x ∈ Set.Icc (0 : ℝ) 2 from
        ⟨by linarith [hr.1], hr.2⟩)
    have ht : Tendsto (fun n => p741approx a x (n + 1)) atTop (nhds (R a x)) :=
      (p741tendsto a x ha hx).comp (tendsto_add_atTop_nat 1)
    have ht' : Tendsto (fun n => 1 / (1 + p741shift a x * p741approx (p741shift a x) x n))
        atTop (nhds (1 / (1 + p741shift a x * R (p741shift a x) x))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((p741tendsto _ x hb hx).const_mul (p741shift a x))) (by linarith [hd.1])
    exact tendsto_nhds_unique ht (ht'.congr fun n => (p741approx_succ a x n).symm)

-- Real continuants, including both empty and singleton intervals.
private noncomputable def p741K (u : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => p741K u k (n + 1) + u (k + n + 1) * p741K u k n

private lemma p741K_step (u : ℕ → ℝ) (k n : ℕ) :
    p741K u k (n + 2) = p741K u k (n + 1) + u (k + n + 1) * p741K u k n := rfl

private lemma p741K_back (u : ℕ → ℝ) : ∀ n k : ℕ,
    p741K u k (n + 2) = p741K u (k + 1) (n + 1) + u (k + 1) * p741K u (k + 2) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro k
      match n with
      | 0 => simp [p741K]
      | 1 =>
          rw [p741K_step u k 1, p741K_step u k 0, p741K_step u (k+1) 0]
          simp only [p741K, mul_one, Nat.add_zero]
          rw [show k+1+1=k+2 by omega]
          ring
      | m+2 =>
          rw [p741K_step u k (m+2)]
          rw [show m+2+1=(m+1)+2 by omega, ih (m+1) (by omega) k, ih m (by omega) k]
          rw [p741K_step u (k+1) (m+1), p741K_step u (k+2) m]
          rw [show (k+1)+(m+1)+1=k+(m+2)+1 by omega,
            show (k+2)+m+1=k+(m+2)+1 by omega]
          ring

private lemma p741K_pos_pair (u : ℕ → ℝ) (hu : ∀ n, -1/4 ≤ u n) (k : ℕ) :
    ∀ n, 0 < p741K u k n ∧ 0 < p741K u k (n+1) ∧
      p741K u k n ≤ 2 * p741K u k (n+1) := by
  intro n
  induction n with
  | zero => norm_num [p741K]
  | succ n ih =>
      rw [show n.succ + 1 = n + 2 by omega, p741K_step]
      have hm := mul_nonneg (show 0 ≤ u (k+n+1) + 1/4 by linarith [hu (k+n+1)]) ih.1.le
      refine ⟨ih.2.1, ?_, ?_⟩ <;> nlinarith [ih.2.2, ih.2.1]

private noncomputable def p741u (a x : ℝ) (n : ℕ) : ℝ :=
  a * Real.exp (-(n : ℝ) * x)

private lemma p741u_lower (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    ∀ n, -1/4 ≤ p741u a x n := by
  intro n
  have he := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)) hx.le)
  have hp := (Real.exp_pos (-(n : ℝ) * x)).le
  unfold p741u
  by_cases h : 0 ≤ a
  · linarith [mul_nonneg h hp]
  · have hm := mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr he)
    nlinarith

private lemma p741tail_K (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    ∀ n k, tail a x n k =
      p741K (p741u a x) k (n+1) / p741K (p741u a x) (k+1) n := by
  have hk (k n : ℕ) : p741K (p741u a x) k n ≠ 0 :=
    (p741K_pos_pair _ (p741u_lower a x ha hx) k n).1.ne'
  intro n
  induction n with
  | zero => intro k; simp [tail, p741K]
  | succ n ih =>
      intro k
      rw [tail_recurrence, ih (k+1)]
      rw [show n.succ + 1 = n + 2 by omega, p741K_back]
      change 1 + p741u a x (k+1) /
        (p741K (p741u a x) (k+1) (n+1) / p741K (p741u a x) (k+2) n) = _
      field_simp [hk] <;> ring

private lemma p741continuants (a x : ℝ) : ∀ n,
    ch07Continuants (ch07RRNumerator a x) (fun _ => 1) n =
      ((p741K (p741u a x) 1 n : ℂ), (p741K (p741u a x) 0 (n+1) : ℂ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 => simp [ch07Continuants, p741K]
      | 1 => simp [ch07Continuants, ch07RRNumerator, p741K, p741u, add_comm]
      | m+2 =>
          rw [ch07Continuants, ih (m+1) (by omega), ih m (by omega)]
          simp only [Prod.fst, Prod.snd, one_mul]
          rw [p741K_step (p741u a x) 1 m,
            show m+2+1 = (m+1)+2 by omega, p741K_step (p741u a x) 0 (m+1)]
          rw [show 1+m+1 = m+2 by omega, show 0+(m+1)+1 = m+2 by omega]
          simp only [ch07RRNumerator, p741u, Complex.ofReal_add, Complex.ofReal_mul]

lemma p741bridge (a x : ℝ) (ha : -1/4 < a) (hx : 0 < x) :
    ch07RR a x = R a x ∧
      ch07CFConverges (ch07RRNumerator a x) (fun _ => 1) ((R a x : ℝ) : ℂ) := by
  have hk (k n : ℕ) : p741K (p741u a x) k n ≠ 0 :=
    (p741K_pos_pair _ (p741u_lower a x ha hx) k n).1.ne'
  have he (n : ℕ) : ch07Convergent (ch07RRNumerator a x) (fun _ => 1) n =
      (p741approx a x n : ℂ) := by
    rw [ch07Convergent, p741continuants, p741approx, p741tail_K a x ha hx]
    push_cast
    simp [div_eq_mul_inv, mul_comm]
  have ht := p741tendsto a x ha hx
  have htC : Tendsto (ch07Convergent (ch07RRNumerator a x) (fun _ => 1)) atTop
      (nhds ((R a x : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp ht).congr fun n => (he n).symm
  constructor
  · unfold ch07RR
    exact ((Complex.continuous_re.tendsto _).comp htC).limUnder_eq.trans (Complex.ofReal_re _)
  · exact ⟨Eventually.of_forall (fun n => by
      rw [p741continuants]
      change (↑(p741K (p741u a x) 0 (n+1)) : ℂ) ≠ 0
      exact_mod_cast hk 0 (n+1)), htC⟩

private lemma p741orbit_bound (q D K : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hD : 0 ≤ D)
    (E : ℕ → ℝ) (hK : ∀ n, E n ≤ K)
    (hstep : ∀ n, E n ≤ q*E (n+1)+D) : E 0 ≤ D/(1-q) := by
  have hq : 0 < 1-q := by linarith
  have key : ∀ n m : ℕ, E m ≤ q^n*K + D/(1-q) := by
    intro n
    induction n with
    | zero =>
        intro m
        have := div_nonneg hD hq.le
        simp only [pow_zero, one_mul]
        linarith [hK m]
    | succ n ih =>
        intro m
        have h1 := hstep m
        have h2 := mul_le_mul_of_nonneg_left (ih (m+1)) hq0
        have h3 : q*(q^n*K+D/(1-q))+D = q^(n+1)*K+D/(1-q) := by
          field_simp [hq.ne'] <;> ring
        linarith
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const K).add_const (D/(1-q))
  exact ge_of_tendsto' (by simpa using ht) (fun n => key n 0)

def small (x : ℝ) : ℝ := 1-Real.exp (-x)

def ap (n : ℕ) (a x : ℝ) : ℝ := val (jet n).p (a,small x)

def lg (n : ℕ) (z : ℝ×ℝ) : ℝ :=
  Real.log (ap n z.1 z.2 / leadingFactor z.1)

theorem lg_at_zero (n : ℕ) (a : ℝ) (ha : -1/4<a) :
    lg n (a,0)=0 := by
  simp [lg,ap,small,jet_at_zero n a ha,(lead_pos a).ne']

theorem lg_analytic (n : ℕ) (a : ℝ) (ha : -1/4<a) :
    AnalyticAt ℝ (lg n) (a,0) := by
  have hs : AnalyticAt ℝ (fun z : ℝ×ℝ => small z.2) (a,0) :=
    (analyticAt_const (v := (1:ℝ))).sub ((analyticAt_snd (𝕜 := ℝ)).neg.rexp')
  have hP : AnalyticAt ℝ (fun z : ℝ×ℝ => ap n z.1 z.2) (a,0) := by
    have h := jet_analytic n a ha
    have h' : AnalyticAt ℝ (val (jet n).p) (a,small 0) := by simpa [small] using h
    exact AnalyticAt.comp₂ (h := val (jet n).p) h' analyticAt_fst hs
  have hL : AnalyticAt ℝ (fun z : ℝ×ℝ => leadingFactor z.1) (a,0) := by
    have he : val lead = (fun z : ℝ×ℝ => leadingFactor z.1) :=
      funext lead_val
    rw [← he]
    exact val_analytic lead a ha (ok_lead a)
  have hdiv := hP.div hL (lead_pos a).ne'
  have hpos : 0<ap n a 0/leadingFactor a := by
    simp [ap,small,jet_at_zero n a ha,(lead_pos a).ne']
  exact AnalyticAt.comp (f := fun z : ℝ×ℝ => ap n z.1 z.2 / leadingFactor z.1)
    (x := (a,(0:ℝ))) (analyticAt_log hpos) hdiv

private theorem compact_eventually {J : Set ℝ} (hJ : IsCompact J)
    {P : ℝ×ℝ → Prop}
    (h : ∀ b∈J, ∀ᶠ z in nhds (b,(0:ℝ)), P z) :
    ∀ᶠ t in nhds (0:ℝ), ∀ b∈J, P (b,t) := by
  have hp : ∀ᶠ z in (𝓝ˢ J) ×ˢ nhds (0:ℝ), P z := by
    change {z : ℝ×ℝ | P z} ∈ (𝓝ˢ J) ×ˢ nhds (0:ℝ)
    refine hJ.mem_nhdsSet_prod_of_forall ?_
    intro b hb
    rw [← nhds_prod_eq]
    change ∀ᶠ z in nhds (b,(0:ℝ)), P z
    exact h b hb
  obtain ⟨pa,ha,pb,hb,hp⟩ := Filter.eventually_prod_iff.mp hp
  exact hb.mono fun t ht b hb' =>
    hp ((eventually_nhdsSet_iff_forall.mp ha b hb').self_of_nhds) ht

private theorem small_tendsto : Tendsto small atZeroPos (nhds 0) := by
  have h : Continuous small := by unfold small; fun_prop
  have hc : Tendsto small (nhds 0) (nhds (small 0)) := h.continuousAt.tendsto
  simpa [small] using hc.mono_left (show atZeroPos ≤ nhds 0 from nhdsWithin_le_nhds)

private theorem small_bounds (x : ℝ) (hx : 0 ≤ x) : 0 ≤ small x ∧ small x ≤ x := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have he := Real.add_one_le_exp (-x)
  unfold small
  constructor <;> linarith

private theorem shift_mem {l u b x : ℝ} (hl : l≤0) (hu : 0≤u)
    (hb : b∈Icc l u) (hx : 0≤x) : p741shift b x∈Icc l u := by
  have hq := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hqp := (Real.exp_pos (-x)).le
  unfold p741shift
  by_cases hb0 : 0≤b
  · exact ⟨hl.trans (mul_nonneg hb0 hqp),
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq hb0 : b*Real.exp (-x)≤b).trans hb.2⟩
  · have h := le_of_not_ge hb0
    exact ⟨hb.1.trans (by simpa only [mul_one] using mul_le_mul_of_nonpos_left hq h),
      (mul_nonpos_of_nonpos_of_nonneg h hqp).trans hu⟩

private theorem denom_bound {l b y : ℝ} (hl : -1/4<l) (hl0 : l≤0)
    (hb : l≤b) (hy : y∈Icc (0:ℝ) 2) :
    1+2*l≤1+b*y ∧ 0<1+b*y := by
  have h := mul_le_mul_of_nonneg_right hb hy.1
  have h' := mul_le_mul_of_nonpos_left hy.2 hl0
  constructor <;> linarith

private theorem R_bounds {l u b x : ℝ} (hl : -1/4<l) (hu : 0≤u)
    (hb : b∈Icc l u) (hx : 0<x) :
    R b x∈Icc (1/(2+2*u)) 2 := by
  have ha := hl.trans_le hb.1
  have hm : 0<2+2*u := by linarith
  by_cases hp : 0<b
  · have ht := p741tendsto b x ha hx
    have hb' : b*Real.exp (-x)≤u := by
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
      exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hp.le : b*Real.exp (-x)≤b).trans hb.2
    have hlow : 1/(1+b*Real.exp (-x))≤R b x :=
      ge_of_tendsto' ht fun n => (RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas.approx741_bounds b x hp n).1
    have hhigh : R b x≤1 :=
      le_of_tendsto' ht fun n => (RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas.approx741_bounds b x hp n).2
    exact ⟨(one_div_le_one_div_of_le (by positivity) (by linarith [hb'])).trans hlow,
      hhigh.trans (by norm_num)⟩
  · have hr := p741R_neg_bounds b x ha (le_of_not_gt hp) hx
    exact ⟨((div_le_iff₀ hm).2 (by linarith)).trans hr.1,hr.2⟩

private theorem lead_bounds {l u b : ℝ} (hl : -1/4<l) (hu : 0≤u)
    (hb : b∈Icc l u) : 1/(2+2*u)<leadingFactor b ∧ leadingFactor b<2 := by
  have ha := hl.trans_le hb.1
  have hL := lead_pos b
  have hLt := lead_lt_two b ha
  have hB : b*leadingFactor b≤2*u :=
    by
      calc
        b*leadingFactor b≤u*2 := mul_le_mul hb.2 hLt.le hL.le hu
        _ = 2*u := by ring
  have he := lead_eq b ha
  have h := mul_le_mul_of_nonneg_left
    (show 1+b*leadingFactor b≤1+2*u by linarith) hL.le
  have h' : 1≤leadingFactor b*(1+2*u) := by nlinarith only [h,he]
  exact ⟨(div_lt_iff₀ (by linarith : 0<2+2*u)).2 (by nlinarith only [h',hL]),hLt⟩

private theorem ap_uniform (n : ℕ) (l u : ℝ) (hl : -1/4<l) (hu : 0≤u) :
    ∀ᶠ x in atZeroPos, ∀ b∈Icc l u,
      ap n b x∈Icc (1/(2+2*u)) 2 := by
  have h := compact_eventually (J := Icc l u) isCompact_Icc
    (P := fun z => val (jet n).p z∈Icc (1/(2+2*u)) 2) (fun b hb => by
      have hc := (jet_analytic n b (hl.trans_le hb.1)).continuousAt.tendsto
      rw [jet_at_zero n b (hl.trans_le hb.1)] at hc
      have hh := lead_bounds hl hu hb
      filter_upwards [hc.eventually (eventually_gt_nhds hh.1),
        hc.eventually (eventually_lt_nhds hh.2)] with z hz hw
      exact ⟨hz.le,hw.le⟩)
  exact small_tendsto.eventually h

private theorem defect_uniform (n : ℕ) (l u : ℝ) (hl : -1/4<l) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x in atZeroPos, ∀ b∈Icc l u,
      |defect (jet n).p (b,small x)|≤C*x^(n+1) := by
  let J : Set ℝ := Icc l u
  let f : ℝ → ℝ := fun b => val (jet n).d (b,0)
  have hc : ContinuousOn f J := fun b hb =>
    ((val_analytic _ b (hl.trans_le hb.1) (jet_ok n b (hl.trans_le hb.1)).2.2).along_fst.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact J).exists_bound_of_continuousOn hc
  let C := max M 0+1
  have hC : 0≤C := by dsimp [C]; positivity
  have h := compact_eventually (J := J) isCompact_Icc
    (P := fun z => |defect (jet n).p z|≤C*|z.2|^(n+1)) (fun b hb => by
      have ha := hl.trans_le hb.1
      have hc' := (val_analytic _ b ha (jet_ok n b ha).2.2).continuousAt.norm.tendsto
      have hlt : ‖val (jet n).d (b,0)‖<C := by
        have h := hM b hb
        dsimp [f] at h
        dsimp [C]
        linarith [le_max_left M (0:ℝ)]
      filter_upwards [jet_invariant n b ha,hc'.eventually (eventually_lt_nhds hlt)] with z hz hd
      rw [hz.2,abs_mul,abs_pow]
      rw [Real.norm_eq_abs] at hd
      calc
        |z.2| ^ (n+1) * |val (jet n).d z| ≤ |z.2| ^ (n+1) * C :=
          mul_le_mul_of_nonneg_left hd.le (pow_nonneg (abs_nonneg z.2) (n+1))
        _ = C * |z.2| ^ (n+1) := mul_comm _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [small_tendsto.eventually h,self_mem_nhdsWithin] with x hx hxpos
  have hx' : 0<x := hxpos
  intro b hb
  have he := hx b hb
  have hs := small_bounds x hx'.le
  rw [abs_of_nonneg hs.1] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 _) hC)

private def rho (l u : ℝ) : ℝ := max (2*u/(1+2*u)) (-2*l/(1+2*l))

private theorem rho_bounds {l u : ℝ} (hl : -1/4<l) (hl0 : l≤0) (hu : 0≤u) :
    0≤rho l u ∧ rho l u<1 := by
  unfold rho
  refine ⟨(div_nonneg (by positivity) (by linarith) : 0≤2*u/(1+2*u)).trans (le_max_left _ _),?_⟩
  apply max_lt
  · exact (div_lt_iff₀ (by linarith : 0<1+2*u)).2 (by linarith)
  · exact (div_lt_iff₀ (by linarith : 0<1+2*l)).2 (by linarith)

private theorem log_step_lipschitz {l u b m r s : ℝ}
    (hl : -1/4<l) (hl0 : l≤0) (hu : 0≤u) (hb : b∈Icc l u)
    (hm : 0 < m) (hr : r∈Icc m 2) (hs : s∈Icc m 2) :
    |(-Real.log (1+b*r))-(-Real.log (1+b*s))| ≤
      rho l u*|Real.log r-Real.log s| := by
  let f : ℝ→ℝ := fun y => -Real.log (1+b*Real.exp y)
  let I : Set ℝ := Icc (Real.log m) (Real.log 2)
  have hrp := hm.trans_le hr.1
  have hsp := hm.trans_le hs.1
  have hrI : Real.log r∈I := ⟨Real.log_le_log hm hr.1,Real.log_le_log hrp hr.2⟩
  have hsI : Real.log s∈I := ⟨Real.log_le_log hm hs.1,Real.log_le_log hsp hs.2⟩
  have hyexp (y : ℝ) (hy : y∈I) : Real.exp y∈Icc (0:ℝ) 2 := by
    refine ⟨(Real.exp_pos _).le,?_⟩
    have h := Real.exp_le_exp.mpr hy.2
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  have hder (y : ℝ) (hy : y∈I) :
      HasDerivAt f (-(b*Real.exp y/(1+b*Real.exp y))) y := by
    have hn := (denom_bound hl hl0 hb.1 (hyexp y hy)).2.ne'
    have hh := ((hasDerivAt_const y (1:ℝ)).add ((Real.hasDerivAt_exp y).const_mul b)).log hn
    simpa [f] using (HasDerivAt.const_sub (0 : ℝ) hh)
  have hbound (y : ℝ) (hy : y∈I) : ‖deriv f y‖≤rho l u := by
    have hp := (denom_bound hl hl0 hb.1 (hyexp y hy)).2
    rw [(hder y hy).deriv,norm_neg,Real.norm_eq_abs,abs_div,abs_of_pos hp]
    by_cases hb0 : 0≤b
    · rw [abs_of_nonneg (mul_nonneg hb0 (Real.exp_pos _).le)]
      apply le_trans _ (le_max_left (2*u/(1+2*u)) (-2*l/(1+2*l)))
      apply (div_le_div_iff₀ hp (by linarith : 0<1+2*u)).2
      have h := mul_le_mul hb.2 (hyexp y hy).2 (Real.exp_pos _).le hu
      nlinarith only [h]
    · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb0) (Real.exp_pos _).le)]
      apply le_trans _ (le_max_right (2*u/(1+2*u)) (-2*l/(1+2*l)))
      apply (div_le_div_iff₀ hp (by linarith : 0<1+2*l)).2
      have h := (denom_bound hl hl0 hb.1 (hyexp y hy)).1
      nlinarith only [h]
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hder y hy).differentiableAt) hbound hsI hrI
  simpa only [f,Real.norm_eq_abs,Real.exp_log hrp,Real.exp_log hsp] using h

private theorem log_bound {y m : ℝ} (hm : 0 < m) (hy : m/2≤y) :
    |Real.log y|≤(1+2/m)*|y-1| := by
  have hp : 0 < y := (by linarith : 0 < m/2).trans_le hy
  have hi : y⁻¹≤2/m := by
    rw [← one_div]
    apply (div_le_div_iff₀ hp hm).2
    linarith
  have hneg : -Real.log y≤(2/m)*|y-1| := by
    calc
      _ ≤ y⁻¹-1 := by linarith only [Real.one_sub_inv_le_log_of_pos hp]
      _ = (1-y)*y⁻¹ := by field_simp [hp.ne'] <;> ring
      _ ≤ |y-1| * (2/m) := by
        have habs : 1-y ≤ |y-1| := by
          simpa only [abs_sub_comm 1 y] using (le_abs_self (1-y))
        exact mul_le_mul habs hi (inv_nonneg.mpr hp.le) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hpos : Real.log y≤|y-1| :=
    (Real.log_le_sub_one_of_pos hp).trans (le_abs_self _)
  rw [abs_le]
  have hh := mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤2) hm.le) (abs_nonneg (y-1))
  constructor <;> nlinarith only [hneg,hpos,hh,abs_nonneg (y-1)]

/-- Uniform approximate functional equation plus contraction gives all orders. -/
theorem log_error (n : ℕ) (a : ℝ) (ha : -1/4<a) :
    (fun x => ch07RLog a x-lg n (a,x)) =O[atZeroPos] (fun x : ℝ => x^(n+1)) := by
  let l := min a 0
  let u := max a 0
  let m := 1/(2+2*u)
  let q := rho l u
  have hl : -1/4<l := lt_min ha (by norm_num)
  have hl0 : l≤0 := min_le_right _ _
  have hu : 0≤u := le_max_right _ _
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨C,hC,hD⟩ := defect_uniform n l u hl
  have hq := rho_bounds hl hl0 hu
  refine IsBigO.of_bound ((1+2/m)*C/(1-q)) ?_
  filter_upwards [ap_uniform n l u hl hu,hD,self_mem_nhdsWithin] with x hA hD hx
  have hx' : 0<x := hx
  let b : ℕ→ℝ := fun j => a*Real.exp (-x)^j
  have hb0 : b 0=a := by simp [b]
  have hbs (j : ℕ) : b (j+1)=p741shift (b j) x := by simp [b,p741shift,pow_succ,mul_assoc]
  have hb (j : ℕ) : b j∈Icc l u := by
    induction j with
    | zero => rw [hb0]; exact ⟨min_le_left _ _,le_max_left _ _⟩
    | succ j ih => rw [hbs]; exact shift_mem hl0 hu ih hx'.le
  have hR (j : ℕ) : R (b j) x∈Icc m 2 := R_bounds hl hu (hb j) hx'
  have hP (j : ℕ) : ap n (b j) x∈Icc m 2 := hA _ (hb j)
  let e : ℕ→ℝ := fun j => |Real.log (R (b j) x)-Real.log (ap n (b j) x)|
  have hK (j : ℕ) : e j≤Real.log 2-Real.log m := by
    have h1 := Real.log_le_log hm (hR j).1
    have h2 := Real.log_le_log (hm.trans_le (hR j).1) (hR j).2
    have h3 := Real.log_le_log hm (hP j).1
    have h4 := Real.log_le_log (hm.trans_le (hP j).1) (hP j).2
    dsimp [e]
    rw [abs_le]
    constructor <;> linarith
  have hstep (j : ℕ) : e j≤q*e (j+1)+(1+2/m)*C*x^(n+1) := by
    let A := ap n (b j) x
    let S := ap n (b (j+1)) x
    let T := R (b (j+1)) x
    let D := defect (jet n).p (b j,small x)
    have hmove : move (b j,small x)=(b (j+1),small x) := by
      rw [hbs]
      simp [move,small,p741shift]
    have hB : val B (b j,small x)=b (j+1) := by
      rw [val_B]
      exact congrArg Prod.fst hmove
    have hDe : 1+D=A*(1+b (j+1)*S) := by
      dsimp only [D,defect]
      rw [hB,hmove]
      change 1+(A*(1+b (j+1)*S)-1)=_
      ring
    have hdp := denom_bound hl hl0 (hb (j+1)).1
      (show S∈Icc (0:ℝ) 2 from ⟨(hm.trans_le (hP (j+1)).1).le,(hP (j+1)).2⟩)
    have hdt := denom_bound hl hl0 (hb (j+1)).1
      (show T∈Icc (0:ℝ) 2 from ⟨(hm.trans_le (hR (j+1)).1).le,(hR (j+1)).2⟩)
    have hY : m/2≤1+D := by
      rw [hDe]
      have hle : 1/2≤1+b (j+1)*S := by linarith only [hl,hdp.1]
      have h := mul_le_mul (hP j).1 hle (by norm_num : (0:ℝ)≤1/2)
        (hm.trans_le (hP j).1).le
      change m * (1/2) ≤ A * (1+b (j+1)*S) at h
      linarith only [h]
    have hRlog : Real.log (R (b j) x)= -Real.log (1+b (j+1)*T) := by
      rw [p741R_eq _ _ (hl.trans_le (hb j).1) hx',← hbs,Real.log_div one_ne_zero hdt.2.ne',Real.log_one,zero_sub]
    have hPlog : Real.log A+Real.log (1+b (j+1)*S)=Real.log (1+D) := by
      rw [hDe,Real.log_mul (hm.trans_le (hP j).1).ne' hdp.2.ne']
    have hL := log_step_lipschitz hl hl0 hu (hb (j+1)) hm (hR (j+1)) (hP (j+1))
    have hLD := log_bound hm hY
    have hDb : |D|≤C*x^(n+1) := hD _ (hb j)
    have hC' : 0≤1+2/m := by positivity
    have he : Real.log (R (b j) x)-Real.log A =
        (-Real.log (1+b (j+1)*T))-(-Real.log (1+b (j+1)*S))-Real.log (1+D) := by
      rw [hRlog]
      linarith only [hPlog]
    change |Real.log (R (b j) x)-Real.log A|≤_
    rw [he]
    calc
      _ ≤ |(-Real.log (1+b (j+1)*T))-(-Real.log (1+b (j+1)*S))|+|Real.log (1+D)| :=
        abs_sub _ _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hDb hC'
        have hLD' : |Real.log (1+D)|≤(1+2/m)*|D| := by
          simpa only [add_sub_cancel_left] using hLD
        change |(-Real.log (1+b (j+1)*T))-(-Real.log (1+b (j+1)*S))|+|Real.log (1+D)|≤
          q*|Real.log T-Real.log S|+(1+2/m)*C*x^(n+1)
        calc
          _ ≤ q*|Real.log T-Real.log S|+(1+2/m)*|D| := add_le_add hL hLD'
          _ ≤ _ := by nlinarith only [h]
  have h := p741orbit_bound q ((1+2/m)*C*x^(n+1)) (Real.log 2-Real.log m)
    hq.1 hq.2 (by positivity) e hK hstep
  have he : e 0≤((1+2/m)*C/(1-q))*x^(n+1) := by
    calc
      _ ≤ ((1+2/m)*C*x^(n+1))/(1-q) := h
      _ = _ := by ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx'.le _)]
  unfold ch07RLog lg
  change |Real.log (ch07RR a x / leadingFactor a)-
    Real.log (ap n a x / leadingFactor a)| ≤ _
  rw [(p741bridge a x ha hx').1,
    Real.log_div (p741R_pos a x ha hx').ne' (lead_pos a).ne',
    Real.log_div (hm.trans_le (hA a ⟨min_le_left _ _,le_max_left _ _⟩).1).ne' (lead_pos a).ne']
  rw [show Real.log (R a x)-Real.log (leadingFactor a)-
      (Real.log (ap n a x)-Real.log (leadingFactor a)) =
      Real.log (R a x)-Real.log (ap n a x) by ring]
  simpa only [e,hb0] using he

/-! ## Identifying the actual iterated-limit coefficients. -/

private def xjet (f : ℝ×ℝ→ℝ) : ℕ → (ℝ×ℝ→ℝ)
  | 0 => f
  | n+1 => fun z => fderiv ℝ (xjet f n) z (0,1)

private theorem xjet_analytic {f : ℝ×ℝ→ℝ} {z : ℝ×ℝ}
    (hf : AnalyticAt ℝ f z) (n : ℕ) : AnalyticAt ℝ (xjet f n) z := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    change AnalyticAt ℝ (fun w => fderiv ℝ (xjet f n) w (0,1)) z
    have heval := (ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ×ℝ)).analyticAt
      (fderiv ℝ (xjet f n) z)
    exact AnalyticAt.comp (f := fderiv ℝ (xjet f n)) heval ih.fderiv

private theorem xjet_eq (n : ℕ) {f : ℝ×ℝ→ℝ} (b x : ℝ)
    (hf : AnalyticAt ℝ f (b,x)) :
    iteratedDeriv n (fun t : ℝ => f (b,t)) x=xjet f n (b,x) := by
  induction n generalizing x with
  | zero => simp [xjet]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hc : ContinuousAt (fun t : ℝ => (b,t)) x := by fun_prop
    have hev := hc.tendsto.eventually hf.eventually_analyticAt
    have he : iteratedDeriv n (fun t : ℝ => f (b,t)) =ᶠ[nhds x]
        (fun t : ℝ => xjet f n (b,t)) := hev.mono fun t ht => ih t ht
    rw [he.deriv_eq]
    have hp : HasDerivAt (fun t : ℝ => (b,t)) (0,1) x :=
      (hasDerivAt_const x b).prodMk (hasDerivAt_id x)
    have hd : HasDerivAt (fun t : ℝ => xjet f n (b,t))
        (fderiv ℝ (xjet f n) (b,x) (0,1)) x :=
      HasFDerivAt.comp_hasDerivAt x
        ((xjet_analytic hf n).differentiableAt.hasFDerivAt) hp
    exact hd.deriv

def tcoeff (N j : ℕ) (a : ℝ) : ℝ :=
  iteratedDeriv j (fun x => lg N (a,x)) 0 / (j.factorial:ℝ)

theorem tcoeff_analytic (N j : ℕ) (a : ℝ) (ha : -1/4<a) :
    AnalyticAt ℝ (tcoeff N j) a := by
  have h := (xjet_analytic (lg_analytic N a ha) j).along_fst
  have hn : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hh := h.div (analyticAt_const (v := (j.factorial:ℝ))) hn
  apply hh.congr
  filter_upwards [eventually_gt_nhds ha] with b hb
  unfold tcoeff
  rw [xjet_eq j b 0 (lg_analytic N b hb)] <;> rfl

private theorem analytic_taylor {f : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    (fun x => f x-∑ i ∈ Finset.range n,
      (iteratedDeriv i f 0/(i.factorial:ℝ))*x^i)
      =O[atZeroPos] (fun x : ℝ => x^n) := by
  have h := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n
  have h' := h.mono (show atZeroPos≤nhds (0:ℝ) from nhdsWithin_le_nhds)
  apply h'.congr'
  · exact Eventually.of_forall fun x => by
      simp only [zero_add,FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0<x := hx
    rw [Real.norm_eq_abs,abs_of_pos hx']

theorem partial_expansion (N j : ℕ) (a : ℝ) (ha : -1/4<a) (hj : j≤N) :
    (fun x => ch07RLog a x-∑ i ∈ Finset.range (j+1), tcoeff N i a*x^i)
      =o[atZeroPos] (fun x : ℝ => x^j) := by
  have h1 := (log_error N a ha).trans_isLittleO
    ((isLittleO_pow_pow (Nat.lt_succ_of_le hj)).mono
      (show atZeroPos≤nhds (0:ℝ) from nhdsWithin_le_nhds))
  have h2 := (analytic_taylor (lg_analytic N a ha).along_snd (j+1)).trans_isLittleO
    ((isLittleO_pow_pow (Nat.lt_succ_self j)).mono
      (show atZeroPos≤nhds (0:ℝ) from nhdsWithin_le_nhds))
  apply (h1.add h2).congr
  · intro x
    unfold tcoeff
    ring
  · intro x; rfl

private theorem coeff_limit (N j : ℕ) (a : ℝ) (ha : -1/4<a) (hj : j≤N) :
    Tendsto (fun x : ℝ => (ch07RLog a x-∑ i ∈ Finset.range j,tcoeff N i a*x^i)/x^j)
      atZeroPos (nhds (tcoeff N j a)) := by
  have h := ((partial_expansion N j a ha hj).tendsto_div_nhds_zero).add_const (tcoeff N j a)
  have h' : Tendsto
      (fun x : ℝ => (ch07RLog a x-∑ i ∈ Finset.range (j+1),tcoeff N i a*x^i)/x^j
        +tcoeff N j a) atZeroPos (nhds (tcoeff N j a)) := by simpa only [zero_add] using h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0<x := hx
  rw [Finset.sum_range_succ]
  field_simp [hx'.ne'] <;> ring

private theorem extract_bounded (G : ℝ→ℝ) (c : ℕ→ℝ) (N : ℕ)
    (h : ∀ j≤N, Tendsto (fun x : ℝ => (G x-∑ i ∈ Finset.range j,c i*x^i)/x^j)
      atZeroPos (nhds (c j))) :
    ∀ j≤N, ch07CoefficientOf G j=c j := by
  have hpos : ∀ᶠ x in atZeroPos, x≠0 :=
    (show ∀ᶠ x : ℝ in atZeroPos, x∈Set.Ioi 0 from self_mem_nhdsWithin).mono
      fun x hx => ne_of_gt hx
  have hr : ∀ j≤N, ch07Residual G j =ᶠ[atZeroPos]
      (fun x : ℝ => (G x-∑ i ∈ Finset.range j,c i*x^i)/x^j) := by
    intro j
    induction j with
    | zero => intro _; exact Eventually.of_forall fun x => by simp [ch07Residual]
    | succ j ih =>
      intro hj
      have hj' : j≤N := (Nat.le_succ j).trans hj
      have he := ih hj'
      have ht : Tendsto (ch07Residual G j) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (c j)) := by
        simpa only [atZeroPos] using (h j hj').congr' he.symm
      have hl : Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (ch07Residual G j)=c j := ht.limUnder_eq
      filter_upwards [he,hpos] with x hx hnx
      rw [ch07Residual,hl]
      change (ch07Residual G j x-c j)/x=(G x-∑ i ∈ Finset.range (j+1),c i*x^i)/x^(j+1)
      rw [hx,Finset.sum_range_succ,pow_succ]
      field_simp [hnx] <;> ring
  intro j hj
  unfold ch07CoefficientOf
  have ht : Tendsto (ch07Residual G j) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (c j)) := by
    simpa only [atZeroPos] using (h j hj).congr' (hr j hj).symm
  exact ht.limUnder_eq

theorem coefficient_eq (N j : ℕ) (a : ℝ) (ha : -1/4<a) (hj : j≤N) :
    ch07CoefficientOf (ch07RLog a) j=tcoeff N j a :=
  extract_bounded (ch07RLog a) (fun j => tcoeff N j a) N
    (fun i hi => coeff_limit N i a ha hi) j hj

theorem expansion (N : ℕ) (a : ℝ) (ha : -1/4<a) :
    (fun x : ℝ => ch07RLog a x -
      ∑ j ∈ Finset.Icc 1 N,ch07CoefficientOf (ch07RLog a) j*x^j)
      =o[atZeroPos] (fun x : ℝ => x^N) := by
  have h0 : tcoeff N 0 a=0 := by simp [tcoeff,lg_at_zero N a ha]
  have he : Finset.range (N+1)=insert 0 (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
    omega
  apply (partial_expansion N N a ha le_rfl).congr
  · intro x
    rw [he,Finset.sum_insert (by simp),h0,zero_mul,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [coefficient_eq N j a ha (Finset.mem_Icc.mp hj).2]
  · intro x; rfl

/-! ## The two roots of every nonlinear coefficient. -/

private theorem zero_parameter (x : ℝ) (hx : 0<x) : ch07RLog 0 x=0 := by
  have ht : ∀ n k, tail 0 x n k=1 := by
    intro n
    cases n <;> intro k <;> simp [tail]
  have hR : R 0 x=1 := by
    unfold R
    simp only [ht,div_one]
    exact tendsto_const_nhds.limUnder_eq
  rw [ch07RLog,(p741bridge 0 x (by norm_num) hx).1,hR,ch07Leading]
  norm_num

private abbrev ordinary (x : ℝ) : ℝ :=
  RNotes.PartI.Chapter02.R (Real.exp (-x))

private theorem ordinary_bridge (x : ℝ) (hx : 0<x) :
    ordinary x=Real.exp (-x/5)*R 1 x := by
  have htail : ∀ n k, RNotes.PartI.Chapter02.cfTail (Real.exp (-x)) n k=tail 1 x n k := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      rw [RNotes.PartI.Chapter02.cfTail,tail,ih]
      have he : (Real.exp (-x))^(k+1)=Real.exp (-((k+1:ℕ):ℝ)*x) := by
        rw [← Real.rpow_natCast,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
        congr 1
        ring
      rw [he,one_mul]
  have he : (Real.exp (-x))^((1:ℝ)/5)=Real.exp (-x/5) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1 <;> ring
  apply RNotes.PartI.Chapter02.R_eq_of_tendsto
  apply ((p741tendsto 1 x (by norm_num) hx).const_mul (Real.exp (-x/5))).congr
  intro n
  unfold p741approx RNotes.PartI.Chapter02.rrApprox
  rw [htail,he]
  ring

private theorem ordinary_bounds (x : ℝ) (hx : 0<x) :
    0<ordinary x ∧ ordinary x≤Real.exp (-x/5) := by
  have hpos := p741R_pos 1 x (by norm_num) hx
  have hle : R 1 x≤1 := le_of_tendsto' (p741tendsto 1 x (by norm_num) hx)
    fun n => (RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas.approx741_bounds 1 x (by norm_num) n).2
  rw [ordinary_bridge x hx]
  exact ⟨mul_pos (Real.exp_pos _) hpos,
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le⟩

private def tau (x : ℝ) : ℂ := ((x/(2*Real.pi):ℝ):ℂ)*Complex.I

private theorem tau_im (x : ℝ) : (tau x).im=x/(2*Real.pi) := by
  simp only [tau,Complex.mul_I_im,Complex.ofReal_re]

private theorem tau_inv (x : ℝ) (hx : 0<x) :
    -1/tau x=tau (4*Real.pi^2/x) := by
  have ht : tau x≠0 := by
    intro h
    have he := congrArg Complex.im h
    rw [tau_im,Complex.zero_im] at he
    exact (div_pos hx (by positivity)).ne' he
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hxC : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  apply (div_eq_iff ht).2
  calc
    (-1:ℂ)=Complex.I*Complex.I := Complex.I_mul_I.symm
    _ = tau (4*Real.pi^2/x)*tau x := by
      unfold tau
      push_cast
      field_simp [hp,hxC] <;> ring

private theorem rrMod_tau (x : ℝ) (hx : 0<x) :
    RNotes.PartI.Chapter02.Entry_2_2_1.rrMod (tau x)=(ordinary x:ℂ) := by
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2*(Real.pi:ℂ)*Complex.I*tau x=((-x:ℝ):ℂ) := by
    unfold tau
    push_cast
    calc
      _ = (x:ℂ)*(Complex.I*Complex.I) := by field_simp [hp] <;> ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hq : RNotes.PartI.Chapter02.Entry_2_2_1.nome (tau x)=
      (Real.exp (-x):ℂ) := by
    unfold RNotes.PartI.Chapter02.Entry_2_2_1.nome
    rw [he,Complex.ofReal_exp]
  have hq0 : 0<Real.exp (-x) := Real.exp_pos _
  have hq1 : Real.exp (-x)<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have habs : |Real.exp (-x)|<1 := by simpa [abs_of_pos hq0] using hq1
  have hcast := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast (Real.exp (-x)) habs
  have hr := RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit (Real.exp (-x)) hq0 hq1
  unfold RNotes.PartI.Chapter02.Entry_2_2_1.rrMod
  rw [he,hq,← hcast]
  change _=(RNotes.PartI.Chapter02.R (Real.exp (-x)):ℂ)
  rw [hr,Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_def_of_pos hq0,Real.log_exp,Complex.ofReal_exp]
  push_cast
  congr 1 <;> ring

private abbrev phi : ℝ := RNotes.PartI.Chapter02.Entry_2_2_1.gold

private theorem phi_pos : 0<phi := by
  unfold phi RNotes.PartI.Chapter02.Entry_2_2_1.gold
  positivity

private theorem phi_leading : phi*leadingFactor 1=1 := by
  unfold phi RNotes.PartI.Chapter02.Entry_2_2_1.gold leadingFactor
  norm_num only [mul_one]
  field_simp [show 1+Real.sqrt (1+4*1)≠0 by positivity] <;> norm_num

private theorem inversion_real (x : ℝ) (hx : 0<x) :
    ordinary (4*Real.pi^2/x)*(phi+ordinary x)=1-phi*ordinary x := by
  have hy : 0<4*Real.pi^2/x := by positivity
  have him : 0<(tau x).im := by rw [tau_im]; positivity
  have h := RNotes.PartI.Chapter02.Entry_2_2_1.RRModInversion_axiom (tau x) him
  rw [tau_inv x hx,rrMod_tau _ hy,rrMod_tau x hx] at h
  exact_mod_cast h

private theorem ordinary_error_bound (x : ℝ) (hx : 0<x) :
    |ordinary x-leadingFactor 1| ≤
      ((phi+1)/phi)*Real.exp (-(4*Real.pi^2/x)/5) := by
  let y := 4*Real.pi^2/x
  have hy : 0<y := by dsimp [y]; positivity
  have hr := ordinary_bounds x hx
  have hv := ordinary_bounds y hy
  have hr1 : ordinary x≤1 := hr.2.trans
    (Real.exp_le_one_iff.mpr (by linarith))
  have he : ordinary x-leadingFactor 1= -(ordinary y*(phi+ordinary x))/phi := by
    apply (eq_div_iff phi_pos.ne').2
    have h := inversion_real x hx
    change ordinary y*(phi+ordinary x)=1-phi*ordinary x at h
    linear_combination h-phi_leading
  rw [he,abs_div,abs_neg,abs_of_pos phi_pos,abs_of_pos (mul_pos hv.1 (add_pos phi_pos hr.1))]
  have hh := mul_le_mul hv.2 (show phi+ordinary x≤phi+1 by linarith)
    (add_pos phi_pos hr.1).le (Real.exp_pos _).le
  change ordinary y*(phi+ordinary x)/phi≤((phi+1)/phi)*Real.exp (-y/5)
  calc
    _ ≤ Real.exp (-y/5)*(phi+1)/phi := div_le_div_of_nonneg_right hh phi_pos.le
    _ = _ := by ring

private theorem exp_flat (n : ℕ) :
    (fun x : ℝ => Real.exp (-(4*Real.pi^2/x)/5))
      =o[atZeroPos] (fun x : ℝ => x^n) := by
  have hpos : 0<4*Real.pi^2/5 := by positivity
  have h := (_root_.isLittleO_exp_neg_mul_rpow_atTop hpos (-(n:ℝ))).comp_tendsto
    (show Tendsto (fun x : ℝ => x⁻¹) atZeroPos atTop from tendsto_inv_nhdsGT_zero)
  apply h.congr'
  · exact Eventually.of_forall fun x => by
      dsimp only [Function.comp_apply]
      congr 1
      ring
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0<x := hx
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (inv_nonneg.mpr hx'.le),Real.rpow_natCast,inv_pow,inv_inv]

private theorem ordinary_flat (n : ℕ) :
    (fun x : ℝ => ordinary x-leadingFactor 1)=o[atZeroPos] (fun x : ℝ => x^n) := by
  have hO : (fun x : ℝ => ordinary x-leadingFactor 1)=O[atZeroPos]
      (fun x : ℝ => Real.exp (-(4*Real.pi^2/x)/5)) := by
    apply IsBigO.of_bound ((phi+1)/phi)
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      ordinary_error_bound x (show 0<x from hx)
  exact hO.trans_isLittleO (exp_flat n)

theorem one_parameter_flat (n : ℕ) :
    (fun x : ℝ => ch07RLog 1 x-x/5)=o[atZeroPos] (fun x : ℝ => x^n) := by
  have h0 : Tendsto (fun x => ordinary x-leadingFactor 1) atZeroPos (nhds 0) := by
    apply (isLittleO_one_iff ℝ).1
    simpa only [pow_zero] using ordinary_flat 0
  have ht : Tendsto ordinary atZeroPos (nhds (leadingFactor 1)) := by
    simpa only [sub_add_cancel,zero_add] using h0.add_const (leadingFactor 1)
  have hlog := (Real.hasDerivAt_log (lead_pos 1).ne').isBigO_sub.comp_tendsto ht
  have h := hlog.trans_isLittleO (ordinary_flat n)
  apply h.congr'
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0<x := hx
    have hr := p741R_pos 1 x (by norm_num) hx'
    change Real.log (ordinary x)-Real.log (leadingFactor 1)=ch07RLog 1 x-x/5
    rw [ordinary_bridge x hx',Real.log_mul (Real.exp_pos _).ne' hr.ne',Real.log_exp,
      ch07RLog,(p741bridge 1 x (by norm_num) hx').1]
    change _=Real.log (R 1 x/leadingFactor 1)-x/5
    rw [Real.log_div hr.ne' (lead_pos 1).ne']
    ring
  · exact EventuallyEq.rfl

private theorem affine_coeff_zero (G : ℝ→ℝ) (k : ℝ)
    (h : ∀ j : ℕ, (fun x : ℝ => G x-k*x)=o[atZeroPos] (fun x : ℝ => x^j))
    (n : ℕ) (hn : 2≤n) : ch07CoefficientOf G n=0 := by
  let c : ℕ→ℝ := fun j => if j=1 then k else 0
  have hlim (j : ℕ) :
      Tendsto (fun x : ℝ => (G x-∑ i ∈ Finset.range j,c i*x^i)/x^j)
        atZeroPos (nhds (c j)) := by
    have hT := (h j).tendsto_div_nhds_zero
    by_cases hj0 : j=0
    · subst j
      have hT' : Tendsto (fun x => G x-k*x) atZeroPos (nhds 0) := by
        simpa only [pow_zero,div_one] using hT
      have ht : Tendsto (fun x : ℝ => k*x) atZeroPos (nhds 0) := by
        have h := (tendsto_id : Tendsto (fun x : ℝ => x) (nhds 0) (nhds 0)).mono_left
          (show atZeroPos≤nhds 0 from nhdsWithin_le_nhds)
        simpa only [id_eq,mul_zero] using h.const_mul k
      have hh := hT'.add ht
      simpa [c,sub_add_cancel] using hh
    · by_cases hj1 : j=1
      · subst j
        have ht := hT.add_const k
        have ht' : Tendsto (fun x : ℝ => (G x-k*x)/x+k) atZeroPos (nhds k) := by
          simpa only [pow_one,zero_add] using ht
        rw [show c 1=k by simp [c]]
        apply ht'.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : 0<x := hx
        simp only [Finset.range_one,Finset.sum_singleton,c,Nat.zero_ne_one,if_false,zero_mul,sub_zero,pow_one]
        field_simp [hx'.ne'] <;> ring
      · have hj : 1<j := by omega
        have hs (x : ℝ) : (∑ i ∈ Finset.range j,c i*x^i)=k*x := by
          rw [Finset.sum_eq_single 1]
          · simp [c]
          · intro i hi hne
            simp [c,hne]
          · intro hnot
            exact (hnot (Finset.mem_range.mpr hj)).elim
        rw [show c j=0 by simp [c,hj1]]
        exact hT.congr fun x => by rw [hs]
  have he := extract_bounded G c n (fun j _ => hlim j) n le_rfl
  simpa [c,show n≠1 by omega] using he

theorem coefficient_zero_at_zero (n : ℕ) (hn : 2≤n) :
    ch07CoefficientOf (ch07RLog 0) n=0 := by
  apply affine_coeff_zero (ch07RLog 0) 0 _ n hn
  intro j
  have hz : (fun _ : ℝ => (0:ℝ)) =o[atZeroPos] (fun x : ℝ => x^j) :=
    isLittleO_zero _ _
  apply hz.congr'
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [zero_parameter x (show 0<x from hx),zero_mul,sub_zero]
  · exact EventuallyEq.rfl

theorem coefficient_zero_at_one (n : ℕ) (hn : 2≤n) :
    ch07CoefficientOf (ch07RLog 1) n=0 := by
  apply affine_coeff_zero (ch07RLog 1) (1/5) _ n hn
  intro j
  apply (one_parameter_flat j).congr
  · intro x; ring
  · intro x; rfl

/-- The cofactor extends continuously through both removable singularities. -/
theorem factor (n : ℕ) (hn : 2≤n) :
    ∃ d : ℝ→ℝ, ContinuousOn d (Set.Ioi (-1/4)) ∧
      ∀ a : ℝ, -1/4<a →
        ch07CoefficientOf (ch07RLog a) n=a*(1-a)*d a := by
  let c := tcoeff n n
  have hc (a : ℝ) (ha : -1/4<a) : AnalyticAt ℝ c a := tcoeff_analytic n n a ha
  have hc0 : c 0=0 :=
    (coefficient_eq n n 0 (by norm_num) le_rfl).symm.trans (coefficient_zero_at_zero n hn)
  have hc1 : c 1=0 :=
    (coefficient_eq n n 1 (by norm_num) le_rfl).symm.trans (coefficient_zero_at_one n hn)
  let g := dslope c 0
  let d := fun a : ℝ => -dslope g 1 a
  have hg (a : ℝ) : a*g a=c a := by
    simpa only [g,sub_zero,smul_eq_mul,hc0] using sub_smul_dslope c 0 a
  have hg1 : g 1=0 := by simpa only [one_mul,hc1] using hg 1
  have hgcont (a : ℝ) (ha : -1/4<a) : ContinuousAt g a := by
    by_cases h : a=0
    · subst a
      exact continuousAt_dslope_same.2 (hc 0 (by norm_num)).differentiableAt
    · exact (continuousAt_dslope_of_ne h).2 (hc a ha).continuousAt
  have hgdiff : DifferentiableAt ℝ g 1 :=
    (differentiableAt_dslope_of_ne (by norm_num : (1:ℝ)≠0)).2
      (hc 1 (by norm_num)).differentiableAt
  refine ⟨d,?_,?_⟩
  · intro a ha
    have h : ContinuousAt (dslope g 1) a := by
      by_cases he : a=1
      · subst a; exact continuousAt_dslope_same.2 hgdiff
      · exact (continuousAt_dslope_of_ne he).2 (hgcont a ha)
    exact h.neg.continuousWithinAt
  · intro a ha
    rw [coefficient_eq n n a ha le_rfl]
    have hd : (a-1)*dslope g 1 a=g a := by
      simpa only [smul_eq_mul,hg1,sub_zero] using sub_smul_dslope g 1 a
    change c a=a*(1-a)*d a
    rw [← hg a,← hd]
    unfold d
    ring

end
end RamanujanLostNotebook.PartI.Entry741AllOrders


