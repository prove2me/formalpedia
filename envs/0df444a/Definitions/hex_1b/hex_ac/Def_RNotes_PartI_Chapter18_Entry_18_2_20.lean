-- Prove2me | Definitions.hex_1b.hex_ac.Def_RNotes_PartI_Chapter18_Entry_18_2_20
-- name    : RNotes_PartI_Chapter18_Entry_18_2_20
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T14:38:49.412097+00:00
-- url     : https://prove2.me/theorems/1bacdc84-af52-50a7-a611-4585e0d011f7
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_20
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_20` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 50 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_20 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Definitions.hex_26.hex_23.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAnalytic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.20

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.20.
The statement is the proposition `RNotes.PartI.Chapter18.entry20` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_20

open RNotes RNotes.PartI.Chapter18


open Filter
open scoped Topology BigOperators
open RNotes.PartII.Chapter03.RamanujanOnePsiOne
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

noncomputable section

local notation "QP" => qPochhammerInfinity

private lemma disk_pow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma disk_sub_ne (z : ℂ) (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hz
  exact (lt_irrefl _ hz)

private lemma norm_of_cube_one (a : ℂ) (ha : a ^ 3 = 1) : ‖a‖ = 1 := by
  have h : ‖a‖ ^ 3 = 1 := by rw [← norm_pow, ha, norm_one]
  have hm : (‖a‖ - 1) * (‖a‖ ^ 2 + ‖a‖ + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hm with h0 | h0
  · linarith
  · nlinarith [norm_nonneg a, sq_nonneg ‖a‖]

private lemma third_roots :
    ∃ w v : ℂ, w + v = -1 ∧ w * v = 1 ∧
      ‖w‖ = 1 ∧ ‖v‖ = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num : 0 < 2)
  let w : ℂ := (r - 1) / 2
  let v : ℂ := -1 - w
  have hw : w ^ 2 + w + 1 = 0 := by
    dsimp [w]
    linear_combination (1 / 4 : ℂ) * hr
  have hv : v ^ 2 + v + 1 = 0 := by
    change (-1 - w) ^ 2 + (-1 - w) + 1 = 0
    linear_combination hw
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hv3 : v ^ 3 = 1 := by linear_combination (v - 1) * hv
  refine ⟨w, v, ?_, ?_, norm_of_cube_one w hw3, norm_of_cube_one v hv3⟩
  · change w + (-1 - w) = -1
    ring
  · change w * (-1 - w) = 1
    linear_combination -hw

private lemma cyclo_pair (w v x : ℂ) (hs : w + v = -1) (hp : w * v = 1) :
    (1 - w * x) * (1 - v * x) = 1 + x + x ^ 2 := by
  calc
    _ = 1 - (w + v) * x + (w * v) * x ^ 2 := by ring
    _ = _ := by rw [hs, hp]; ring

private lemma cubic_product (a Q w v : ℂ) (hQ : ‖Q‖ < 1)
    (hs : w + v = -1) (hp : w * v = 1) :
    QP a Q * QP (w * a) Q * QP (v * a) Q = QP (a ^ 3) (Q ^ 3) := by
  have h1 := (qPochhammer_converges a Q hQ).multipliable
  have h2 := (qPochhammer_converges (w * a) Q hQ).multipliable
  have h3 := (qPochhammer_converges (v * a) Q hQ).multipliable
  simp only [qPochhammerInfinity]
  rw [← h1.tprod_mul h2, ← (h1.mul h2).tprod_mul h3]
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor]
  rw [show w * a * Q ^ n = w * (a * Q ^ n) by ring,
      show v * a * Q ^ n = v * (a * Q ^ n) by ring, mul_assoc,
      cyclo_pair w v (a * Q ^ n) hs hp,
      show (Q ^ 3) ^ n = (Q ^ n) ^ 3 by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
  ring

private lemma shift_ratio (a Q : ℂ) (n : ℕ)
    (hD : Upstream.finiteQPoch (a * Q) Q n ≠ 0)
    (hf : 1 - a * Q ^ n ≠ 0) :
    Upstream.finiteQPoch a Q n / Upstream.finiteQPoch (a * Q) Q n =
      (1 - a) / (1 - a * Q ^ n) := by
  apply (div_eq_div_iff hD hf).2
  linear_combination -(finiteQPoch_parameter_shift a Q n)

private def modThree : Fin 3 × ℕ ≃ ℕ where
  toFun x := 3*x.2+x.1.val
  invFun n := (⟨n%3,Nat.mod_lt _ (by decide)⟩,n/3)
  left_inv x := by
    rcases x with ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (3*n+i.val)%3=i.val
      omega
    · change (3*n+i.val)/3=n
      omega
  right_inv n := by
    change 3*(n/3)+n%3=n
    omega


private abbrev C (n : ℕ) : ℂ := (chi3 n : ℂ)
private def E (q : ℂ) : ℂ := QP q q

private lemma chi_bound (n : ℕ) : ‖C n‖ ≤ 1 := by
  unfold C chi3
  split_ifs <;> norm_num

private lemma unit_disk_mul {a q : ℂ} (ha : ‖a‖ = 1) (hq : ‖q‖ < 1)
    (n : ℕ) : ‖a*q^(n+1)‖ < 1 := by
  rw [norm_mul,ha,one_mul]
  exact disk_pow q hq _ (by omega)

private lemma den_lower (a q : ℂ) (ha : ‖a‖ = 1) (hq : ‖q‖ < 1) (n : ℕ) :
    1-‖q‖ ≤ ‖1-a*q^(n+1)‖ := by
  have hpow : ‖q‖^(n+1) ≤ ‖q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  have h := norm_sub_norm_le (1:ℂ) (a*q^(n+1))
  rw [norm_one,norm_mul,ha,one_mul,norm_pow] at h
  linarith

private def ft (a q z : ℂ) (n : ℕ) : ℂ :=
  z^(n+1)/(1-a*q^(n+1))

private def F (a q z : ℂ) : ℂ := ∑' n : ℕ, ft a q z n

private lemma ft_bound (a q z : ℂ) (ha : ‖a‖=1) (hq : ‖q‖<1)
    {r : ℝ} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖ft a q z n‖ ≤ r^(n+1)/(1-‖q‖) := by
  rw [ft,norm_div,norm_pow]
  calc
    _ ≤ ‖z‖^(n+1)/(1-‖q‖) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq)
        (den_lower a q ha hq n)
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (sub_nonneg.mpr hq.le)

private lemma ft_major (q : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => r^(n+1)/(1-‖q‖)) := by
  have h := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr)
  simpa only [div_eq_mul_inv] using h.mul_right (1-‖q‖)⁻¹

private lemma ft_summable (a q z : ℂ) (ha : ‖a‖=1) (hq : ‖q‖<1) (hz : ‖z‖<1) :
    Summable (ft a q z) :=
  (ft_major q (norm_nonneg z) hz).of_norm_bounded (ft_bound a q z ha hq le_rfl)

private lemma F_cont (a q z : ℂ) (ha : ‖a‖=1) (hq : ‖q‖<1) (hz : ‖z‖<1) :
    ContinuousAt (F a q) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
  change Tendsto (fun t : ℂ => ∑' n : ℕ, ft a q t n) (𝓝 z)
    (𝓝 (∑' n : ℕ, ft a q z n))
  apply tendsto_tsum_of_dominated_convergence (ft_major q hr0 hr)
  · intro n
    have h : ContinuousAt (fun t : ℂ => ft a q t n) z := by
      unfold ft
      fun_prop
    exact h.tendsto
  · have he : ∀ᶠ t : ℂ in 𝓝 z, t ∈ Metric.ball 0 r :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,dist_zero_right] using hzr)
    filter_upwards [he] with t ht
    intro n
    have ht' : ‖t‖ < r := by simpa [Metric.mem_ball,dist_zero_right] using ht
    exact ft_bound a q t ha hq ht'.le n

private lemma inverse_root (w v : ℂ) (hp : w*v=1) : w ≠ 0 ∧ v ≠ 0 ∧ w⁻¹=v := by
  have hw : w ≠ 0 := by intro h; simp [h] at hp
  have hv : v ≠ 0 := by intro h; simp [h] at hp
  refine ⟨hw,hv,?_⟩
  rw [inv_eq_one_div]
  apply (div_eq_iff hw).2
  rw [mul_comm,hp]

private lemma q_div_root (q w v : ℂ) (hp : w*v=1) : q/w=v*q := by
  obtain ⟨hw,hv,hi⟩ := inverse_root w v hp
  rw [div_eq_mul_inv,hi,mul_comm]

private lemma q_div_root_mul (q w v z : ℂ) (hp : w*v=1) :
    q/(w*z)=v*(q/z) := by
  obtain ⟨hw,hv,hi⟩ := inverse_root w v hp
  simp only [div_eq_mul_inv,mul_inv_rev,hi]
  ring

private lemma root_squares (w v : ℂ) (hs : w+v = -1) (hp : w*v=1) :
    w^2=v ∧ v^2=w ∧ w^3=1 ∧ v^3=1 := by
  have hw2 : w^2+w+1=0 := by linear_combination w*hs-hp
  have hv2 : v^2+v+1=0 := by linear_combination v*hs-hp
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination hw2-hs
  · linear_combination hv2-hs
  · linear_combination (w-1)*hw2
  · linear_combination (v-1)*hv2

private lemma root_ne_one (w v : ℂ) (hs : w+v = -1) (hp : w*v=1) : w ≠ 1 := by
  intro h
  rw [h] at hs hp
  simp only [one_mul] at hp
  rw [hp] at hs
  norm_num at hs

private def G (q w v z : ℂ) : ℂ :=
  1+(1-w)*z/(1-z)+(1-w)*w*F w q (q*z)+(1-v)*F v q (q/z)

private def P (q w z : ℂ) : ℂ :=
  E q^2*(1-w)*thetaPair212 q (w*z)/(thetaPair212 q w*thetaPair212 q z)

private lemma pair_root (q w v : ℂ) (hq : ‖q‖<1) (hp : w*v=1) :
    thetaPair212 q w = (1-w)*QP (w*q) q*QP (v*q) q := by
  change QP w q*QP (q/w) q = _
  rw [qPochhammerInfinity_one_step w q hq,q_div_root q w v hp]

private lemma P_eq (q w v z : ℂ) (hq : ‖q‖<1)
    (hs : w+v= -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1)
    (hz : ‖z‖<1) (hz' : ‖q/z‖<1) :
    productValue w (w*q) q z = P q w z := by
  obtain ⟨hw0,hv0,_⟩ := inverse_root w v hp
  have hBA : w*q/w=q := by field_simp [hw0]
  have hBAz : w*q/(w*z)=q/z := by
    by_cases hz0 : z=0
    · simp [hz0]
    · field_simp [hw0,hz0]
  have hwq : ‖w*q‖<1 := by simpa [norm_mul,hw] using hq
  have hvq : ‖v*q‖<1 := by simpa [norm_mul,hv] using hq
  have h1 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hwq hq
  have h2 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hvq hq
  have h3 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hz hq
  have h4 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hz' hq
  have h5 : 1-w ≠ 0 := sub_ne_zero.mpr (root_ne_one w v hs hp).symm
  unfold productValue P E
  rw [hBA,hBAz,q_div_root q w v hp,pair_root q w v hq hp]
  change QP q q*QP q q*QP (w*z) q*QP (q/(w*z)) q/
    (QP (w*q) q*QP (v*q) q*QP z q*QP (q/z) q) =
    (QP q q)^2*(1-w)*(QP (w*z) q*QP (q/(w*z)) q)/
      (((1-w)*QP (w*q) q*QP (v*q) q)*(QP z q*QP (q/z) q))
  field_simp [h1,h2,h3,h4,h5] <;> ring

/-- Subtract the constant coefficient tail before using the boundary z=w. -/
private lemma annulus (q w v z : ℂ) (hq : ‖q‖<1) (hq0 : q≠0)
    (hs : w+v= -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1)
    (hz0 : z≠0) (hz : ‖z‖<1) (hz' : ‖q/z‖<1) : G q w v z=P q w z := by
  obtain ⟨hw0,hv0,_⟩ := inverse_root w v hp
  have hBAz : w*q/(w*z)=q/z := by field_simp [hw0,hz0]
  have hQB : q/(w*q)=v := by
    apply (div_eq_iff (mul_ne_zero hw0 hq0)).2
    calc
      _ = (w*v)*q := by rw [hp,one_mul]
      _ = _ := by ring
  have hwq : ‖w*q‖<1 := by simpa [norm_mul,hw] using hq
  have hvq : ‖v*q‖<1 := by simpa [norm_mul,hv] using hq
  have hdom : Domain w (w*q) q z :=
    ⟨hq,hz,by rw [hBAz]; exact hz',hw0,mul_ne_zero hw0 hq0,hq0,hz0⟩
  have hden : DenominatorAdmissible w (w*q) q := by
    constructor
    · exact finiteQPoch_ne_zero_of_norm_lt_one _ _ hwq hq
    · rw [q_div_root q w v hp]
      exact finiteQPoch_ne_zero_of_norm_lt_one _ _ hvq hq
  have hpos := positiveTerm_summable hdom hden
  have hneg := negativeTerm_summable hdom hden
  have hzq : ‖q*z‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans_lt hq
  have hgeom : Summable (fun n : ℕ => z^n) := summable_geometric_of_norm_lt_one hz
  have hgshift : Summable (fun n : ℕ => z^(n+1)) := (summable_nat_add_iff 1).mpr hgeom
  have hg : Summable (fun n : ℕ => (1-w)*z^(n+1)) := Summable.mul_left (1-w) hgshift
  have hc := (ft_summable w q (q*z) hw hq hzq).mul_left ((1-w)*w)
  have hpterm (n : ℕ) : positiveTerm w (w*q) q z (n+1) =
      (1-w)*z^(n+1)+(1-w)*w*ft w q (q*z) n := by
    have hn := disk_sub_ne _ (unit_disk_mul hw hq n)
    unfold positiveTerm ft
    rw [shift_ratio w q (n+1) (hden.1 _) hn,mul_pow]
    field_simp [hn] <;> ring
  have hnterm (n : ℕ) : negativeTerm w (w*q) q z n =
      (1-v)*ft v q (q/z) n := by
    have hn := disk_sub_ne _ (unit_disk_mul hv hq n)
    unfold negativeTerm ft
    rw [hQB,q_div_root q w v hp,hBAz,
      shift_ratio v q (n+1) (finiteQPoch_ne_zero_of_norm_lt_one _ _ hvq hq _) hn]
    ring
  have hP0 : positiveTerm w (w*q) q z 0=1 := by
    simp [positiveTerm,Upstream.finiteQPoch_zero]
  have hpSum : positiveSeries w (w*q) q z =
      1+(1-w)*z/(1-z)+(1-w)*w*F w q (q*z) := by
    unfold positiveSeries
    rw [hpos.tsum_eq_zero_add,hP0]
    simp_rw [hpterm]
    rw [hg.tsum_add hc]
    have he : (∑' n : ℕ, (1-w)*z^(n+1))=(1-w)*z/(1-z) := by
      calc
        _ = ∑' n : ℕ, ((1-w)*z)*z^n := by
          apply tsum_congr
          intro n
          rw [pow_succ]
          ring
        _ = _ := by rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hz]; ring
    rw [he,tsum_mul_left]
    unfold F
    ring
  have hnSum : negativeSeries w (w*q) q z=(1-v)*F v q (q/z) := by
    unfold negativeSeries F
    simp_rw [hnterm]
    rw [tsum_mul_left]
  have h := onePsiOne hdom hden
  rw [hpSum,hnSum,P_eq q w v z hq hs hp hw hv hz hz'] at h
  exact h

/-- The regularized series and product are continuous at w, although the
original positive 1ψ1 series at z=w is not summable. -/
private lemma boundary (q w v : ℂ) (hq : ‖q‖<1) (hq0 : q≠0)
    (hs : w+v= -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1) :
    G q w v w=P q w w := by
  obtain ⟨hw0,hv0,_⟩ := inverse_root w v hp
  have hw1 := root_ne_one w v hs hp
  have hwq : ‖w*q‖<1 := by simpa [norm_mul,hw] using hq
  have hvq : ‖v*q‖<1 := by simpa [norm_mul,hv] using hq
  have hwq' : ‖q*w‖<1 := by simpa [mul_comm] using hwq
  have hqw : ‖q/w‖<1 := by rw [q_div_root q w v hp]; exact hvq
  have hB : thetaPair212 q w ≠ 0 := by
    rw [pair_root q w v hq hp]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hw1.symm)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hwq hq))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hvq hq)
  have hc1 : ContinuousAt (fun z : ℂ => q*z) w := by fun_prop
  have hc2 : ContinuousAt (fun z : ℂ => q/z) w :=
    continuousAt_const.div continuousAt_id hw0
  have hc3 : ContinuousAt (fun z : ℂ => (1-w)*z/(1-z)) w :=
    (continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hw1.symm)
  have hG : ContinuousAt (G q w v) w := by
    unfold G
    exact ((continuousAt_const.add hc3).add
      (continuousAt_const.mul ((F_cont w q (q*w) hw hq hwq').comp hc1))).add
      (continuousAt_const.mul ((F_cont v q (q/w) hv hq hqw).comp hc2))
  have hc4 : ContinuousAt (fun z : ℂ => w*z) w := by fun_prop
  have hP : ContinuousAt (P q w) w := by
    unfold P
    exact (continuousAt_const.mul
      ((thetaPair_differentiableAt212 q (w*w) hq (mul_ne_zero hw0 hw0)).continuousAt.comp hc4)).div
      (continuousAt_const.mul (thetaPair_differentiableAt212 q w hq hw0).continuousAt)
      (mul_ne_zero hB hB)
  let l : Filter ℝ := 𝓝[Set.Iio (1:ℝ)] 1
  haveI : l.NeBot := nhdsWithin_Iio_neBot le_rfl
  have ht : Tendsto (fun t : ℝ => (t:ℂ)*w) l (𝓝 w) := by
    have h : Tendsto (fun t : ℝ => (t:ℂ)) l (𝓝 (1:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [one_mul] using h.mul_const w
  have he : ∀ᶠ t : ℝ in l, ‖q‖<t ∧ t<1 := by
    filter_upwards [(eventually_gt_nhds hq).filter_mono
      (show l ≤ 𝓝 (1:ℝ) from nhdsWithin_le_nhds),
      (show Set.Iio (1:ℝ) ∈ l from self_mem_nhdsWithin)] with t ht1 ht2
    exact ⟨ht1,ht2⟩
  have hev : (fun t : ℝ => G q w v ((t:ℂ)*w)) =ᶠ[l]
      (fun t : ℝ => P q w ((t:ℂ)*w)) := by
    filter_upwards [he] with t ht1
    have ht0 : 0<t := (norm_nonneg q).trans_lt ht1.1
    have htz : (t:ℂ)*w≠0 := mul_ne_zero (by exact_mod_cast (ne_of_gt ht0)) hw0
    have hn : ‖(t:ℂ)*w‖=t := by
      rw [norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    apply annulus q w v _ hq hq0 hs hp hw hv htz
    · rw [hn]; exact ht1.2
    · rw [norm_div,hn]
      exact (div_lt_one ht0).2 ht1.1
  exact tendsto_nhds_unique (hG.tendsto.comp ht)
    ((hP.tendsto.comp ht).congr' hev.symm)

/-- Normalization of the boundary value: the product is the cubic Euler
quotient and the series has a constant term plus two absolutely summable tails. -/
private lemma normalized (q w v : ℂ) (hq : ‖q‖<1) (hq0 : q≠0)
    (hs : w+v= -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1) :
    E q^3/E (q^3) = 1+(1-v)*F w q (q*w)+(1-w)*F v q (q*v) := by
  obtain ⟨hw2,hv2,hw3,hv3⟩ := root_squares w v hs hp
  obtain ⟨hw0,hv0,_⟩ := inverse_root w v hp
  have hw1 := root_ne_one w v hs hp
  have hwq : ‖w*q‖<1 := by simpa [norm_mul,hw] using hq
  have hvq : ‖v*q‖<1 := by simpa [norm_mul,hv] using hq
  have h1 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hwq hq
  have h2 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hvq hq
  have h3 : 1-w≠0 := sub_ne_zero.mpr hw1.symm
  have hE : E q≠0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq hq
  have hq3 := disk_pow q hq 3 (by decide)
  have hE3 : E (q^3)≠0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq3 hq3
  have hprod : E q*QP (w*q) q*QP (v*q) q=E (q^3) :=
    cubic_product q q w v hq hs hp
  have hP : (-w)*P q w w=E q^3/E (q^3) := by
    unfold P
    rw [show w*w=v by rw [← pow_two,hw2],
      pair_root q w v hq hp,pair_root q v w hq (by rwa [mul_comm])]
    have hc : (-w)*(1-v)=1-w := by
      calc
        _ = w*v-w := by ring
        _ = _ := by rw [hp]
    calc
      _ = ((-w)*(1-v))*E q^2*(1-w)*(QP (v*q) q*QP (w*q) q)/
          (((1-w)*QP (w*q) q*QP (v*q) q)^2) := by ring
      _ = E q^2/(QP (w*q) q*QP (v*q) q) := by
        rw [hc]
        field_simp [h1,h2,h3] <;> ring
      _ = _ := by
        apply (div_eq_div_iff (mul_ne_zero h1 h2) hE3).2
        linear_combination -(E q^2)*hprod
  have hG : (-w)*G q w v w =
      1+(1-v)*F w q (q*w)+(1-w)*F v q (q*v) := by
    unfold G
    rw [q_div_root q w v hp,show v*q=q*v by ring]
    have hcancel : (1-w)*w/(1-w)=w := by field_simp [h3]
    rw [hcancel]
    have hc0 : (-w)*(1+w)=1 := by linear_combination -hw2-hs
    have hc1 : (-w)*(1-w)*w=1-v := by linear_combination hw3-hw2
    have hc2 : (-w)*(1-v)=1-w := by linear_combination hp
    calc
      _ = (-w)*(1+w)+((-w)*(1-w)*w)*F w q (q*w)+
          ((-w)*(1-v))*F v q (q*v) := by ring
      _ = _ := by rw [hc0,hc1,hc2]
  calc
    _ = (-w)*P q w w := hP.symm
    _ = (-w)*G q w v w := by rw [boundary q w v hq hq0 hs hp hw hv]
    _ = _ := hG

private lemma pow_mod_three (a : ℂ) (ha : a^3=1) (n : ℕ) : a^n=a^(n%3) := by
  calc
    _ = a^(n%3+3*(n/3)) := by congr 1; omega
    _ = _ := by rw [pow_add,pow_mul,ha,one_pow,mul_one]

private lemma char_roots (w v : ℂ) (hs : w+v= -1) (hp : w*v=1) (n : ℕ) :
    (w-v)*(v^n-w^n)=3*C n := by
  obtain ⟨hw2,hv2,hw3,hv3⟩ := root_squares w v hs hp
  have hsq : (w-v)^2=(-3:ℂ) := by
    calc
      _ = (w+v)^2-4*(w*v) := by ring
      _ = _ := by rw [hs,hp]; norm_num
  rw [pow_mod_three w hw3,pow_mod_three v hv3]
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with hn|hn|hn
  · simp [C,chi3,hn]
  · simp only [C,chi3,hn,pow_one]
    norm_num <;> linear_combination -hsq
  · simp only [C,chi3,hn,hw2,hv2]
    norm_num <;> linear_combination hsq

private lemma coeff_roots (w v : ℂ) (hs : w+v= -1) (hp : w*v=1) (n m : ℕ) :
    (1-v)*w^(n+1)*w^m+(1-w)*v^(n+1)*v^m=3*C (n+m+2) := by
  obtain ⟨hw2,hv2,_,_⟩ := root_squares w v hs hp
  have h1 : (v-w)*w=1-v := by linear_combination -hw2+hp
  have h2 : (w-v)*v=1-w := by linear_combination -hv2+hp
  calc
    _ = (v-w)*w^(n+m+2)+(w-v)*v^(n+m+2) := by
      rw [show n+m+2=(n+1)+m+1 by omega]
      simp only [pow_add,pow_one]
      linear_combination (w^n*w*w^m)*(-h1)+(v^n*v*v^m)*(-h2)
    _ = _ := by
      rw [← char_roots w v hs hp]
      ring

private def K (q : ℂ) (p : ℕ×ℕ) : ℂ :=
  C (p.1+p.2+2)*q^((p.1+1)*(p.2+1))

private def J (n : ℕ) : ℂ := if n%3=0 then 3 else 0

private def T (q : ℂ) (p : ℕ×ℕ) : ℂ :=
  C (p.1+1)*(J (p.2+1)-1)*q^((p.1+1)*(p.2+1))

private def S (q : ℂ) : ℂ :=
  ∑' n : ℕ, C (n+1)*q^(n+1)/(1-q^(n+1))

private lemma coeff_summable (q : ℂ) (hq : ‖q‖<1) (c : ℕ×ℕ → ℂ) (M : ℝ)
    (hc : ∀ p, ‖c p‖≤M) :
    Summable (fun p : ℕ×ℕ => c p*q^((p.1+1)*(p.2+1))) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hb : Summable (fun p : ℕ×ℕ => ‖q‖^p.1*‖q‖^p.2) :=
    hg.mul_of_nonneg hg (fun _ => pow_nonneg (norm_nonneg q) _)
      (fun _ => pow_nonneg (norm_nonneg q) _)
  apply (hb.mul_left M).of_norm_bounded
  intro p
  have hm : 0≤M := (norm_nonneg _).trans (hc p)
  have he : p.1+p.2≤(p.1+1)*(p.2+1) := by
    rw [Nat.add_mul,Nat.mul_add,one_mul,mul_one]
    omega
  rw [norm_mul,norm_pow]
  calc
    _ ≤ M*‖q‖^((p.1+1)*(p.2+1)) :=
      mul_le_mul_of_nonneg_right (hc p) (by positivity)
    _ ≤ M*(‖q‖^p.1*‖q‖^p.2) := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le he) hm

private lemma K_sum (q : ℂ) (hq : ‖q‖<1) : Summable (K q) :=
  coeff_summable q hq _ 1 (fun p => chi_bound (p.1+p.2+2))

private lemma T_sum (q : ℂ) (hq : ‖q‖<1) : Summable (T q) := by
  apply coeff_summable q hq _ 2
  intro p
  rw [norm_mul]
  have hj : ‖J (p.2+1)-1‖≤2 := by unfold J; split_ifs <;> norm_num
  calc
    _ ≤ 1*2 := mul_le_mul (chi_bound _) hj (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

private lemma K_row (q w v : ℂ) (hq : ‖q‖<1) (hs : w+v= -1) (hp : w*v=1)
    (hw : ‖w‖=1) (hv : ‖v‖=1) (n : ℕ) :
    (∑' m : ℕ, 3*K q (n,m)) =
      (1-v)*ft w q (q*w) n+(1-w)*ft v q (q*v) n := by
  have h1 := (hasSum_geometric_of_norm_lt_one (unit_disk_mul hw hq n)).mul_left
    ((1-v)*(q*w)^(n+1))
  have h2 := (hasSum_geometric_of_norm_lt_one (unit_disk_mul hv hq n)).mul_left
    ((1-w)*(q*v)^(n+1))
  have h := h1.add h2
  have he : (1-v)*ft w q (q*w) n+(1-w)*ft v q (q*v) n =
      ((1-v)*(q*w)^(n+1))*(1-(w*q^(n+1)))⁻¹+
        ((1-w)*(q*v)^(n+1))*(1-(v*q^(n+1)))⁻¹ := by
    unfold ft
    ring
  rw [he]
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro m
  have hc := coeff_roots w v hs hp n m
  symm
  change ((1-v)*(q*w)^(n+1))*(w*q^(n+1))^m+
    ((1-w)*(q*v)^(n+1))*(v*q^(n+1))^m =
    3*(C (n+m+2)*q^((n+1)*(m+1)))
  simp only [mul_pow]
  rw [pow_mul q (n+1) (m+1),pow_succ (q^(n+1)) m]
  linear_combination (q^(n+1)*(q^(n+1))^m)*hc

private lemma boundary_series (q w v : ℂ) (hq : ‖q‖<1)
    (hs : w+v= -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1) :
    (1-v)*F w q (q*w)+(1-w)*F v q (q*v)=3*(∑' p : ℕ×ℕ, K q p) := by
  have hw' : ‖q*w‖<1 := by simpa [norm_mul,hw] using hq
  have hv' : ‖q*v‖<1 := by simpa [norm_mul,hv] using hq
  have h1 := (ft_summable w q (q*w) hw hq hw').mul_left (1-v)
  have h2 := (ft_summable v q (q*v) hv hq hv').mul_left (1-w)
  unfold F
  rw [← tsum_mul_left,← tsum_mul_left,← h1.tsum_add h2,← tsum_mul_left,
    ((K_sum q hq).mul_left (3:ℂ)).tsum_prod]
  exact tsum_congr (fun n => (K_row q w v hq hs hp hw hv n).symm)

/-- The symmetric arithmetic kernel is the average of the two orientations
of the desired character-weighted Lambert kernel. -/
private lemma char_sym (n m : ℕ) :
    2*C (n+m)=C n*(J m-1)+C m*(J n-1) := by
  have hm : (n+m)%3=(n%3+m%3)%3 := Nat.add_mod n m 3
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  have hk : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases hn with hn|hn|hn <;> rcases hk with hk|hk|hk <;>
    norm_num [C,chi3,J,hm,hn,hk]

private lemma kernel_sym (q : ℂ) (hq : ‖q‖<1) :
    (∑' p : ℕ×ℕ, K q p)=∑' p : ℕ×ℕ, T q p := by
  have h := T_sum q hq
  have hsym : (∑' p : ℕ×ℕ, T q p.swap)=∑' p : ℕ×ℕ, T q p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (T q)
  have he : (2:ℂ)*(∑' p : ℕ×ℕ, K q p)=
      (∑' p : ℕ×ℕ, T q p)+(∑' p : ℕ×ℕ, T q p.swap) := by
    rw [← tsum_mul_left,← h.tsum_add h.prod_symm]
    apply tsum_congr
    intro p
    have hh := char_sym (p.1+1) (p.2+1)
    rw [show p.1+1+(p.2+1)=p.1+p.2+2 by omega] at hh
    dsimp only [K,T,Prod.swap]
    rw [Nat.mul_comm (p.2+1) (p.1+1)]
    linear_combination q^((p.1+1)*(p.2+1))*hh
  rw [hsym] at he
  linear_combination (1/2:ℂ)*he

private lemma J_geom (x : ℂ) (hx : ‖x‖<1) :
    (∑' m : ℕ, J (m+1)*x^(m+1))=3*x^3/(1-x^3) := by
  let f : ℕ → ℂ := fun m => J (m+1)*x^(m+1)
  have hinj : Function.Injective (fun m : ℕ => 3*m+2) := by
    intro a b hab
    change 3*a+2=3*b+2 at hab
    omega
  have hsupp : Function.support f ⊆ Set.range (fun m : ℕ => 3*m+2) := by
    intro m hm
    change f m ≠ 0 at hm
    have hmod : (m+1)%3=0 := by
      by_contra h
      apply hm
      simp [f,J,h]
    refine ⟨m/3, ?_⟩
    change 3*(m/3)+2=m
    omega
  change (∑' m : ℕ, f m)=_
  calc
    _ = ∑' m : ℕ, f (3*m+2) := (hinj.tsum_eq hsupp).symm
    _ = ∑' m : ℕ, (3*x^3)*(x^3)^m := by
      apply tsum_congr
      intro m
      have hmod : (3*m+2+1)%3=0 := by omega
      change J (3*m+2+1)*x^(3*m+2+1) = _
      rw [J,if_pos hmod,show 3*m+2+1=3+3*m by omega,
        pow_add,pow_mul x 3 m]
      ring
    _ = _ := by
      have hx3 := disk_pow x hx 3 (by decide)
      rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hx3]
      ring

private lemma S_sum (q : ℂ) (hq : ‖q‖<1) :
    Summable (fun n : ℕ => C (n+1)*q^(n+1)/(1-q^(n+1))) := by
  have h := ft_summable 1 q q (by norm_num) hq hq
  apply h.norm.of_norm_bounded
  intro n
  rw [mul_div_assoc,norm_mul]
  have hh := mul_le_mul_of_nonneg_right (chi_bound (n+1))
    (norm_nonneg (q^(n+1)/(1-q^(n+1))))
  simpa [ft] using hh

private lemma T_row (q : ℂ) (hq : ‖q‖<1) (n : ℕ) :
    (∑' m : ℕ, T q (n,m)) =
      3*(C (n+1)*(q^3)^(n+1)/(1-(q^3)^(n+1))) -
        C (n+1)*q^(n+1)/(1-q^(n+1)) := by
  let x := q^(n+1)
  have hx : ‖x‖<1 := disk_pow q hq _ (by omega)
  have hg : Summable (fun m : ℕ => x^(m+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hx)
  have hj : Summable (fun m : ℕ => J (m+1)*x^(m+1)) := by
    apply (hg.norm.mul_left (3:ℝ)).of_norm_bounded
    intro m
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold J
    split_ifs <;> norm_num
  have he : (∑' m : ℕ, x^(m+1))=x/(1-x) := by
    calc
      _ = ∑' m : ℕ, x*x^m := by simp only [pow_succ']
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hx]; ring
  have h3 : (q^3)^(n+1)=x^3 := by
    dsimp only [x]
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [h3]
  calc
    _ = C (n+1)*(∑' m : ℕ, (J (m+1)*x^(m+1)-x^(m+1))) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      simp only [T,Prod.fst,Prod.snd,x,pow_mul]
      ring
    _ = _ := by
      rw [hj.tsum_sub hg,J_geom x hx,he]
      ring

private lemma T_eval (q : ℂ) (hq : ‖q‖<1) :
    (∑' p : ℕ×ℕ, T q p)=3*S (q^3)-S q := by
  have hq3 := disk_pow q hq 3 (by decide)
  have h1 := (S_sum (q^3) hq3).mul_left (3:ℂ)
  have h2 := S_sum q hq
  rw [(T_sum q hq).tsum_prod]
  unfold S
  rw [← tsum_mul_left,← h1.tsum_sub h2]
  exact tsum_congr (T_row q hq)

end


/-- Entry 18.2.20: `entry20` holds for all parameters. -/
theorem entry_18_2_20 (q : ℂ) : RNotes.PartI.Chapter18.entry20 q := by
  unfold entry20
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    have he : fMinus 0=1 := by
      simp [fMinus,qPochhammerInfinity,qPochhammerFactor]
    rw [he,zero_pow (by decide : (3:ℕ)≠0),he]
    simp [pow_succ,show ∀ n : ℕ, 3*(n+1)≠0 by omega]
  · obtain ⟨w,v,hs,hp,hw,hv⟩ := third_roots
    have h := normalized q w v hq hq0 hs hp hw hv
    have hseries := boundary_series q w v hq hs hp hw hv
    rw [add_assoc,hseries,kernel_sym q hq,T_eval q hq] at h
    change E q^3/E (q^3)=1-3*S q+
      9*(∑' n : ℕ, C (n+1)*q^(3*(n+1))/(1-q^(3*(n+1))))
    have he : S (q^3) = ∑' n : ℕ,
        C (n+1)*q^(3*(n+1))/(1-q^(3*(n+1))) := by
      unfold S
      simp only [pow_mul]
    rw [← he]
    linear_combination h

end RNotes.PartI.Chapter18.Entry_18_2_20


