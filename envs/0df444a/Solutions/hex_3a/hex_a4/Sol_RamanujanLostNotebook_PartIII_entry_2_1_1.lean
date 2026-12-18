-- Prove2me | solution 1 for RamanujanLostNotebook.PartIII.entry_2_1_1
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:29:50.482299+00:00
-- url     : https://prove2.me/submissions/3087d9bb-e432-4fa1-8fe4-a9b2310b2de8

import Mathlib
import Definitions.hex_e0.hex_64.Def_RamanujanLostNotebook_PartIII_ch02_crankProd
import Definitions.hex_9c.hex_91.Def_RamanujanLostNotebook_PartIII_ch02_dissA
import Definitions.hex_c5.hex_57.Def_RamanujanLostNotebook_PartIII_ch02_dissB
import Definitions.hex_8c.hex_f4.Def_RamanujanLostNotebook_PartIII_ch02_dissC
import Definitions.hex_fe.hex_8e.Def_RamanujanLostNotebook_PartIII_ch02_dissD
import Definitions.hex_45.hex_16.Def_RamanujanLostNotebook_PartIII_shared_qPochInf
import Definitions.hex_1f.hex_54.Def_RamanujanLostNotebook_PartIII_shared_rrGProd
import Definitions.hex_d7.hex_1d.Def_RamanujanLostNotebook_PartIII_shared_rrHProd

open RamanujanLostNotebook.PartIII

open Filter Topology
noncomputable section

private structure Disk (q : ℂ) : Prop where
  nz : q ≠ 0
  lt : ‖q‖ < 1

private def E (q : ℂ) := qPochInf q q
private def poch (x q : ℂ) (n : ℕ) := ∏ i ∈ Finset.range n, (1 - x * q ^ i)

variable {q x y z : ℂ}

private lemma Disk.pow (h : Disk q) {m : ℕ} (hm : 0 < m) : Disk (q ^ m) :=
  ⟨pow_ne_zero _ h.nz, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h.lt hm.ne'⟩

private lemma Disk.factor (h : Disk q) (hx : ‖x‖ < 1) (n : ℕ) : 1 - x * q ^ n ≠ 0 := by
  refine sub_ne_zero.mpr fun he => ?_
  have : ‖x * q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) h.lt.le)) hx
  rw [← he, norm_one] at this
  exact lt_irrefl _ this

private lemma Disk.prod (h : Disk q) (a : ℂ) : Multipliable fun i : ℕ => 1 - a * q ^ i := by
  simp only [sub_eq_add_neg]
  exact multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one h.lt).mul_left a).neg.norm)

private lemma Disk.limit (h : Disk q) (a : ℂ) :
    Tendsto (poch a q) atTop (𝓝 (qPochInf a q)) := (h.prod a).hasProd.tendsto_prod_nat

private lemma Disk.nonzero (h : Disk q) (hx : ‖x‖ < 1) : qPochInf x q ≠ 0 := by
  simp only [qPochInf, sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (fun i => by simpa [sub_eq_add_neg] using h.factor hx i)
    (((summable_geometric_of_norm_lt_one h.lt).mul_left x).neg.norm)

private lemma Disk.euler_ne (h : Disk q) : E q ≠ 0 := h.nonzero h.lt

private lemma poch_step (a q : ℂ) (n : ℕ) :
    poch a q (n+1) = poch a q n * (1 - a * q^n) := Finset.prod_range_succ _ _

-- Reciprocal q-factorials, extended by zero so the recurrence includes both endpoints.
private def Iq (q : ℂ) (i : ℤ) : ℂ := if 0 ≤ i then (poch q q i.toNat)⁻¹ else 0

private lemma iq_nat (q : ℂ) (n : ℕ) : Iq q n = (poch q q n)⁻¹ := by simp [Iq]

private lemma Disk.iq_step (h : Disk q) (i : ℤ) :
    Iq q (i-1) = (1-q^i) * Iq q i := by
  by_cases hi : 0 < i
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = ((n+1 : ℕ) : ℤ) := ⟨(i-1).toNat, by omega⟩
    rw [hn, show ((n+1 : ℕ) : ℤ)-1 = n by omega, iq_nat, iq_nat, poch_step, zpow_natCast,
      pow_succ']
    have := h.factor h.lt n
    field_simp
  by_cases he : i = 0
  · simp [he, Iq]
  simp [Iq, show ¬0 ≤ i by omega, show ¬1 ≤ i by omega]

private lemma Disk.iq_limit (h : Disk q) :
    Tendsto (fun n : ℕ => Iq q n) atTop (𝓝 (E q)⁻¹) := by
  simp_rw [iq_nat]
  exact (h.limit q).inv₀ h.euler_ne

private lemma Disk.iq_shift (h : Disk q) (i : ℤ) :
    Tendsto (fun n : ℕ => Iq q (n+i)) atTop (𝓝 (E q)⁻¹) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℤ)+i).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+i.natAbs)] with n hn using by omega
  refine (h.iq_limit.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  simp [show 0 ≤ (n : ℤ)+i by omega]

private def weight (q : ℂ) (a : ℤ → ℂ) (m n : ℕ) (j : ℤ) :=
  Iq q (m-j) * Iq q (n+j) * a j

private lemma weight_sum (q : ℂ) (a : ℤ → ℂ) (m n : ℕ) : Summable (weight q a m n) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) m)
  intro j hj
  rw [Finset.mem_Icc] at hj
  rcases lt_or_ge j (-(n : ℤ)) with h|h
  · simp [weight, Iq, show ¬0 ≤ (n:ℤ)+j by omega]
  simp [weight, Iq, show ¬j ≤ (m:ℤ) by omega]

private lemma Disk.weight_limit (h : Disk q) {a : ℤ → ℂ} (ha : Summable a) :
    Tendsto (fun n => ∑' j, weight q a n n j) atTop (𝓝 ((E q)⁻¹ * (E q)⁻¹ * ∑' j, a j)) := by
  obtain ⟨B,hB⟩ := h.iq_limit.norm.bddAbove_range
  have hb (i : ℤ) : ‖Iq q i‖ ≤ B := by
    by_cases hi : 0 ≤ i
    · exact hB ⟨i.toNat, by simp [hi]⟩
    simpa [Iq,hi] using (norm_nonneg _).trans (hB ⟨0,rfl⟩)
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (ha.norm.mul_left (B*B)) (fun j => ?_) ?_
  · simpa only [weight, sub_eq_add_neg] using
      (((h.iq_shift (-j)).mul (h.iq_shift j)).mul_const (a j))
  exact Eventually.of_forall fun n j => by
    have : 0 ≤ B := (norm_nonneg _).trans (hb 0)
    simp only [weight, norm_mul]
    gcongr <;> apply hb

-- Pascal's identity for the finite bilateral sum: adding one factor shifts j by one.
private lemma Disk.pascal (h : Disk q) {a : ℤ → ℂ}
    (ha : ∀ j, a (j+1) = -(x*q^j)*a j) (m n : ℕ) (j : ℤ) :
    (1-q*q^(m+n)) * weight q a (m+1) n j =
      weight q a m n j - x*q^m * weight q a m n (j-1) := by
  have step := ha (j-1)
  rw [sub_add_cancel] at step
  have e : q*q^(m+n) = q^((↑(m+1 : ℕ) : ℤ)-j) * q^((n:ℤ)+j) := by
    rw [← pow_succ', ← zpow_natCast, ← zpow_add₀ h.nz]
    congr 1
    omega
  have d : q^m = q^((↑(m+1 : ℕ) : ℤ)-j) * q^(j-1) := by
    rw [← zpow_natCast, ← zpow_add₀ h.nz]
    congr 1
    omega
  unfold weight
  rw [e, d, step, show (m:ℤ)-(j-1) = (↑(m+1 : ℕ) : ℤ)-j by omega,
    show (m:ℤ)-j = (↑(m+1 : ℕ) : ℤ)-j-1 by omega,
    show (n:ℤ)+(j-1) = (n:ℤ)+j-1 by omega, h.iq_step, h.iq_step]
  ring

private def finiteTheta (q : ℂ) (a : ℤ → ℂ) (m n : ℕ) :=
  poch q q (m+n) * ∑' j, weight q a m n j

private lemma Disk.add_factor (h : Disk q) {a : ℤ → ℂ}
    (ha : ∀ j, a (j+1) = -(x*q^j)*a j) (m n : ℕ) :
    finiteTheta q a (m+1) n = finiteTheta q a m n * (1-x*q^m) := by
  let e := Equiv.subRight (1:ℤ)
  have hs := weight_sum q a m n
  have shift : Summable (fun j => weight q a m n (j-1)) := e.summable_iff.mpr hs
  unfold finiteTheta
  rw [show m+1+n = m+n+1 by omega, poch_step, mul_assoc, ← tsum_mul_left]
  simp_rw [h.pascal ha]
  rw [hs.tsum_sub (shift.mul_left _), tsum_mul_left,
    show ∑' j, weight q a m n (j-1) = ∑' j, weight q a m n j from e.tsum_eq _]
  ring

private lemma finite_rev (q : ℂ) (a : ℤ → ℂ) (m n : ℕ) :
    finiteTheta q (fun j => a (-j)) n m = finiteTheta q a m n := by
  unfold finiteTheta
  rw [add_comm n m, ← (Equiv.neg ℤ).tsum_eq (weight q a m n)]
  simp [weight, sub_eq_add_neg, mul_comm]

private lemma Disk.triple (h : Disk q) (xy : x*y = q)
    (a : ℤ → ℂ) (ha : ∀ j, a (j+1) = -(x*q^j)*a j)
    (hs : Summable a) : ∑' j, a j = E q * (qPochInf x q * qPochInf y q * a 0) := by
  have rev (j : ℤ) : a (-(j+1)) = -(y*q^j)*a (-j) := by
    have e := ha (-(j+1))
    rw [show -(j+1)+1 = -j by ring, zpow_neg, zpow_add₀ h.nz, zpow_one] at e
    rw [e]
    have := zpow_ne_zero j h.nz
    have hx : x ≠ 0 := left_ne_zero_of_mul (xy.trans_ne h.nz)
    rw [show y = q/x from (eq_div_iff hx).mpr (by rw [mul_comm,xy])]
    have := h.nz
    field_simp
  have fin (n : ℕ) : finiteTheta q a n n = poch x q n * poch y q n * a 0 := by
    induction n with
    | zero =>
      unfold finiteTheta
      rw [tsum_eq_single 0]
      · simp [weight, Iq, poch]
      intro j hj
      rcases hj.lt_or_gt with hj|hj <;> simp [weight, Iq, hj.not_ge]
    | succ n ih =>
      have step := h.add_factor (a := fun j => a (-j)) rev n n
      rw [finite_rev, finite_rev] at step
      rw [h.add_factor ha, step, ih, poch_step, poch_step]
      ring
  have ht : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i i) tendsto_id
  have hl := tendsto_nhds_unique (((h.limit q).comp ht).mul (h.weight_limit hs))
    ((((h.limit x).mul (h.limit y)).mul_const (a 0)).congr' (Eventually.of_forall fun n => (fin n).symm))
  change E q * _ = _ at hl
  rw [← hl]
  have := h.euler_ne
  field_simp

private def tri (j : ℤ) := j*(j-1)/2
private def term (z q : ℂ) (j : ℤ) := (-z)^j * q^(tri j)

private lemma twice_tri (j : ℤ) : 2 * tri j = j*(j-1) :=
  Int.mul_ediv_cancel' j.even_mul_pred_self.two_dvd

private lemma Disk.term_sum (h : Disk q) (hz : IsPrimitiveRoot z 5) :
    Summable (term z q) := by
  have hg : Summable fun j : ℤ => ‖q‖ ^ |j| := by
    have ht := summable_geometric_of_lt_one (norm_nonneg q) h.lt
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro ht ht
  have hp := norm_pos_iff.mpr h.nz
  refine Summable.of_norm_bounded (hg.mul_left (‖q‖ ^ (-2:ℤ))) fun j => ?_
  simp only [term, norm_mul, norm_zpow, norm_neg, hz.norm'_eq_one (by decide),
    one_zpow, one_mul, ← zpow_add₀ hp.ne']
  apply zpow_le_zpow_right_of_le_one₀ hp h.lt.le
  nlinarith [twice_tri j, sq_abs j, sq_nonneg (|j|-2), le_abs_self j, abs_nonneg j]

private lemma Disk.theta (h : Disk q) (hz : IsPrimitiveRoot z 5) :
    ∑' j, term z q j = E q * qPochInf z q * qPochInf (q/z) q := by
  have hn := hz.ne_zero (by decide)
  have hs (j : ℤ) : term z q (j+1) = -(z*q^j)*term z q j := by
    have t : tri (j+1) = tri j + j := by
      nlinarith [twice_tri (j+1), twice_tri j]
    rw [term, term, t, zpow_add₀ h.nz, zpow_add₀ (neg_ne_zero.mpr hn), zpow_one]
    ring
  have ht := h.triple (x := z) (y := q/z) (by field_simp) _ hs (h.term_sum hz)
  rw [ht, show term z q 0 = 1 by simp [term, tri], mul_one, mul_assoc]

private def row (z q : ℂ) (i : ℤ) := ∑' j : ℤ, term z q (j*5+i)

private lemma Disk.rows (h : Disk q) (hz : IsPrimitiveRoot z 5) :
    ∑' j, term z q j = row z q (-2) + row z q (-1) + row z q 0 +
      row z q 1 + row z q 2 := by
  let e := ((Equiv.prodComm (Fin 5) ℤ).trans (Int.divModEquiv 5).symm).trans
    (Equiv.subRight (2:ℤ))
  have hs := e.summable_iff.mpr (h.term_sum hz)
  refine (e.tsum_eq _).symm.trans (hs.tsum_prod.trans ?_)
  rw [tsum_fintype, Fin.sum_univ_five]
  have he (i : Fin 5) (j : ℤ) : e (i,j) = j*5 + ((i.val:ℤ)-2) := by
    change j*(↑(5:ℕ):ℤ) + (i.val:ℤ) - 2 = _
    omega
  norm_num [Function.comp_def, he, row]

-- On the class 5j+i the new base is q^25, and the first parameter is q^(10+5i).
private lemma Disk.row_prod (h : Disk q) (hz : IsPrimitiveRoot z 5)
    (i : ℤ) (p r : ℕ) (hp : (p:ℤ) = 10+5*i) (hr : p+r = 25) :
    row z q i = E (q^25) * (qPochInf (q^p) (q^25) * qPochInf (q^r) (q^25) * term z q i) := by
  have hs : Summable (fun j : ℤ => term z q (j*5+i)) :=
    (h.term_sum hz).comp_injective (i := fun j : ℤ => j*5+i) (by
      intro a b hab
      dsimp at hab
      omega)
  have step (j : ℤ) : term z q ((j+1)*5+i) =
      -(q^p * (q^25)^j) * term z q (j*5+i) := by
    have t : tri (j*5+i+5) = tri (j*5+i) + ((p:ℤ) + (25:ℤ)*j) := by
      nlinarith [twice_tri (j*5+i+5), twice_tri (j*5+i), hp]
    have hz5 : (-z)^(5:ℤ) = -1 := by norm_num [show z^5 = 1 from hz.pow_eq_one, neg_pow]
    have hn := neg_ne_zero.mpr (hz.ne_zero (by decide))
    rw [show (j+1)*5+i = j*5+i+5 by ring, term, term, t, zpow_add₀ hn, hz5,
      zpow_add₀ h.nz, zpow_add₀ h.nz (p:ℤ), zpow_mul, zpow_natCast]
    norm_num
    ring
  have ht := (h.pow (by decide : 0 < 25)).triple (x := q^p) (y := q^r)
    (by rw [← pow_add, hr]) (fun j => term z q (j*5+i)) step hs
  simpa only [zero_mul, zero_add, row] using ht

private lemma Disk.first (h : Disk q) (a : ℂ) :
    qPochInf a q = (1-a) * qPochInf (a*q) q := by
  unfold qPochInf
  have ht : Multipliable (fun n : ℕ => 1-a*q^(n+1)) := by
    simpa only [pow_succ', mul_assoc] using h.prod (a*q)
  rw [tprod_eq_zero_mul' (f := fun i : ℕ => 1-a*q^i) ht]
  simp only [pow_zero, mul_one, pow_succ', mul_assoc]

private def R (q : ℂ) := qPochInf q (q^5) * qPochInf (q^4) (q^5)
private def S (q : ℂ) := qPochInf (q^2) (q^5) * qPochInf (q^3) (q^5)
private def pair (z q : ℂ) := qPochInf (z*q) q * qPochInf (q/z) q
private def twist (z q : ℂ) := E q * pair z q

private lemma Disk.dissect (h : Disk q) (hz : IsPrimitiveRoot z 5) :
    twist z q = E ((q^5)^5) * (S (q^5) - (1 + (z+z⁻¹)) * q * R (q^5)) := by
  have zero : qPochInf (q^0) (q^25) = 0 := by
    rw [pow_zero, (h.pow (by decide : 0 < 25)).first, sub_self, zero_mul]
  have eq := (h.theta hz).symm.trans (h.rows hz)
  rw [h.first z, h.row_prod hz (-2) 0 25 (by decide) (by decide), zero,
    h.row_prod hz (-1) 5 20 (by decide) (by decide),
    h.row_prod hz 0 10 15 (by decide) (by decide),
    h.row_prod hz 1 15 10 (by decide) (by decide),
    h.row_prod hz 2 20 5 (by decide) (by decide)] at eq
  norm_num [term, tri] at eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hz.ne_one (by decide)).symm)
  unfold twist pair S R
  norm_num only [← pow_mul]
  have hn := hz.ne_zero (by decide)
  linear_combination (norm := (field_simp; ring)) eq

private lemma Disk.split (h : Disk q) : E q = E (q^5) * R q * S q := by
  let e := (Equiv.prodComm (Fin 5) ℕ).trans (Nat.divModEquiv 5).symm
  let f := fun n : ℕ => 1 - q*q^n
  have hm : Multipliable (f ∘ e) := e.multipliable_iff.mpr (h.prod q)
  have eq (i : Fin 5) (n : ℕ) : (f ∘ e) (i,n) = 1 - q^(i.val+1)*(q^5)^n := by
    change 1 - q*q^(n*5+i.val) = _
    rw [pow_add, pow_mul', pow_succ]
    ring
  have hs (i : Fin 5) : Multipliable fun n => (f ∘ e) (i,n) := by
    simp_rw [eq]
    exact (h.pow (by decide : 0 < 5)).prod _
  refine (e.tprod_eq f).symm.trans ((hm.tprod_prod' hs).trans ?_)
  simp_rw [eq]
  rw [tprod_fintype, Fin.prod_univ_five]
  norm_num [E, R, S, qPochInf]
  ring

private lemma root_rel (hz : IsPrimitiveRoot z 5) :
    z^2 + z⁻¹^2 = -1 - (z+z⁻¹) ∧ (z+z⁻¹)^2 + (z+z⁻¹) = 1 := by
  have hn := hz.ne_zero (by decide)
  have hg := hz.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at hg
  constructor <;> field_simp <;> linear_combination hg

private lemma pair_factor (hz : z ≠ 0) (t : ℂ) :
    (1-z*t)*(1-t/z) = 1 - (z+z⁻¹)*t + t^2 := by
  field_simp
  ring

private lemma fifth_factor (hz : IsPrimitiveRoot z 5) (t : ℂ) :
    (1-t)*(((1-z*t)*(1-t/z))*((1-z^2*t)*(1-t/z^2))) = 1-t^5 := by
  have hn := hz.ne_zero (by decide)
  obtain ⟨u,v⟩ := root_rel hz
  rw [pair_factor hn, pair_factor (pow_ne_zero 2 hn), ← inv_pow, u]
  linear_combination -(1-t)*t^2*v

private lemma Disk.fifth (h : Disk q) (hz : IsPrimitiveRoot z 5) :
    E q * (pair z q * pair (z^2) q) = E (q^5) := by
  have hp (a : ℂ) := (h.prod a).hasProd
  have pp (w : ℂ) := (hp (w*q)).mul (hp (q/w))
  have prod := (hp q).mul ((pp z).mul (pp (z^2)))
  refine prod.tprod_eq.symm.trans (tprod_congr fun n => ?_)
  rw [mul_assoc z q, mul_assoc (z^2) q, div_mul_eq_mul_div, div_mul_eq_mul_div,
    fifth_factor hz]
  ring

private lemma Disk.crank (h : Disk q) (hz : IsPrimitiveRoot z 5) :
    crankProd z q = twist z q * twist (z^2) q ^ 2 / E (q^5)^2 := by
  have he := (h.pow (by decide : 0 < 5)).euler_ne
  have hp := left_ne_zero_of_mul (right_ne_zero_of_mul ((h.fifth hz).trans_ne he))
  apply (eq_div_iff (pow_ne_zero 2 he)).mpr
  rw [← h.fifth hz]
  change E q / pair z q * _ = (E q * pair z q) * (E q * pair (z^2) q)^2
  field_simp
  <;> ring

private lemma cubic (e r s a b q : ℂ) (hn : e*r*s ≠ 0)
    (hb : b = -1-a) (ha : a^2+a = 1) :
    e*(s-(1+a)*q*r) * (e*(s-(1+b)*q*r))^2 / (e*r*s)^2 =
      e*(1/r)^2/(1/s) - a^2*q*(e*(1/r)) + b*q^2*(e*(1/s)) -
        a*q^3*(e*(1/s)^2/(1/r)) := by
  have he := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hr := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hs := right_ne_zero_of_mul hn
  have poly : (s-(1+a)*q*r)*(s-(1+b)*q*r)^2 =
      s^3 - a^2*q*r*s^2 + b*q^2*r^2*s - a*q^3*r^3 := by
    rw [hb]
    linear_combination (q*r*s^2 - q^2*r^2*s - a*q^3*r^3)*ha
  rw [mul_pow, mul_mul_mul_comm, poly]
  field_simp
  <;> ring

theorem solution(ζ q : ℂ) (hζ : IsPrimitiveRoot ζ 5) (hq : ‖q‖ < 1) :
    crankProd ζ q =
      dissA (q ^ 5) - (ζ + ζ⁻¹) ^ 2 * q * dissB (q ^ 5) + (ζ ^ 2 + ζ⁻¹ ^ 2) * q ^ 2 * dissC (q ^ 5)
        - (ζ + ζ⁻¹) * q ^ 3 * dissD (q ^ 5) := by
  by_cases h0 : q = 0
  · simp [h0, crankProd, dissA, dissB, dissC, dissD, rrGProd, rrHProd, qPochInf]
  have h : Disk q := ⟨h0, hq⟩
  have h5 := h.pow (by decide : 0 < 5)
  rw [h.crank hζ, h.dissect hζ, h.dissect (hζ.pow_of_coprime 2 (by decide)),
    ← inv_pow, h5.split]
  exact cubic _ _ _ _ _ q (h5.split.symm.trans_ne h5.euler_ne)
    (root_rel hζ).1 (root_rel hζ).2
