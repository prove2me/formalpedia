-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_8_3_1_quartic
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:39:56.267617+00:00
-- url     : https://prove2.me/submissions/8a8ff72a-bdcb-4678-a0dd-bdfe457f959d

import Mathlib
import Definitions.hex_85.hex_2b.Def_RamanujanLostNotebook_PartII_ch08_ch08P
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_25.hex_12.Def_RamanujanLostNotebook_PartII_shared_thetaChi
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

open RamanujanLostNotebook.PartII

open Filter Topology
noncomputable section

private structure Disk (q : ℂ) : Prop where
  nz : q ≠ 0
  lt : ‖q‖ < 1

private def E (q : ℂ) := qPochInf q q
private def poch (x q : ℂ) (n : ℕ) := ∏ i ∈ Finset.range n, (1 - x * q ^ i)

variable {q x y : ℂ}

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

private lemma Disk.chi_ne (h : Disk q) : thetaChi q ≠ 0 :=
  (h.pow (by decide : 0 < 2)).nonzero (by simpa using h.lt)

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

-- Pascal's identity for the finite bilateral sum.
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

-- The four theta constants in the dissection of φ(q) by residues modulo seven.
private def G (q : ℂ) (n : ℤ) := q ^ (n^2)
private def T (q : ℂ) (i : ℤ) := ∑' n : ℤ, G q (7*n+i)

private lemma phi_sum (q : ℂ) : thetaPhi q = ∑' n, G q n := by
  apply tsum_congr
  intro n
  rw [← zpow_natCast, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  rfl

private lemma Disk.gauss (h : Disk q) : Summable (G q) := by
  have hg : Summable fun j : ℤ => ‖q‖ ^ |j| := by
    have ht := summable_geometric_of_lt_one (norm_nonneg q) h.lt
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro ht ht
  refine hg.of_norm_bounded fun j => ?_
  rw [G, norm_zpow]
  apply zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr h.nz) h.lt.le
  rcases le_or_gt j 0 with hj|hj
  · rw [abs_of_nonpos hj]; nlinarith
  rw [abs_of_pos hj]; nlinarith

private lemma Disk.row_sum (h : Disk q) (i : ℤ) : Summable fun n : ℤ => G q (7*n+i) :=
  h.gauss.comp_injective (i := fun n : ℤ => 7*n+i) (by intro a b e; dsimp at e; omega)

private lemma row_zero (q : ℂ) : T q 0 = thetaPhi (q^49) := by
  rw [phi_sum]
  apply tsum_congr
  intro n
  rw [G, G, ← zpow_natCast q 49, ← zpow_mul]
  norm_num
  ring_nf

private def oddPart (q : ℂ) (k : ℕ) := qPochInf (-(q^k)) (q^98)

private lemma Disk.row_prod (h : Disk q) (i : ℤ) (u v w : ℕ)
    (hu : (u:ℤ) = 49 + 14*i) (hv : u+v = 98) (hw : (w:ℤ) = i^2) :
    T q i = E (q^98) * (oddPart q u * oddPart q v * q^w) := by
  have step (j : ℤ) :
      G q (7*(j+1)+i) = -(-(q^u)*(q^98)^j)*G q (7*j+i) := by
    rw [G, G, neg_mul (q^u), neg_neg, ← zpow_natCast q u, ← zpow_natCast q 98,
      ← zpow_mul, ← zpow_add₀ h.nz, ← zpow_add₀ h.nz, hu]
    norm_num
    ring_nf
  have xy : -(q^u) * -(q^v) = q^98 := by rw [neg_mul_neg, ← pow_add, hv]
  have e := (h.pow (by decide : 0 < 98)).triple xy _ step (h.row_sum i)
  rw [show G q (7*0+i) = q^w by rw [G, mul_zero, zero_add, ← hw, zpow_natCast]] at e
  exact e

private lemma Disk.split_chi (h : Disk q) :
    thetaChi (q^7) = oddPart q 7 * oddPart q 21 * oddPart q 35 * oddPart q 49 *
      oddPart q 63 * oddPart q 77 * oddPart q 91 := by
  let e := (Equiv.prodComm (Fin 7) ℕ).trans (Nat.divModEquiv 7).symm
  let f := fun n : ℕ => 1 - (-(q^7))*(q^14)^n
  have hm : Multipliable (f ∘ e) :=
    e.multipliable_iff.mpr ((h.pow (by decide : 0 < 14)).prod _)
  have eq (i : Fin 7) (n : ℕ) :
      (f ∘ e) (i,n) = 1 - (-(q^(7+14*i.val)))*(q^98)^n := by
    change 1 - (-(q^7))*(q^14)^(n*7+i.val) = _
    rw [neg_mul, neg_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    ring_nf
  have hs (i : Fin 7) : Multipliable fun n => (f ∘ e) (i,n) := by
    simp_rw [eq]
    exact (h.pow (by decide : 0 < 98)).prod _
  rw [thetaChi, ← pow_mul]
  refine (e.tprod_eq f).symm.trans ((hm.tprod_prod' hs).trans ?_)
  simp_rw [eq]
  rw [tprod_fintype]
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  change oddPart q 7 * (oddPart q 21 * (oddPart q 35 * (oddPart q 49 *
    (oddPart q 63 * (oddPart q 77 * oddPart q 91))))) = _
  simp only [mul_assoc]

private lemma Disk.products (h : Disk q) :
    T q 0 ≠ 0 ∧ thetaChi (q^49) ≠ 0 ∧
    ch08P (q^7) * (T q 0)^3 = 8 * T q 1 * T q 2 * T q 3 := by
  have hc := (h.pow (by decide : 0 < 49)).chi_ne
  have ec : thetaChi (q^49) = oddPart q 49 := by rw [thetaChi, ← pow_mul]; rfl
  rw [ec] at hc
  have he := (h.pow (by decide : 0 < 98)).euler_ne
  rw [h.row_prod 0 49 49 0 (by decide) (by decide) (by decide), pow_zero, mul_one]
  refine ⟨mul_ne_zero he (mul_ne_zero hc hc), ec.symm ▸ hc, ?_⟩
  rw [h.row_prod 1 63 35 1 (by decide) (by decide) (by decide),
    h.row_prod 2 77 21 4 (by decide) (by decide) (by decide),
    h.row_prod 3 91 7 9 (by decide) (by decide) (by decide),
    ch08P, show (q^7)^7 = q^49 by ring, ec, h.split_chi]
  field_simp

-- Collecting products of absolutely convergent series along a lattice bijection.
private lemma paired {α β : Type} {f : α → ℂ} {g : β → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun p : α × β => f p.1 * g p.2) (s*t) :=
  hf.mul hg (hf.summable.norm.mul_norm hg.summable.norm).of_norm

private lemma by_classes {α β ι : Type} [Fintype ι] {f : β → ℂ} {s : ℂ}
    (e : ι × α ≃ β) (hf : HasSum f s) (g : ι → ℂ)
    (hg : ∀ i, HasSum (fun a => f (e (i,a))) (g i)) : s = ∑ i, g i :=
  ((e.hasSum_iff.mpr hf).prod_fiberwise hg).unique (hasSum_fintype g)

private lemma Disk.root (h : Disk q) {m : ℕ} (hm : 0 < m) :
    ∃ r : ℂ, Disk r ∧ r^m = q := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q hm
  refine ⟨r, ⟨fun e => h.nz ?_, lt_of_pow_lt_pow_left₀ m zero_le_one ?_⟩, hr⟩
  · rw [← hr, e, zero_pow hm.ne']
  · rw [one_pow, ← norm_pow, hr]
    exact h.lt

private lemma Disk.row (h : Disk q) (i : ℤ) :
    HasSum (fun n : ℤ => G q (7*n+i)) (T q i) := (h.row_sum i).hasSum

private def pick (a x y z : ℂ) (i : ℤ) :=
  if i%7 = 0 then a else if i%7 = 1 ∨ i%7 = 6 then x else if i%7 = 2 ∨ i%7 = 5 then y else z

private lemma row_table (q : ℂ) : T q = pick (T q 0) (T q 1) (T q 2) (T q 3) := by
  have rev (i : ℤ) : T q (7-i) = T q i := by
    unfold T
    rw [← (Equiv.subLeft (-1:ℤ)).tsum_eq (fun n => G q (7*n+i))]
    apply tsum_congr
    intro n
    change q ^ ((7*n+(7-i))^2) = q ^ ((7*(-1-n)+i)^2)
    ring_nf
  funext i
  have per : T q i = T q (i%7) := by
    unfold T
    rw [← (Equiv.addRight (i/7)).tsum_eq (fun n => G q (7*n+i%7))]
    apply tsum_congr
    intro n
    change G q (7*n+i) = G q (7*(n+i/7)+i%7)
    congr 1
    omega
  rw [per, pick]
  have hl : 0 ≤ i%7 := by omega
  have hu : i%7 < 7 := by omega
  generalize i%7 = k at *
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact rev 3
  · exact rev 2
  · exact rev 1

private abbrev Four := (ℤ × ℤ) × (ℤ × ℤ)

private def rem7 (i : ℤ) : Fin 7 := ⟨(i%7).toNat, by omega⟩

-- The norm-seven matrix has rows (2,1,1,1), (-1,2,1,-1), (-1,-1,2,1), (-1,1,-1,2).
-- Its image modulo seven is parametrized by (i,j,-2i-3j,-3i+2j).
private def rot7 : (Fin 7 × Fin 7) × Four ≃ Four where
  toFun := fun ⟨⟨i,j⟩,⟨a,b⟩,⟨c,d⟩⟩ =>
    (((i.val:ℤ)+2*a-b-c-d, (j.val:ℤ)+a+2*b-c+d),
      (-(j.val:ℤ)+a+b+2*c-d, -(i.val:ℤ)+a-b+c+2*d))
  invFun := fun ⟨⟨w,x⟩,⟨y,z⟩⟩ =>
    let r := 2*w+x+y+z
    let s := -w+2*x+y-z
    let a := r/7
    let b := s/7
    ((rem7 r, rem7 s), (a,b), (x+y-2*a-3*b,w+z-3*a+2*b))
  left_inv := by
    rintro ⟨⟨i,j⟩,⟨a,b⟩,⟨c,d⟩⟩
    ext <;> dsimp [rem7] <;> omega
  right_inv := by
    rintro ⟨⟨w,x⟩,⟨y,z⟩⟩
    ext <;> dsimp [rem7] <;> omega

private def fiber7 (f : ℤ → ℂ) (p : Fin 7 × Fin 7) :=
  let i : ℤ := p.1.val
  let j : ℤ := p.2.val
  f i * f j * (f (-2*i-3*j) * f (-3*i+2*j))

set_option maxHeartbeats 1600000 in
private lemma count7 (a x y z : ℂ) :
    ∑ p, fiber7 (pick a x y z) p =
      a^4 + 24*a*x*y*z + 8*(x^3*y + y^3*z + z^3*x) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_seven, fiber7]
  simp (config := { decide := true }) only [pick, if_true, if_false]
  ring

private lemma Disk.fourth (h : Disk q) :
    thetaPhi (q^7)^4 = T q 0 ^ 4 + 24*T q 0*T q 1*T q 2*T q 3 +
      8*(T q 1^3*T q 2 + T q 2^3*T q 3 + T q 3^3*T q 1) := by
  have hg := (h.pow (by decide : 0 < 7)).gauss.hasSum
  have hs := paired (paired hg hg) (paired hg hg)
  rw [← count7, ← row_table, phi_sum, show ∀ u : ℂ, u^4 = u*u*(u*u) by intro u; ring]
  refine by_classes rot7 hs _ ?_
  rintro ⟨i,j⟩
  let u : ℤ := i.val
  let v : ℤ := j.val
  convert! paired (paired (h.row u) (h.row v))
    (paired (h.row (-2*u-3*v)) (h.row (-3*u+2*v))) using 1
  funext p
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [rot7, Equiv.coe_fn_mk, G, u, v, ← zpow_natCast q 7, ← zpow_mul,
    ← zpow_add₀ h.nz]
  congr 1
  push_cast
  ring

-- Split the sum and difference of two indices according to their common parity.
private def rot2 : Fin 2 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := fun ⟨k,n,m⟩ => (n+m+(k.val:ℤ), n-m)
  invFun := fun ⟨a,b⟩ => (⟨((a-b)%2).toNat, by omega⟩, (a-b)/2+b, (a-b)/2)
  left_inv := by rintro ⟨k,n,m⟩; ext <;> dsimp <;> omega
  right_inv := by rintro ⟨a,b⟩; ext <;> dsimp <;> omega

private def entry (f : ℤ → ℂ) (i j : ℤ) := f (i+j) * f (i-j)

private lemma Disk.addition (h : Disk q) :
    ∃ u v : ℤ → ℂ, ∀ i j, entry (T q) i j = u i*u j + v i*v j := by
  obtain ⟨r,hr,rfl⟩ := h.root (by decide : 0 < 2)
  let F (k : Fin 2) (i n : ℤ) := G r (2*(7*n+i)+7*(k.val:ℤ))
  let U (k : Fin 2) (i : ℤ) := ∑' n, F k i n
  have hs (k : Fin 2) (i : ℤ) : HasSum (F k i) (U k i) := by
    apply Summable.hasSum
    exact hr.gauss.comp_injective (i := fun n : ℤ => 2*(7*n+i)+7*(k.val:ℤ))
      (by intro a b e; dsimp at e; omega)
  refine ⟨U 0, U 1, fun i j => ?_⟩
  suffices entry (T (r^2)) i j = ∑ k, U k i * U k j by
    rw [Fin.sum_univ_two] at this
    exact this
  refine by_classes rot2 (paired (h.row (i+j)) (h.row (i-j))) _ ?_
  intro k
  convert! paired (hs k i) (hs k j) using 1
  funext p
  rcases p with ⟨n,m⟩
  simp only [rot2, Equiv.coe_fn_mk, F, G, ← zpow_natCast r 2, ← zpow_mul,
    ← zpow_add₀ hr.nz]
  congr 1
  push_cast
  ring

-- Principal three-row minors of the symmetric theta product matrix.
private def minor (f : ℤ → ℂ) (i j k : ℤ) :=
  entry f i i * entry f j j * entry f k k + 2 * entry f i j * entry f i k * entry f j k -
    entry f i i * entry f j k ^ 2 - entry f j j * entry f i k ^ 2 - entry f k k * entry f i j ^ 2

private lemma Disk.minors (h : Disk q) (i j k : ℤ) : minor (T q) i j k = 0 := by
  obtain ⟨u,v,add⟩ := h.addition
  simp only [minor, add]
  ring

-- After clearing denominators the polynomial is a cubic-weighted sum of the four minors.
set_option maxHeartbeats 1600000 in
private lemma quartic (a x y z b p : ℂ) (ha : a ≠ 0) (hp : p*a^3 = 8*x*y*z)
    (hb : b^4 = a^4 + 24*a*x*y*z + 8*(x^3*y + y^3*z + z^3*x))
    (hm : ∀ i j k, minor (pick a x y z) i j k = 0) :
    b^8/a^8 - (2+5*p)*b^4/a^4 + (1-p)^3 = 0 := by
  have d0 := hm 1 2 3
  have d1 := hm 0 2 3
  have d2 := hm 0 1 3
  have d3 := hm 0 1 2
  simp (config := { decide := true }) only [minor, entry, pick, if_true, if_false] at d0 d1 d2 d3
  rw [show p = 8*x*y*z/a^3 from (eq_div_iff (pow_ne_zero _ ha)).mpr hp,
    show b^8 = (b^4)^2 by ring, hb]
  field_simp
  linear_combination -64*(a^3+x*y*z)*d0 - 64*x^2*z*d1 - 64*y^2*x*d2 - 64*z^2*y*d3

end

theorem solution(q : ℂ) (hq : ‖q‖ < 1) :
    (thetaPhi (q ^ 7)) ≠ 0 ∧
    (thetaChi (q ^ 7)) ≠ 0 ∧
    ((((((thetaPhi q) ^ 8) / ((thetaPhi (q ^ 7)) ^ 8)) - (((2 + (5 * (ch08P q))) * ((thetaPhi q) ^ 4)) / ((thetaPhi (q ^ 7)) ^ 4))) + ((1 - (ch08P q)) ^ 3)) = 0) := by
  by_cases h0 : q = 0
  · subst q
    have hφ : thetaPhi 0 = 1 := by
      unfold thetaPhi
      rw [tsum_eq_single 0]
      · simp
      intro j hj
      exact zero_pow (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hj))
    have hχ : thetaChi 0 = 1 := by simp [thetaChi, qPochInf]
    norm_num [hφ, hχ, ch08P]
  obtain ⟨t,ht,rfl⟩ := (Disk.mk h0 hq).root (by decide : 0 < 7)
  rw [show (t^7)^7 = t^49 by ring, ← row_zero]
  obtain ⟨ha,hc,hp⟩ := ht.products
  refine ⟨ha, hc, quartic _ _ _ _ _ _ ha hp ht.fourth ?_⟩
  rw [← row_table]
  exact ht.minors