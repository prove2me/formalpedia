-- Prove2me | solution 1 for RamanujanLostNotebook.PartV.entry_7_4_1_a
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:46:37.515882+00:00
-- url     : https://prove2.me/submissions/6cb829b6-b14f-4006-bad2-dac357d00c1d

import Mathlib
import Definitions.hex_3f.hex_24.Def_RamanujanLostNotebook_PartV_shared_mockPhi6
import Definitions.hex_f5.hex_f5.Def_RamanujanLostNotebook_PartV_shared_qPochInf

open RamanujanLostNotebook.PartV

open Filter Topology
noncomputable section
set_option maxHeartbeats 1200000

private structure Disk (q : ℂ) : Prop where
  nz : q ≠ 0
  lt : ‖q‖ < 1

private abbrev P := qPochInf
private def J (q : ℂ) := P q q
private def sg (j : ℤ) : ℂ := (-1)^j
variable {q p x y : ℂ}

private lemma Disk.pow (h : Disk q) {m : ℕ} (hm : 0 < m) : Disk (q^m) :=
  ⟨pow_ne_zero _ h.nz, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h.lt hm.ne'⟩
private lemma Disk.sq (h : Disk q) : Disk (q^2) := h.pow (by decide)
private lemma Disk.pos (h : Disk q) : 0 < ‖q‖ := norm_pos_iff.mpr h.nz
private lemma Disk.ne (h : Disk q) : 1-q ≠ 0 :=
  sub_ne_zero.mpr fun e => h.lt.ne (e ▸ norm_one : ‖q‖ = 1)
private lemma Disk.plus (h : Disk q) : 1+q ≠ 0 := by
  have hn : Disk (-q) := ⟨neg_ne_zero.mpr h.nz, by simpa using h.lt⟩
  simpa using hn.ne
private lemma Disk.fac (h : Disk q) (hx : Disk x) (n : ℕ) : 1-x*q^n ≠ 0 := by
  apply Disk.ne
  refine ⟨mul_ne_zero hx.nz (pow_ne_zero _ h.nz), ?_⟩
  rw [norm_mul,norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) h.lt.le)) hx.lt

private lemma ps (a q : ℂ) (n : ℕ) :
    qPoch a q (n+1) = qPoch a q n * (1-a*q^n) := Finset.prod_range_succ _ _
private lemma Disk.pm (h : Disk q) (a : ℂ) : Multipliable fun i : ℕ => 1-a*q^i := by
  simp only [sub_eq_add_neg]
  exact multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one h.lt).mul_left a).neg.norm)
private lemma Disk.plim (h : Disk q) (a : ℂ) :
    Tendsto (qPoch a q) atTop (𝓝 (P a q)) := (h.pm a).hasProd.tendsto_prod_nat
private lemma Disk.pnz (h : Disk q) (hx : Disk x) : P x q ≠ 0 := by
  simp only [P,qPochInf,sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (fun i => by simpa [sub_eq_add_neg] using h.fac hx i)
    (((summable_geometric_of_norm_lt_one h.lt).mul_left x).neg.norm)
private lemma Disk.jnz (h : Disk q) : J q ≠ 0 := h.pnz h
private lemma Disk.split (h : Disk q) : J q = P q (q^2) * J (q^2) := by
  apply HasProd.tprod_eq
  apply HasProd.even_mul_odd
  · simp only [pow_mul]; exact (h.sq.pm q).hasProd
  · simp only [pow_succ' q (2*_ : ℕ),pow_mul,← mul_assoc,← pow_two]
    exact (h.sq.pm (q^2)).hasProd

private lemma zp (r : ℂ) (a : ℕ) (j : ℤ) : (r^a)^j = r^((a:ℤ)*j) := by
  rw [zpow_mul,zpow_natCast]
private lemma sg_add (i j : ℤ) : sg (i+j) = sg i * sg j := zpow_add₀ (by norm_num) _ _
private lemma sg_neg (i : ℤ) : sg (-i) = sg i := by
  simp only [sg,zpow_neg,← inv_zpow,inv_neg,inv_one]
private lemma sg_s (i : ℤ) : sg (i+1) = -sg i := by rw [sg_add]; simp [sg]
private lemma sg_n (i : ℤ) : ‖sg i‖ = 1 := by simp [sg,norm_zpow]
private lemma sg_sq (i : ℤ) : sg i * sg i = 1 := by
  rw [← sg_add,← two_mul,sg,zpow_mul]; norm_num

private lemma Disk.geo (h : Disk q) : Summable fun j : ℤ => ‖q‖ ^ |j| := by
  have ht := summable_geometric_of_lt_one (norm_nonneg q) h.lt
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro ht ht
private lemma Disk.gauss (h : Disk q) (a b c : ℤ) (ha : 0 < a) :
    Summable fun j : ℤ => ‖q‖ ^ (a*j^2+b*j+c) := by
  refine .of_nonneg_of_le (fun j => zpow_nonneg (norm_nonneg _) _)
    (f := fun j => ‖q‖ ^ (c-(|b|+1)^2) * ‖q‖ ^ |j|) (fun j => ?_) (h.geo.mul_left _)
  rw [← zpow_add₀ h.pos.ne']
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  have hh := neg_abs_le (b*j)
  rw [abs_mul] at hh
  nlinarith [sq_abs j,sq_nonneg (|j| - (|b|+1)),sq_nonneg (|b|+1),
    mul_le_mul_of_nonneg_right ha (sq_nonneg j),abs_nonneg j,
    mul_nonneg (abs_nonneg b) (abs_nonneg j)]

private lemma boundLim {f : ℕ → ℂ} {a : ℂ} (hf : Tendsto f atTop (𝓝 a)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖f n‖ ≤ B := by
  obtain ⟨B,hB⟩ := hf.norm.bddAbove_range
  exact ⟨B,(norm_nonneg _).trans (hB ⟨0,rfl⟩),fun n => hB ⟨n,rfl⟩⟩
private lemma smulB {ι : Type} {f g : ι → ℂ} {B : ℝ} (hf : Summable f)
    (hg : ∀ i, ‖g i‖ ≤ B) : Summable fun i => f i * g i := by
  apply (hf.norm.mul_right B).of_norm_bounded
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _)
private lemma shift (f : ℤ → ℂ) (i : ℤ) : ∑' j, f (j+i) = ∑' j, f j :=
  (Equiv.addRight i).tsum_eq f

-- Zero extension makes both boundary terms in the finite Bailey kernel automatic.
private def Iq (q : ℂ) (i : ℤ) : ℂ := if 0 ≤ i then (qPoch q q i.toNat)⁻¹ else 0
private def K (q : ℂ) (n : ℕ) (j : ℤ) := Iq q (n+j) * Iq q (n-j)
private def M (q : ℂ) (n : ℕ) (a : ℤ → ℂ) := ∑' j, K q n j * a j

private lemma iNat (q : ℂ) (n : ℕ) : Iq q n = (qPoch q q n)⁻¹ := by simp [Iq]
private lemma Disk.ip (h : Disk q) (i : ℤ) : Iq q (i-1) = (1-q^i)*Iq q i := by
  by_cases hi : 0 < i
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = ((n+1 : ℕ) : ℤ) := ⟨(i-1).toNat, by omega⟩
    rw [hn,show ((n+1 : ℕ) : ℤ)-1 = n by omega,iNat,iNat,ps,zpow_natCast,pow_succ']
    have ht := h.fac h n
    field_simp
  by_cases he : i = 0
  · simp [he,Iq]
  simp [Iq,show ¬0 ≤ i by omega,show ¬1 ≤ i by omega]
private lemma Disk.inext (h : Disk q) (n : ℕ) :
    (1-q^(n+1))*Iq q (↑(n+1 : ℕ)) = Iq q n := by
  rw [← zpow_natCast,← h.ip,show ((n+1:ℕ):ℤ)-1 = n by omega]
private lemma Disk.ilim (h : Disk q) :
    Tendsto (fun n : ℕ => Iq q n) atTop (𝓝 (J q)⁻¹) := by
  simp_rw [iNat]
  exact (h.plim q).inv₀ h.jnz
private lemma Disk.ib (h : Disk q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖Iq q i‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := boundLim h.ilim
  refine ⟨B,hB,fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · simpa [hi] using hb i.toNat
  simp [Iq,hi,hB]

private def R (p : ℂ) (a b : ℕ) (f : ℤ → ℂ) := ∑' j, Iq p (a+j)*Iq p (b-j)*f j
private lemma rs (p : ℂ) (a b : ℕ) (f : ℤ → ℂ) :
    Summable fun j => Iq p (a+j)*Iq p (b-j)*f j := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(a : ℤ)) b)
  intro j hj
  rw [Finset.mem_Icc] at hj
  rcases lt_or_ge j (-(a : ℤ)) with h|h
  · simp [Iq,show ¬0 ≤ (a:ℤ)+j by omega]
  simp [Iq,show ¬j ≤ (b:ℤ) by omega]
private lemma ks (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : Summable fun j => K q n j * a j :=
  rs q n n a
private lemma m0 (q : ℂ) (a : ℤ → ℂ) : M q 0 a = a 0 := by
  unfold M
  rw [tsum_eq_single 0]
  · simp [K,Iq,qPoch]
  intro j hj
  rcases hj.lt_or_gt with h|h
  · simp [K,Iq,h.not_ge]
  simp [K,Iq,h.not_ge]
private lemma kneg (q : ℂ) (n : ℕ) (j : ℤ) : K q n (-j) = K q n j := by
  simp [K,sub_eq_add_neg,mul_comm]
private lemma Disk.klim (h : Disk q) (i : ℤ) :
    Tendsto (fun n : ℕ => Iq q (n+i)) atTop (𝓝 (J q)⁻¹) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℤ)+i).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+i.natAbs)] with n hn using by omega
  refine (h.ilim.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  simp [show 0 ≤ (n : ℤ)+i by omega]
private lemma Disk.ml (h : Disk q) {a : ℤ → ℂ} (ha : Summable a) :
    Tendsto (fun n => M q n a) atTop (𝓝 ((J q)⁻¹ * (J q)⁻¹ * ∑' j, a j)) := by
  obtain ⟨B,hB,hb⟩ := h.ib
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (ha.norm.mul_left (B*B)) (fun j => ?_) ?_
  · simpa only [K,sub_eq_add_neg] using (((h.klim j).mul (h.klim (-j))).mul_const (a j))
  exact Eventually.of_forall fun n j => by
    simp only [K,norm_mul]
    gcongr <;> apply hb

-- Finite Jacobi identity, first advancing just the right endpoint.
private lemma Disk.rr (h : Disk p) {f : ℤ → ℂ}
    (hf : ∀ j, f (j+1) = -x*p^j*f j) (a b : ℕ) :
    (1-p^(a+b+1))*R p a (b+1) f = (1-x*p^b)*R p a b f := by
  unfold R
  rw [sub_mul 1 (x*p^b),one_mul]
  conv_rhs => rhs; rhs; rw [← shift _ (-1)]
  have hs := (rs p a b f).comp_injective (i := fun j => j+(-1)) (by simp [Function.Injective])
  simp only [Function.comp_def] at hs
  rw [← tsum_mul_left,← tsum_mul_left,← (rs ..).tsum_sub (hs.mul_left _)]
  apply tsum_congr
  intro j
  have e := hf (j-1)
  rw [sub_add_cancel] at e
  have u : p^b = p^((b:ℤ)+1-j)*p^(j-1) := by rw [← zpow_add₀ h.nz]; ring_nf; simp
  have v : p^(a+b+1) = p^((b:ℤ)+1-j)*p^((a:ℤ)+j) := by
    rw [← zpow_add₀ h.nz,show (b:ℤ)+1-j+(a+j)=↑(a+b+1:ℕ) by omega,zpow_natCast]
  simp only [Nat.cast_add,Nat.cast_one,← sub_eq_add_neg,
    show (b:ℤ)-(j-1)=b+1-j by ring,show (a:ℤ)+(j-1)=a+j-1 by ring,
    show (b:ℤ)-j=b+1-j-1 by ring]
  rw [h.ip,h.ip,u,v,e]
  ring

private lemma rflip (p : ℂ) (f : ℤ → ℂ) (a b : ℕ) :
    R p a b f = R p b a (fun j => f (-j)) := by
  unfold R
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => Iq p (a+j)*Iq p (b-j)*f j)]
  apply tsum_congr
  intro j
  simp only [Equiv.neg_apply,sub_neg_eq_add,← sub_eq_add_neg]
  ring

private lemma Disk.finiteJac (h : Disk p) {f : ℤ → ℂ} (h0 : f 0 = 1)
    (hf : ∀ j, f (j+1) = -x*p^j*f j) (hg : ∀ j, f (-(j+1)) = -y*p^j*f (-j)) (n : ℕ) :
    M p n f = Iq p (↑(2*n:ℕ)) * qPoch x p n * qPoch y p n := by
  induction n with
  | zero => simp [m0,h0,qPoch,Iq]
  | succ n ih =>
    change R p (n+1) (n+1) _ = _
    change R p n n _ = _ at ih
    have e := h.rr (f := fun j => f (-j)) hg n n
    rw [← rflip,← rflip] at e
    have ne := (h.pow (show 0 < n+n+1 by omega)).ne
    have nf := (h.pow (show 0 < n+1+n+1 by omega)).ne
    apply mul_left_cancel₀ ne
    apply mul_left_cancel₀ nf
    rw [mul_left_comm _ _ (R ..),h.rr hf,mul_left_comm _ _ (R ..),e,ih,ps,ps]
    rw [show 2*(n+1)=n+1+n+1 by omega,
      show n+1+n=n+n+1 by omega,show 2*n=n+n by omega,
      ← h.inext (n+n),← h.inext (n+n+1)]
    ring

private def G (q : ℂ) (a b j : ℤ) := sg j * q^(a*j^2+b*j)
private lemma Disk.gs (h : Disk q) (a b : ℤ) (ha : 0 < a) : Summable (G q a b) := by
  apply (h.gauss a b 0 ha).of_norm_bounded
  intro j
  simp [G,sg_n,norm_zpow]

private lemma Disk.gaussJac (h : Disk q) (a b : ℤ) (c d e : ℕ)
    (hc : (c:ℤ) = 2*a) (hd : (d:ℤ) = a+b) (he : (e:ℤ) = a-b) (ha : 0 < a) (n : ℕ) :
    M (q^c) n (G q a b) =
      Iq (q^c) (↑(2*n:ℕ)) * qPoch (q^d) (q^c) n * qPoch (q^e) (q^c) n := by
  apply (h.pow (show 0 < c by omega)).finiteJac
  · simp [G,sg]
  · intro j
    rw [G,G,sg_s,zp,hc,← zpow_natCast q d,hd,
      show a*(j+1)^2+b*(j+1) = a+b+2*a*j+(a*j^2+b*j) by ring,
      zpow_add₀ h.nz,zpow_add₀ h.nz]
    ring
  · intro j
    rw [G,G,sg_neg,sg_neg,sg_s,zp,hc,← zpow_natCast q e,he,
      show a*(-(j+1))^2+b*(-(j+1)) = a-b+2*a*j+(a*(-j)^2+b*(-j)) by ring,
      zpow_add₀ h.nz,zpow_add₀ h.nz]
    ring

private lemma Disk.jtp (h : Disk q) (a b : ℤ) (c d e : ℕ)
    (hc : (c:ℤ) = 2*a) (hd : (d:ℤ) = a+b) (he : (e:ℤ) = a-b) (ha : 0 < a) :
    ∑' j, G q a b j = J (q^c) * P (q^d) (q^c) * P (q^e) (q^c) := by
  have hp := h.pow (show 0 < c by omega)
  have hs := hp.ml (h.gs a b ha)
  simp_rw [h.gaussJac a b c d e hc hd he ha] at hs
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have eq := tendsto_nhds_unique hs (((hp.ilim.comp ht).mul (hp.plim (q^d))).mul (hp.plim (q^e)))
  have hj := hp.jnz
  field_simp at eq
  linear_combination eq

private lemma Disk.pent (h : Disk q) : ∑' j, G q 3 1 j = J (q^2) := by
  rw [h.jtp 3 1 6 4 2 rfl rfl rfl (by decide)]
  have e (n : ℕ) : qPoch (q^2) (q^2) (3*n) =
      qPoch (q^6) (q^6) n * qPoch (q^4) (q^6) n * qPoch (q^2) (q^6) n := by
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      rw [show 3*(n+1)=3*n+2+1 by omega,ps,ps,ps,ih,ps,ps,ps,pow_succ,pow_succ,
        pow_mul,show (q^2)^3=q^6 by ring]
      ring
  have hp := h.pow (show 0 < 6 by decide)
  have ht : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 3*n; omega) tendsto_id
  have hl := (h.sq.plim (q^2)).comp ht
  simp only [Function.comp_def,e] at hl
  exact tendsto_nhds_unique (((hp.plim (q^6)).mul (hp.plim (q^4))).mul (hp.plim (q^2))) hl

private lemma Disk.eulerZero (h : Disk q) (n : ℕ) : M (q^2) (n+1) (G q 1 (-1)) = 0 := by
  rw [h.gaussJac 1 (-1) 2 0 2 rfl rfl rfl (by decide)]
  have e : qPoch (q^0) (q^2) (n+1) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    simp
  rw [e,mul_zero,zero_mul]

private lemma Disk.plusZ (h : Disk q) (t : ℤ) : 1+q^t ≠ 0 := by
  have u (i : ℕ) : 1+q^i ≠ 0 := by
    cases i with
    | zero => norm_num
    | succ i => exact (h.pow (Nat.succ_pos i)).plus
  rcases le_or_gt 0 t with ht|ht
  · simpa only [← zpow_natCast,Int.toNat_of_nonneg ht] using u t.toNat
  have e := u (-t).toNat
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_neg] at e
  have := zpow_ne_zero t h.nz
  intro he
  apply e
  field_simp
  linear_combination he

private def L (q : ℂ) (t : ℤ) := (1+q^t)⁻¹
private lemma Disk.lneg (h : Disk q) (t : ℤ) : L q (-t) = q^t * L q t := by
  have := zpow_ne_zero t h.nz
  rw [L,L,zpow_neg,show 1+(q^t)⁻¹=(1+q^t)/q^t by field_simp; ring,inv_div,div_eq_mul_inv]
private lemma Disk.lb (h : Disk q) : ∃ B : ℝ, ∀ t, ‖L q t‖ ≤ B := by
  have hl := (tendsto_const_nhds (x := (1:ℂ))).add
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt)
  obtain ⟨B,_,hb⟩ := boundLim (hl.inv₀ (by norm_num))
  have u (i : ℕ) : ‖L q i‖ ≤ B := by simpa only [L,zpow_natCast] using hb i
  refine ⟨B,fun t => ?_⟩
  rcases le_or_gt 0 t with ht|ht
  · simpa only [Int.toNat_of_nonneg ht] using u t.toNat
  rw [show t = -↑(-t).toNat by omega,h.lneg,norm_mul,zpow_natCast,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h.lt.le)).trans (u _)

-- A Gaussian convolution realizes the finite partial theta coefficients.
-- Its two reflections supply the boundary term and the homogeneous shift.
private def F (q : ℂ) (j t : ℤ) := sg t * q^(j^2+j+(t-j)^2) * L q t
private def A (q : ℂ) (j : ℤ) := ∑' t, F q j t
private def Theta (q : ℂ) := ∑' t, G q 1 0 t

private lemma Disk.fs (h : Disk q) : Summable (Function.uncurry (F q)) := by
  obtain ⟨B,hb⟩ := h.lb
  have g := (h.gauss 1 1 0 (by decide)).mul_of_nonneg (h.gauss 1 0 0 (by decide))
    (fun i => zpow_nonneg (norm_nonneg _) _) (fun i => zpow_nonneg (norm_nonneg _) _)
  have s := g.comp_injective (i := fun v : ℤ × ℤ => (v.1,v.2-v.1)) (by
    rintro ⟨j,t⟩ ⟨k,u⟩ e
    simp only [Prod.mk.injEq] at e ⊢
    omega)
  apply (s.mul_right B).of_norm_bounded
  rintro ⟨j,t⟩
  simp only [Function.uncurry,F,norm_mul,sg_n,one_mul,norm_zpow,Function.comp_apply,
    zero_mul,add_zero,← zpow_add₀ h.pos.ne']
  exact mul_le_mul_of_nonneg_left (hb t) (zpow_nonneg (norm_nonneg _) _)

private lemma Disk.fneg (h : Disk q) (j t : ℤ) :
    F q (-j) (-t) = sg t * q^(j^2-j+(t-j)^2+t) * L q t := by
  rw [F,sg_neg,h.lneg,show (-j)^2+-j+(-t- -j)^2=j^2-j+(t-j)^2 by ring,
    zpow_add₀ h.nz (j^2-j+(t-j)^2) t]
  ring

private lemma Disk.reflect (h : Disk q) (j : ℤ) :
    A q (-j) + (q^2)^(-j)*A q j = G q 1 (-1) j * Theta q := by
  unfold A Theta
  rw [← (Equiv.neg ℤ).tsum_eq (F q (-j)),← tsum_mul_left,← shift (G q 1 0) (-j),
    ← tsum_mul_left]
  have sf (k : ℤ) : Summable (F q k) := h.fs.prod_factor k
  have s := (sf (-j)).comp_injective (Equiv.neg ℤ).injective
  simp only [Function.comp_def] at s
  rw [← s.tsum_add ((sf j).mul_left _)]
  apply tsum_congr
  intro t
  change F q (-j) (-t) + (q^2)^(-j)*F q j t = _
  rw [h.fneg,F,zp,G,G,sg_add,sg_neg]
  simp only [one_mul,zero_mul,add_zero,← sub_eq_add_neg t j]
  rw [show j^2+-1*j=j^2-j by ring,show j^2+j+(t-j)^2=j^2-j+(t-j)^2+2*j by ring,
    zpow_add₀ h.nz (j^2-j+(t-j)^2) t,zpow_add₀ h.nz (j^2-j+(t-j)^2) (2*j),
    zpow_add₀ h.nz (j^2-j) ((t-j)^2)]
  have hs := sg_sq j
  have u : q^((2:ℤ) * -j) * q^(2*j) = 1 := by
    rw [← zpow_add₀ h.nz,show 2* -j+2*j=0 by ring,zpow_zero]
  push_cast
  have v : (1+q^t)*L q t = 1 := mul_inv_cancel₀ (h.plusZ t)
  linear_combination
    sg t * q^(j^2-j) * q^((t-j)^2) * (L q t * u + v - hs)

private lemma zeroOdd (q : ℂ) (a : ℤ) : ∑' t, G q a (-a) t = 0 := by
  have e := (Equiv.subLeft (1:ℤ)).tsum_eq (G q a (-a))
  have eq (t : ℤ) : G q a (-a) (1-t) = -G q a (-a) t := by
    rw [G,G,show 1-t = -t+1 by ring,sg_s,sg_neg,
      show a*(-t+1)^2+-a*(-t+1) = a*t^2+-a*t by ring]
    ring
  simp only [Equiv.subLeft_apply,eq,tsum_neg] at e
  linear_combination -e/2

private lemma Disk.reflectNext (h : Disk q) (j : ℤ) :
    A q (-(j+1)) = -q*(q^2)^j*A q j := by
  have eq : A q (-(j+1)) + q*(q^2)^j*A q j =
      (sg j*q^((j+1)^2)) * ∑' t, G q 1 (-1) t := by
    unfold A
    rw [← (Equiv.neg ℤ).tsum_eq (F q (-(j+1))),← tsum_mul_left,← shift (G q 1 (-1)) (-j),
      ← tsum_mul_left]
    have sf (k : ℤ) : Summable (F q k) := h.fs.prod_factor k
    have s := (sf (-(j+1))).comp_injective (Equiv.neg ℤ).injective
    simp only [Function.comp_def] at s
    rw [← s.tsum_add ((sf j).mul_left _)]
    apply tsum_congr
    intro t
    change F q (-(j+1)) (-t) + q*(q^2)^j*F q j t = _
    let d := (j+1)^2+((t-j)^2-(t-j))
    have u : q*(q^2)^j*q^(j^2+j+(t-j)^2) = q^d*q^t := by
      rw [zp,← zpow_add₀ h.nz d t]
      conv_lhs => lhs; lhs; rw [← zpow_one q]
      rw [← zpow_add₀ h.nz,← zpow_add₀ h.nz]
      congr 1; unfold d; push_cast; ring
    rw [h.fneg,show (j+1)^2-(j+1)+(t-(j+1))^2+t=d by unfold d; ring,F,G,sg_add,sg_neg,
      show 1*(t+-j)^2+-1*(t+-j)=(t-j)^2-(t-j) by ring]
    have v : (1+q^t)*L q t = 1 := mul_inv_cancel₀ (h.plusZ t)
    have w : q^((j+1)^2)*q^((t-j)^2-(t-j)) = q^d := (zpow_add₀ h.nz _ _).symm
    linear_combination sg t * L q t * u + sg t * q^d * v -
      sg t * (sg j * sg j * w + q^d * sg_sq j)
  rw [zeroOdd q 1,mul_zero] at eq
  linear_combination eq

private lemma Disk.pairStep (h : Disk q) (n : ℕ) :
    M (q^2) n (A q) =
      (1+q^(2*n+1))*(1+q^(2*n+2))*M (q^2) (n+1) (A q) := by
  let p := q^2
  let X := p^(n+1)
  have hp : Disk p := h.sq
  have e : M p (n+1) (fun j => p^(-j)*A q j) = -M p (n+1) (A q) := by
    have s : M p (n+1) (fun j => A q (-j)) + M p (n+1) (fun j => p^(-j)*A q j) =
        M p (n+1) (G q 1 (-1)) * Theta q := by
      unfold M
      rw [← (ks ..).tsum_add (ks ..),← tsum_mul_right]
      apply tsum_congr
      intro j
      rw [← mul_add,h.reflect,mul_assoc]
    have r : M p (n+1) (fun j => A q (-j)) = M p (n+1) (A q) :=
      (rflip p (A q) _ _).symm
    rw [r,h.eulerZero,zero_mul] at s
    linear_combination s
  have right : R p (n+1) n (A q) = (1+X)*M p (n+1) (A q) := by
    rw [add_mul,one_mul,← sub_neg_eq_add,← mul_neg,← e]
    unfold R M
    rw [← tsum_mul_left,← (ks ..).tsum_sub ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    rw [show (n:ℤ)-j=↑(n+1:ℕ)-j-1 by omega,hp.ip,K,
      sub_eq_add_neg _ j,zpow_add₀ hp.nz,zpow_natCast]
    unfold X
    ring
  have flip : R p (n+1) n (A q) =
      R p (n+1) n (fun j => -q*p^j*A q j) := by
    unfold R
    rw [← (Equiv.subLeft (-1:ℤ)).tsum_eq (fun j => Iq p (↑(n+1:ℕ)+j)*Iq p (n-j)*A q j)]
    apply tsum_congr
    intro j
    rw [Equiv.subLeft_apply,show (↑(n+1:ℕ):ℤ)+(-1-j)=n-j by omega,
      show (n:ℤ)-(-1-j)=↑(n+1:ℕ)+j by omega,show -1-j=-(j+1) by ring,h.reflectNext]
    unfold p
    ring
  have left : M p n (A q) = (1+q^(2*n+1))*R p (n+1) n (A q) := by
    rw [add_mul,one_mul]
    conv_rhs => rhs; rhs; rw [flip]
    change R p n n (A q) = _
    unfold R
    rw [← tsum_mul_left,← (rs ..).tsum_add ((rs ..).mul_left _)]
    apply tsum_congr
    intro j
    rw [show (n:ℤ)+j=↑(n+1:ℕ)+j-1 by omega,hp.ip,zpow_add₀ hp.nz,zpow_natCast,
      pow_succ q (2*n),pow_mul,pow_succ p]
    unfold p
    ring
  rw [left,right,show q^(2*n+2)=X by unfold X p; rw [← pow_mul]; congr 1]
  ring

private lemma Disk.pair (h : Disk q) (n : ℕ) :
    M (q^2) n (A q) * qPoch (-q) q (2*n) = Theta q / 2 := by
  induction n with
  | zero =>
    have e := h.reflect 0
    simp [G,sg] at e
    simp [m0,qPoch]
    linear_combination e/2
  | succ n ih =>
    rw [h.pairStep] at ih
    rw [show 2*(n+1)=2*n+1+1 by omega,ps,ps]
    rw [pow_succ' q (2*n+1),pow_succ' q (2*n)] at ih
    linear_combination ih

-- The column recurrence for the limiting Bailey transform at base q².
private def wt (q : ℂ) (n : ℕ) := (-1:ℂ)^n*q^(n^2)*qPoch q (q^2) n
private def col (q : ℂ) (j : ℤ) := ∑' n, wt q n * K (q^2) n j

private lemma Disk.ws (h : Disk q) : Summable (wt q) := by
  obtain ⟨B,_,hb⟩ := boundLim (h.sq.plim q)
  refine smulB (f := fun n : ℕ => (-1:ℂ)^n*q^(n^2)) ?_ hb
  apply (summable_geometric_of_lt_one (norm_nonneg q) h.lt).of_norm_bounded
  intro i
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) h.lt.le (Nat.le_self_pow (by decide) _)

private lemma Disk.cs (h : Disk q) (j : ℤ) : Summable fun n => wt q n * K (q^2) n j := by
  obtain ⟨C,hC,hc⟩ := h.sq.ib
  refine smulB h.ws (B := C*C) fun n => ?_
  rw [K,norm_mul]; gcongr <;> exact hc _

private lemma Disk.colstep (h : Disk q) (j : ℕ) :
    col q (↑(j+1:ℕ)) = -q*(q^2)^j*col q j := by
  let p := q^2
  have hp : Disk p := h.sq
  let g := fun n : ℕ => wt q n * K p n j * (1-p^((n:ℤ)-j))
  have gs : Summable g := by
    have hn := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp.lt
    obtain ⟨_,_,hb⟩ := boundLim ((tendsto_const_nhds (x := (1:ℂ))).sub (hn.div_const (p^j)))
    simp only [g,zpow_sub₀ hp.nz,zpow_natCast]
    exact smulB (h.cs j) hb
  have eq (n : ℕ) :
      wt q n * K p n (↑(j+1:ℕ)) - (-q*p^j)*(wt q n * K p n j) =
      (1+q*p^j)*(g n - g (n+1)) := by
    let v := wt q n * Iq p ((n:ℤ)+j+1) * Iq p ((n:ℤ)-j)
    have a : wt q n * K p n (↑(j+1:ℕ)) = v*(1-p^((n:ℤ)-j)) := by
      rw [K,show (n:ℤ)-↑(j+1:ℕ)=n-j-1 by omega,hp.ip,
        show (n:ℤ)+↑(j+1:ℕ)=n+j+1 by omega]
      unfold v; ring
    have b : wt q n * K p n j = v*(1-p*p^n*p^j) := by
      have r := hp.ip ((n:ℤ)+j+1)
      rw [add_sub_cancel_right,zpow_add₀ hp.nz,zpow_add₀ hp.nz,zpow_natCast,zpow_natCast,
        zpow_one] at r
      rw [K,r]; unfold v; ring
    have c : g (n+1) = v*(-q*p^n*(1-q*p^n)) := by
      have r : wt q (n+1) = wt q n * (-q*p^n*(1-q*p^n)) := by
        rw [wt,wt,ps,show (n+1)^2=n^2+2*n+1 by ring,pow_succ,pow_succ,pow_add,pow_mul]
        unfold p; ring
      unfold g
      rw [r,K,mul_assoc _ (Iq .. * _),mul_assoc (Iq ..),mul_comm (Iq p (↑(n+1:ℕ)-j)),← hp.ip,
        show (↑(n+1:ℕ):ℤ)-j-1=n-j by omega,show (↑(n+1:ℕ):ℤ)+j=n+j+1 by omega]
      unfold v; ring
    rw [a,b,c,show g n=v*(1-p*p^n*p^j)*(1-p^((n:ℤ)-j)) by unfold g; rw [b],
      zpow_sub₀ hp.nz,zpow_natCast,zpow_natCast]
    have := hp.nz
    field_simp
    unfold p; ring
  have gz : g 0 = 0 := by
    cases j with
    | zero => simp [g]
    | succ k => simp [g,K,Iq]
  apply sub_eq_zero.mp
  unfold col
  rw [← tsum_mul_left,← (h.cs _).tsum_sub ((h.cs _).mul_left _)]
  change (∑' n, (wt q n * K p n (↑(j+1:ℕ)) - (-q*p^j)*(wt q n * K p n j))) = 0
  simp_rw [eq]
  rw [tsum_mul_left,gs.tsum_sub ((summable_nat_add_iff 1).mpr gs),gs.tsum_eq_zero_add,gz]
  ring

private lemma Disk.column (h : Disk q) (j : ℤ) :
    col q j = G q 1 0 j * (P q (q^2) * (J (q^2))⁻¹) := by
  have hn (d : ℕ) : col q d = (-1:ℂ)^d*q^(d^2)*col q 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [h.colstep,ih,show (d+1)^2=d^2+2*d+1 by ring,pow_succ (-1:ℂ) d,
        pow_succ q (d^2+2*d),pow_add q (d^2),pow_mul q 2 d]
      ring
  -- Divide the shifted column by its leading Gaussian. Only i = 0 survives.
  let f := fun (d i : ℕ) => (-1:ℂ)^i*q^(i^2+2*i*d)*qPoch q (q^2) (i+d)*
    Iq (q^2) (↑(i+2*d:ℕ))*Iq (q^2) i
  have eq (d : ℕ) : ∑' i, f d i = col q 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d (by norm_num : (-1:ℂ) ≠ 0))
      (pow_ne_zero (d^2) h.nz))
    rw [← hn]
    unfold col
    rw [← (h.cs d).sum_add_tsum_nat_add d]
    have hz : ∑ i ∈ Finset.range d, wt q i*K (q^2) i d = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.mp hi
      simp [K,Iq,show ¬ (d:ℤ) ≤ i by omega]
    rw [hz,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold wt K f
    rw [show (i+d)^2=d^2+(i^2+2*i*d) by ring,pow_add (-1:ℂ),pow_add q (d^2),
      show (↑(i+d:ℕ):ℤ)+d=↑(i+2*d:ℕ) by omega,show (↑(i+d:ℕ):ℤ)-d=i by omega]
    ring
  obtain ⟨B,hB,hb⟩ := h.sq.ib
  obtain ⟨C,hC,hc⟩ := boundLim (h.sq.plim q)
  have lim : Tendsto (fun d => ∑' i, f d i) atTop
      (𝓝 (∑' i : ℕ, if i=0 then P q (q^2) * (J (q^2))⁻¹ else 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg q) h.lt).mul_right (C*B*B)) (fun i => ?_) ?_
    · have ht : Tendsto (fun d : ℕ => i+2*d) atTop atTop :=
        tendsto_atTop_mono (fun d => by change d ≤ i+2*d; omega) tendsto_id
      have hu := (h.sq.plim q).comp (tendsto_add_atTop_nat i)
      by_cases hi : i = 0
      · subst i
        simpa [f,show Iq (q^2) (0:ℤ)=1 by simp [Iq,qPoch]] using hu.mul (h.sq.ilim.comp ht)
      have ht' : Tendsto (fun d : ℕ => i^2+2*i*d) atTop atTop :=
        tendsto_atTop_mono (fun d => by
          change d ≤ i^2+2*i*d
          exact (Nat.le_mul_of_pos_left d (show 0 < 2*i by omega)).trans (Nat.le_add_left ..)) tendsto_id
      have hl := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt).comp ht'
      simpa only [hi,if_false,zero_mul,mul_zero,Function.comp_apply,f,add_comm i] using
        ((((hl.const_mul ((-1:ℂ)^i)).mul hu).mul (h.sq.ilim.comp ht)).mul_const (Iq (q^2) i))
    exact Eventually.of_forall fun d i => by
      simp only [f,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      rw [← mul_assoc _ (C*B),← mul_assoc _ C]
      gcongr 3 <;> first | exact hb _ | exact hc _ |
        exact pow_le_pow_of_le_one (norm_nonneg _) h.lt.le
          ((Nat.le_self_pow (by decide : 2 ≠ 0) i).trans (Nat.le_add_right ..))
  simp_rw [eq] at lim
  have val : col q 0 = P q (q^2) * (J (q^2))⁻¹ := by
    simpa using tendsto_nhds_unique tendsto_const_nhds lim
  have nat (d : ℕ) : col q d = G q 1 0 d * (P q (q^2) * (J (q^2))⁻¹) := by
    rw [hn,val,G,sg,one_mul,zero_mul,add_zero,← Nat.cast_pow,zpow_natCast,zpow_natCast]
  rcases le_or_gt 0 j with hj|hj
  · simpa only [Int.toNat_of_nonneg hj] using nat j.toNat
  have t := nat (-j).toNat
  rw [Int.toNat_of_nonneg (by omega),show col q (-j)=col q j by simp [col,kneg]] at t
  simpa only [G,sg_neg,neg_sq,zero_mul] using t

private def U (q : ℂ) := ∑' j, G q 1 0 j * A q j
private lemma Disk.transform (h : Disk q) :
    J (q^2) * (J q * mockPhi6 q) = 2 * U q := by
  have ha : Summable (A q) := h.fs.prod
  let f := fun (j : ℤ) (n : ℕ) => wt q n * (K (q^2) n j * A q j)
  obtain ⟨C,hC,hc⟩ := h.sq.ib
  have hf : Summable (Function.uncurry f) := by
    apply ((ha.norm.mul_of_nonneg h.ws.norm (fun i => norm_nonneg _) (fun i => norm_nonneg _)).mul_right
      (C*C)).of_norm_bounded
    rintro ⟨j,n⟩
    change ‖wt q n * (K (q^2) n j * A q j)‖ ≤ ‖A q j‖ * ‖wt q n‖ * (C*C)
    simp only [norm_mul,K]
    rw [mul_comm _ ‖A q j‖,← mul_assoc,mul_comm ‖wt q n‖]
    gcongr <;> apply hc
  have row (j) : ∑' n, f j n = (P q (q^2) * (J (q^2))⁻¹) * (G q 1 0 j * A q j) := by
    unfold f
    simp_rw [← mul_assoc (wt q _) (K (q^2) _ j)]
    rw [tsum_mul_right,← col,h.column]
    ring
  have e : ∑' n, wt q n * M (q^2) n (A q) = (P q (q^2) * (J (q^2))⁻¹) * U q := by
    unfold M U
    simp_rw [← tsum_mul_left (a := wt q _)]
    change (∑' n, ∑' j, f j n) = _
    rw [hf.tsum_comm]
    simp_rw [row]
    rw [tsum_mul_left]
  have term (n : ℕ) : wt q n * M (q^2) n (A q) = (Theta q / 2) *
      ((-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (-q) q (2*n)) := by
    have hneg : Disk (-q) := ⟨neg_ne_zero.mpr h.nz, by simpa using h.lt⟩
    have hd : qPoch (-q) q (2*n) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h.fac hneg i
    rw [← h.pair n,wt]
    field_simp
  simp_rw [term,tsum_mul_left] at e
  change Theta q / 2 * mockPhi6 q = _ at e
  have t : Theta q = J (q^2) * P q (q^2) * P q (q^2) := by
    simpa only [Theta,pow_one] using h.jtp 1 0 2 1 1 rfl rfl rfl (by decide)
  rw [t] at e
  rw [h.split]
  have hn := h.sq.jnz
  have hp := h.sq.pnz h
  field_simp at e
  linear_combination e

-- Interchange the two Gaussian variables, then complete the square in
-- each residue class of the Lambert denominator.
private def B (q : ℂ) (t : ℤ) := ∑' j, G q 1 0 j * F q j t

private lemma Disk.swap (h : Disk q) : HasSum (B q) (U q) := by
  let f := fun j t => G q 1 0 j * F q j t
  have hf : Summable (Function.uncurry f) := by
    apply h.fs.norm.of_norm_bounded
    rintro ⟨j,t⟩
    change ‖G q 1 0 j * F q j t‖ ≤ ‖F q j t‖
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simp only [G,norm_mul,sg_n,one_mul,norm_zpow,zero_mul,add_zero]
    simpa using zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le (sq_nonneg j)
  have hs : Summable (B q) := hf.prod_symm.prod
  have e : U q = ∑' t, B q t := by
    unfold U A B
    simp_rw [← tsum_mul_left (a := G q 1 0 _)]
    exact hf.tsum_comm.symm
  rw [e]
  exact hs.hasSum

private lemma Disk.residue (h : Disk q) (k r : ℤ) :
    B q (3*k+r) = (sg r * q^(6*k^2+(4*r+1)*k+r^2) * L q (3*k+r)) *
      ∑' j, G q 3 (1-2*r) j := by
  unfold B
  rw [← shift _ k,← tsum_mul_left]
  apply tsum_congr
  intro j
  have s : sg (3*k+r) = sg k * sg r := by
    rw [show 3*k+r=k+k+k+r by ring,sg_add,sg_add,sg_add,sg_sq,one_mul]
  have e : q^(1*(j+k)^2+0*(j+k)) * q^((j+k)^2+(j+k)+(3*k+r-(j+k))^2) =
      q^(6*k^2+(4*r+1)*k+r^2) * q^(3*j^2+(1-2*r)*j) := by
    rw [← zpow_add₀ h.nz,← zpow_add₀ h.nz]
    congr 1; ring
  rw [G,F,G,sg_add,s]
  linear_combination sg j * sg r * L q (3*k+r) *
    (sg k * sg k * e + q^(6*k^2+(4*r+1)*k+r^2) * q^(3*j^2+(1-2*r)*j) * sg_sq k)

private def lam (q : ℂ) (k : ℤ) := q^(6*k^2+k)*L q (3*k)
private def first (q : ℂ) (k : ℤ) :=
  q^((2*k+1)*(3*k+1))/(1+q^(3*k+1))
private def second (q : ℂ) (m : ℕ) :=
  q^((m+1)*(6*m+7))/(1-q^(m+1)+q^(2*(m+1)))

private lemma Disk.b0 (h : Disk q) (k : ℤ) : B q (3*k) = J (q^2)*lam q k := by
  have e := h.residue k 0
  norm_num [show sg 0 = 1 by simp [sg]] at e
  rw [e,h.pent,lam]
  ring
private lemma Disk.b1 (h : Disk q) (k : ℤ) : B q (3*k+1) = -J (q^2)*first q k := by
  have g : ∑' j, G q 3 (-1) j = J (q^2) := by
    rw [← h.pent,← (Equiv.neg ℤ).tsum_eq (G q 3 1)]
    apply tsum_congr
    intro j
    simp [G,sg_neg]
  rw [h.residue,show 1-2*(1:ℤ) = -1 by decide,g,first,show sg 1 = -1 by simp [sg],
    show 6*k^2+(4*1+1)*k+1^2 = (2*k+1)*(3*k+1) by ring,L]
  ring
private lemma Disk.b2 (h : Disk q) (k : ℤ) : B q (3*k+2) = 0 := by
  rw [h.residue,show 1-2*(2:ℤ) = -3 by decide,zeroOdd,mul_zero]

private def thirds : Fin 3 × ℤ ≃ ℤ where
  toFun v := 3*v.2+v.1.val
  invFun t := (⟨(t%3).toNat,by omega⟩,t/3)
  left_inv := by
    rintro ⟨⟨i,hi⟩,k⟩
    apply Prod.ext
    · apply Fin.ext; dsimp; omega
    · dsimp; omega
  right_inv := by intro t; dsimp; omega

private lemma Disk.splitSum (h : Disk q) :
    Summable (lam q) ∧ Summable (first q) ∧
    U q = J (q^2)*(∑' k, lam q k) + -J (q^2)*(∑' k, first q k) := by
  have s := h.swap.summable
  have s0 : Summable (fun k : ℤ => B q (3*k)) :=
    s.comp_injective (i := fun k : ℤ => 3*k) (by intro i j e; change 3*i = 3*j at e; omega)
  have s1 : Summable (fun k : ℤ => B q (3*k+1)) :=
    s.comp_injective (i := fun k : ℤ => 3*k+1) (by intro i j e; change 3*i+1 = 3*j+1 at e; omega)
  simp_rw [h.b0] at s0
  simp_rw [h.b1] at s1
  refine ⟨(summable_mul_left_iff h.sq.jnz).mp s0,
    (summable_mul_left_iff (neg_ne_zero.mpr h.sq.jnz)).mp s1,?_⟩
  rw [← h.swap.tsum_eq,← thirds.tsum_eq (B q)]
  have ht := s.comp_injective thirds.injective
  simp only [Function.comp_def] at ht
  rw [ht.tsum_prod,tsum_fintype,Fin.sum_univ_three]
  change (∑' k, B q (3*k+((0:ℕ):ℤ))) + (∑' k, B q (3*k+((1:ℕ):ℤ))) +
    (∑' k, B q (3*k+((2:ℕ):ℤ))) = _
  simp [h.b0,h.b1,h.b2,tsum_mul_left,tsum_neg]

private lemma Disk.fold (h : Disk q) (m : ℕ) :
    lam q ((m:ℤ)+1) + lam q (-((m:ℤ)+1)) = second q m := by
  let k := (m:ℤ)+1
  let x := q^(m+1)
  have u : q^k = x := by rw [show k=↑(m+1:ℕ) by omega,zpow_natCast]
  have v : q^(3*k) = x^3 := by rw [← u,mul_comm,zpow_mul]; norm_num
  have d : 1+x^3 ≠ 0 := by rw [← v]; exact h.plusZ _
  have c : 1-x+x^2 ≠ 0 := by
    intro e
    apply d
    linear_combination (1+x)*e
  have a : q^(6*k^2+k) = q^((m+1)*(6*m+7)) := by
    rw [← zpow_natCast]; congr 1; unfold k; push_cast; ring
  have b : q^(6*(-k)^2+-k)*q^(3*k) = q^((m+1)*(6*m+7))*x := by
    rw [← a,← u,← zpow_add₀ h.nz,← zpow_add₀ h.nz]; congr 1; ring
  change lam q k + lam q (-k) = _
  rw [lam,lam,show 3*(-k)=-(3*k) by ring,h.lneg,← mul_assoc,b,a,L,v,second,
    mul_comm 2 (m+1),pow_mul q (m+1) 2]
  change q^((m+1)*(6*m+7))*(1+x^3)⁻¹ + q^((m+1)*(6*m+7))*x*(1+x^3)⁻¹ =
    q^((m+1)*(6*m+7))/(1-x+x^2)
  field_simp
  ring

private lemma Disk.foldSum (h : Disk q) (hs : Summable (lam q)) :
    Summable (second q) ∧ ∑' k, lam q k = 1/2 + ∑' m, second q m := by
  have sp : Summable (fun m : ℕ => lam q ((m:ℤ)+1)) :=
    hs.comp_injective (i := fun m : ℕ => (m:ℤ)+1) (by simp [Function.Injective])
  have sn : Summable (fun m : ℕ => lam q (-((m:ℤ)+1))) :=
    hs.comp_injective (i := fun m : ℕ => -((m:ℤ)+1)) (by simp [Function.Injective])
  have e : second q = fun m : ℕ => lam q ((m:ℤ)+1) + lam q (-((m:ℤ)+1)) :=
    funext fun m => (h.fold m).symm
  rw [e]
  refine ⟨sp.add sn,?_⟩
  rw [tsum_of_add_one_of_neg_add_one sp sn,sp.tsum_add sn,show lam q 0 = 1/2 by norm_num [lam,L]]
  ring

theorem solution(q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ S T : ℂ,
      HasSum (fun n : ℤ => q ^ ((2 * n + 1) * (3 * n + 1)) / (1 + q ^ (3 * n + 1))) S ∧
      HasSum (fun m : ℕ => q ^ ((m + 1) * (6 * m + 7)) / (1 - q ^ (m + 1) + q ^ (2 * (m + 1)))) T ∧
      qPochInf q q * mockPhi6 q = 1 - 2 * S + 2 * T := by
  have h : Disk q := ⟨hq0,hq⟩
  obtain ⟨hl,hs,e⟩ := h.splitSum
  obtain ⟨ht,f⟩ := h.foldSum hl
  refine ⟨_,_,hs.hasSum,ht.hasSum,?_⟩
  change J q * mockPhi6 q = 1 - 2 * (∑' k, first q k) + 2 * (∑' m, second q m)
  apply mul_left_cancel₀ h.sq.jnz
  rw [h.transform,e,f]
  ring