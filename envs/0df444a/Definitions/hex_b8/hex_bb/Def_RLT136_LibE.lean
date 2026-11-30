-- Prove2me | Definitions.hex_b8.hex_bb.Def_RLT136_LibE
-- name    : RLT136_LibE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:15:36.451643+00:00
-- url     : https://prove2.me/theorems/b8bbc64b-6c5d-504c-8dd4-1ec7c9790914
-- title:
--   Lemma 4.1 infrastructure: reduction mod P and norm-generator count
-- statement:
--   Infrastructure library for Lemma 4.1 of the Ramanujan 2-lift tower paper (KPV, STOC 2027 #136). It builds on `RLT136_LibD`.
--
--   1. The explicit lattice $E_0=\mathcal O_F\langle 1,\eta i,\eta u,v\rangle$ equals the level-zero Eichler order (`base_eq_level`).
--   2. The reduction map $\rho:E_0\to M_2(\mathbb F_p)$ at the prime $P=(p,\omega-s)$, with $i\mapsto\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ and $j\mapsto\begin{pmatrix}x&y\\y&-x\end{pmatrix}$ where $x^2+y^2=-3$. It is a surjective ring map with kernel $\pi E_0$, and it is compatible with $\operatorname{nrd}=\det$, $\operatorname{trd}=\operatorname{tr}$ and conjugation $=\operatorname{adj}$.
--   3. Column lines of rank-one $2\times2$ matrices.
--   4. Local principality of the right ideal $gL+\pi L$ when $\operatorname{nrd}(g)=\pi w$ with $w\notin P$.
--   5. The counting theorem `norm_generators_count_NG`: $\#\{x\in E_0:\operatorname{nrd}x=\pi\}/\pm=p+1$, assuming $|\mathrm{Cl}(E_0)|=1$.
--
--   These are auxiliary lemmas packaged as a definition unit, so that later proofs can import them without recompiling.
-- source:
--   Ramanujan 2-lift towers via Hilbert modular forms (mission paper 136), Sections 3-4; supporting library for the formalization

import Definitions.hex_8d.hex_e2.Def_RLT136_LibD
import Theorems.hex_7d.hex_7b.Thm_RamanujanLiftTower136_Tower_level_zero_units


namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma exists_root (p : ℕ) (hp : admissible p) : ∃ s : ℕ, s < p ∧ (((s : ℤ))^2 - s - 4) % (p : ℤ) = 0 := by
  obtain ⟨hpr, hp17⟩ := hp
  have := Fact.mk hpr
  have hp2 : p ≠ 2 := by intro h; subst h; norm_num at hp17
  have h17 : IsSquare ((17 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := p) (by norm_num) hp2]
    have : ((p : ℕ) : ZMod 17) = 1 := by
      rw [← ZMod.natCast_mod, hp17]; simp
    rw [this]; exact ⟨1, by simp⟩
  obtain ⟨t, ht⟩ := h17
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hpr.two_le
    interval_cases p <;> simp_all
  set s0 : ZMod p := (1 + t) / 2
  have hs0 : s0^2 - s0 - 4 = 0 := by
    simp only [s0]; field_simp; push_cast at ht; linear_combination -ht
  refine ⟨s0.val, ZMod.val_lt s0, ?_⟩
  apply Int.emod_eq_zero_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [ZMod.natCast_zmod_val]; exact hs0

lemma smallerRoot_spec (p : ℕ) (hp : admissible p) :
    smallerRoot p < p ∧ (((smallerRoot p : ℤ))^2 - smallerRoot p - 4) % (p : ℤ) = 0 := by
  obtain ⟨s, hs, hroot⟩ := exists_root p hp
  set S := (Finset.range p).filter (fun (s : ℕ) => ((s : ℤ)^2 - (s : ℤ) - 4) % (p : ℤ) = 0)
  have hne : S.Nonempty := ⟨s, by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hs, hroot⟩⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have hmS : m ∈ S := Finset.mem_of_min hm
  have : smallerRoot p = m := by
    unfold smallerRoot; rw [show ((Finset.range p).filter _).min = (m : WithTop ℕ) from hm]; rfl
  rw [this]; simp only [S, Finset.mem_filter, Finset.mem_range] at hmS; exact hmS

lemma root_zmod (p : ℕ) (hp : admissible p) :
    ((smallerRoot p : ZMod p))^2 - (smallerRoot p : ZMod p) - 4 = 0 := by
  have h := (smallerRoot_spec p hp).2
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.dvd_of_emod_eq_zero h)
  push_cast at this; exact this

noncomputable def redP (p : ℕ) (hp : admissible p) : OF →+* ZMod p :=
  toZMod p (smallerRoot p) (root_zmod p hp)

lemma coe_natOF (n : ℕ) : ((n : OF) : F) = (n : F) := by push_cast; rfl

lemma p_mem_P (p : ℕ) : (p : OF) ∈ P p :=
  Ideal.subset_span (Or.inl (by simp))

lemma omega_sub_mem_P (p : ℕ) : omegaO - (smallerRoot p : OF) ∈ P p :=
  Ideal.subset_span (Or.inr (by
    rw [map_sub, map_natCast]; rfl))

lemma cu_nat (n : ℕ) : cu (n : OF) = n ∧ cv (n : OF) = 0 := by
  apply coords_eq; rw [coe_natOF]; ext <;> simp

lemma cu_omega_sub (s : ℕ) : cu (omegaO - (s : OF)) = -s ∧ cv (omegaO - (s : OF)) = 1 := by
  apply coords_eq
  rw [show ((omegaO - (s : OF) : OF) : F) = (omegaO : F) - ((s : OF) : F) from rfl, coe_natOF, coe_omegaO]
  ext <;> simp; ring

lemma P_le_ker (p : ℕ) (hp : admissible p) : P p ≤ RingHom.ker (redP p hp) := by
  unfold P; rw [Ideal.span_le]
  rintro x (hx | hx)
  · have : x = (p : OF) := by
      apply NumberField.RingOfIntegers.ext; rw [coe_natOF]; exact hx
    subst this
    show toZMod p _ _ (p : OF) = 0
    rw [toZMod_apply, (cu_nat p).1, (cu_nat p).2]; simp
  · have : x = omegaO - (smallerRoot p : OF) := by
      apply NumberField.RingOfIntegers.ext
      rw [show ((omegaO - (smallerRoot p : OF) : OF) : F) = (omegaO : F) - ((smallerRoot p : OF) : F) from rfl,
        coe_natOF]; exact hx
    subst this
    show toZMod p _ _ _ = 0
    rw [toZMod_apply, (cu_omega_sub _).1, (cu_omega_sub _).2]; simp

lemma mem_P_of (p : ℕ) (hp : admissible p) (x : OF) (hx : redP p hp x = 0) : x ∈ P p := by
  have hx' : ((cu x + cv x * smallerRoot p : ℤ) : ZMod p) = 0 := by
    push_cast; exact hx
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hx'
  have e : x = (k : OF) * (p : OF) + (cv x : OF) * (omegaO - (smallerRoot p : OF)) := by
    conv_lhs => rw [OF_eq_lin x]
    have : (cu x : OF) = (p : OF) * k - (cv x : OF) * (smallerRoot p : OF) := by
      have : cu x = p * k - cv x * smallerRoot p := by linarith
      rw [this]; push_cast; ring
    rw [this]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (p_mem_P p)) (Ideal.mul_mem_left _ _ (omega_sub_mem_P p))

lemma one_not_mem_P (p : ℕ) (hp : admissible p) : (1 : OF) ∉ P p := by
  intro h
  have := P_le_ker p hp h
  rw [RingHom.mem_ker, map_one] at this
  have : Fact (1 < p) := ⟨hp.1.one_lt⟩
  exact one_ne_zero (by assumption : (1 : ZMod p) = 0)

lemma P_ne_bot (p : ℕ) (hp : admissible p) : P p ≠ ⊥ := by
  intro h
  have := p_mem_P p
  rw [h, Ideal.mem_bot] at this
  have h0 : ((p : OF) : F) = 0 := by rw [this]; rfl
  rw [coe_natOF] at h0
  have : (p : F) ≠ 0 := by exact_mod_cast hp.1.ne_zero
  exact this h0

noncomputable def Nz (z : OF) : ℤ := (cu z)^2 + cu z * cv z - 4 * (cv z)^2

lemma Nz_cast (z : OF) : ((Nz z : ℤ) : ℚ) = QuadraticAlgebra.norm (z : F) := by
  rw [norm_coords, Nz]; push_cast; ring

lemma Nz_mul (z w : OF) : Nz (z * w) = Nz z * Nz w := by
  have : ((Nz (z * w) : ℤ) : ℚ) = ((Nz z * Nz w : ℤ) : ℚ) := by
    push_cast; rw [Nz_cast, Nz_cast, Nz_cast, show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, map_mul]
  exact_mod_cast this

lemma tp_assoc (y : OF) (hy0 : y ≠ 0) : ∃ u : OF, IsUnit u ∧ totallyPositive ((u * y : OF) : F) := by
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  have hN : tauPlus (y : F) * tauMinus (y : F) ≠ 0 := by
    rw [tau_prod]; exact_mod_cast norm_ne_zero' _ hyF
  have hp : tauPlus (y : F) ≠ 0 := left_ne_zero_of_mul hN
  have hm : tauMinus (y : F) ≠ 0 := right_ne_zero_of_mul hN
  have hs := four_lt_sqrt17
  have cm : ∀ u : OF, ((u * y : OF) : F) = (u : F) * (y : F) := fun u => rfl
  rcases hp.lt_or_gt with hp | hp <;> rcases hm.lt_or_gt with hm | hm
  · refine ⟨-1, isUnit_one.neg, ?_⟩
    have e : ((-1 : OF) : F) = ⟨-1, 0⟩ := by push_cast; ext <;> simp
    rw [cm, e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨-epsO, epsO_unit.neg, ?_⟩
    have e : ((-epsO : OF) : F) = ⟨-4, -1⟩ := by push_cast [coe_epsO]; ext <;> simp
    rw [cm, e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨epsO, epsO_unit, ?_⟩
    rw [cm, coe_epsO]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨1, isUnit_one, ?_⟩
    rw [one_mul]; exact ⟨hp, hm⟩

lemma tp_norm_pos (z : OF) (hz : totallyPositive (z : F)) : 0 < Nz z := by
  have h := tau_prod (z : F)
  rw [← Nz_cast] at h
  have : (0 : ℝ) < ((Nz z : ℚ) : ℝ) := by rw [← h]; exact mul_pos hz.1 hz.2
  exact_mod_cast this

lemma isUnit_of_Nz_one (z : OF) (h : Nz z = 1) : IsUnit z := by
  apply isUnit_of_norm; left; rw [← Nz_cast, h]; simp

lemma prime_gen (p : ℕ) (hp : admissible p) :
    ∃ π : OF, totallyPositive (π : F) ∧ P p = Ideal.span {π} ∧ Nz π = p := by
  obtain ⟨y, hy0, hy⟩ := principal_of_ne_bot (P p) (P_ne_bot p hp)
  obtain ⟨u, hu, htp⟩ := tp_assoc y hy0
  refine ⟨u * y, htp, by rw [hy, Ideal.span_singleton_mul_left_unit hu], ?_⟩
  set π := u * y
  have hPπ : P p = Ideal.span {π} := by rw [hy, Ideal.span_singleton_mul_left_unit hu]
  have hpos := tp_norm_pos π htp
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.1 (hPπ ▸ p_mem_P p)
  have hNp : Nz γ * Nz π = (p : ℤ)^2 := by
    rw [← Nz_mul, hγ]; unfold Nz; rw [(cu_nat p).1, (cu_nat p).2]; ring
  have hγpos : 0 < Nz γ := by
    by_contra hneg; push Not at hneg
    have : Nz γ * Nz π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpos.le
    nlinarith [hp.1.pos]
  have hdvd : (Nz π).natAbs ∣ p^2 := by
    have : (Nz π) ∣ (p : ℤ)^2 := ⟨Nz γ, by rw [← hNp]; ring⟩
    have := Int.natAbs_dvd_natAbs.2 this
    simpa using this
  obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow hp.1).1 hdvd
  have hNπ : Nz π = (p : ℤ)^i := by
    have : ((Nz π).natAbs : ℤ) = Nz π := Int.natAbs_of_nonneg hpos.le
    rw [← this, hieq]; push_cast; ring
  interval_cases i
  · exfalso
    apply one_not_mem_P p hp
    rw [hPπ, Ideal.span_singleton_eq_top.2 (isUnit_of_Nz_one π (by simpa using hNπ))]; trivial
  · simpa using hNπ
  · exfalso
    have hγ1 : Nz γ = 1 := by
      have hp0 : (p : ℤ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.1.ne_zero)
      rw [hNπ] at hNp
      have := mul_right_cancel₀ hp0 (hNp.trans (one_mul _).symm)
      exact this
    have hγu := isUnit_of_Nz_one γ hγ1

    have hPp : P p = Ideal.span {(p : OF)} := by
      rw [hPπ, ← hγ, Ideal.span_singleton_mul_left_unit hγu]
    have hm := omega_sub_mem_P p
    rw [hPp, Ideal.mem_span_singleton'] at hm
    obtain ⟨δ, hδ⟩ := hm
    have h1 := (cu_mul δ (p : OF)).2
    rw [hδ, (cu_omega_sub _).2, (cu_nat p).1, (cu_nat p).2] at h1
    have : (p : ℤ) ∣ 1 := ⟨cv δ, by linarith⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hp.1.one_lt
    omega

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma coe_mulOF (a b : OF) : ((a * b : OF) : F) = (a : F) * (b : F) := rfl

lemma epsO_mul_inv : epsO * epsInv = 1 := by
  apply NumberField.RingOfIntegers.ext
  rw [show ((epsO * epsInv : OF) : F) = (epsO : F) * (epsInv : F) from rfl, coe_epsO, coe_epsInv]
  ext <;> simp <;> norm_num

noncomputable def epsU : OFˣ :=
  ⟨epsO * epsO, epsInv * epsInv,
    by rw [show epsO * epsO * (epsInv * epsInv) = (epsO * epsInv) * (epsO * epsInv) by ring, epsO_mul_inv, one_mul],
    by rw [show epsInv * epsInv * (epsO * epsO) = (epsO * epsInv) * (epsO * epsInv) by ring, epsO_mul_inv, one_mul]⟩

noncomputable def EE : ℝ := 33 + 8 * Real.sqrt 17
noncomputable def EE' : ℝ := 33 - 8 * Real.sqrt 17

lemma EE_mul : EE * EE' = 1 := by
  unfold EE EE'; nlinarith [sqrt17_sq]
lemma EE_pos : 0 < EE := by unfold EE; positivity
lemma EE'_pos : 0 < EE' := by
  have := EE_mul; have := EE_pos; nlinarith
lemma EE'_eq : EE' = EE⁻¹ := by
  exact eq_inv_of_mul_eq_one_right EE_mul

lemma tau_epsU : tauPlus ((epsU : OF) : F) = EE ∧ tauMinus ((epsU : OF) : F) = EE' := by
  show tauPlus ((epsO * epsO : OF) : F) = EE ∧ tauMinus ((epsO * epsO : OF) : F) = EE'
  rw [show ((epsO * epsO : OF) : F) = (epsO : F) * (epsO : F) from rfl, tauPlus_mul, tauMinus_mul,
    coe_epsO, (tau_mk _ _).1, (tau_mk _ _).2]
  unfold EE EE'; push_cast; constructor <;> nlinarith [sqrt17_sq]

lemma tau_epsU_inv : tauPlus (((epsU⁻¹ : OFˣ) : OF) : F) = EE' ∧ tauMinus (((epsU⁻¹ : OFˣ) : OF) : F) = EE := by
  show tauPlus ((epsInv * epsInv : OF) : F) = EE' ∧ tauMinus ((epsInv * epsInv : OF) : F) = EE
  rw [show ((epsInv * epsInv : OF) : F) = (epsInv : F) * (epsInv : F) from rfl, tauPlus_mul, tauMinus_mul,
    coe_epsInv, (tau_mk _ _).1, (tau_mk _ _).2]
  unfold EE EE'; push_cast; constructor <;> nlinarith [sqrt17_sq]

lemma tau_epsU_zpow (k : ℤ) : tauPlus (((epsU ^ k : OFˣ) : OF) : F) = EE ^ k ∧
    tauMinus (((epsU ^ k : OFˣ) : OF) : F) = EE ^ (-k) := by
  induction k using Int.induction_on with
  | zero => simp [tauPlus, tauMinus]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul,
      ih.1, ih.2, tau_epsU.1, tau_epsU.2, EE'_eq]
    constructor
    · rw [zpow_add_one₀ EE_pos.ne']
    · rw [show -((i : ℤ) + 1) = -(i : ℤ) - 1 by ring, zpow_sub_one₀ EE_pos.ne']
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul,
      ih.1, ih.2, tau_epsU_inv.1, tau_epsU_inv.2, EE'_eq]
    constructor
    · rw [zpow_sub_one₀ EE_pos.ne']
    · rw [show -(-(i : ℤ) - 1) = -(-(i : ℤ)) + 1 by ring, zpow_add_one₀ EE_pos.ne']

lemma one_lt_EE : 1 < EE := by unfold EE; have : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _; linarith

lemma balanced_exists (p : ℕ) (hp : admissible p) : ∃ x : OF, x ∈ P p ∧ Nz x = p ∧
    0 < tauPlus (x : F) ∧ 0 < tauMinus (x : F) ∧ EE' * p ≤ tauPlus (x : F) ^ 2 ∧
    tauPlus (x : F) ^ 2 ≤ EE * p := by
  obtain ⟨π, htp, hP, hN⟩ := prime_gen p hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hAB : tauPlus (π : F) * tauMinus (π : F) = p := by
    rw [tau_prod, ← Nz_cast, hN]; push_cast; ring
  set A0 := tauPlus (π : F)
  set B0 := tauMinus (π : F)
  have hA0 := htp.1
  have hB0 := htp.2
  set r := A0^2 * EE / p with hr
  have hrpos : 0 < r := by have := EE_pos; positivity
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hrpos (one_lt_pow₀ one_lt_EE two_ne_zero)
  set u := EE ^ n with hu
  have hupos : 0 < u := zpow_pos EE_pos n
  have e1 : (EE^2)^n = u^2 := by
    rw [hu, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e2 : (EE^2)^(n+1) = u^2 * EE^2 := by
    rw [zpow_add_one₀ (pow_pos EE_pos 2).ne', e1]
  rw [e1] at hn1; rw [e2] at hn2
  let x : OF := ((epsU ^ (-n) : OFˣ) : OF) * π
  have hxP : x ∈ P p := Ideal.mul_mem_left _ _ (hP ▸ Ideal.mem_span_singleton_self π)
  have htx : tauPlus (x : F) = u⁻¹ * A0 ∧ tauMinus (x : F) = u * B0 := by
    rw [coe_mulOF, tauPlus_mul, tauMinus_mul, (tau_epsU_zpow (-n)).1, (tau_epsU_zpow (-n)).2,
      neg_neg, zpow_neg]
    exact ⟨rfl, rfl⟩
  refine ⟨x, hxP, ?_, ?_, ?_, ?_, ?_⟩
  · have h := tau_prod (x : F)
    rw [← Nz_cast, htx.1, htx.2] at h
    have : ((Nz x : ℚ) : ℝ) = (p : ℝ) := by
      rw [← h, ← hAB]; field_simp
    exact_mod_cast this
  · rw [htx.1]; positivity
  · rw [htx.2]; positivity
  · rw [htx.1]
    have hE := EE_mul
    have key : (u⁻¹ * A0)^2 * u^2 = A0^2 := by field_simp
    have hr' : A0^2 = r * p * EE' := by
      rw [hr]; field_simp; linear_combination (-A0^2) * hE
    have : EE' * p * u^2 ≤ (u⁻¹ * A0)^2 * u^2 := by
      rw [key, hr']; nlinarith [EE'_pos]
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [htx.1]
    have hE := EE_mul
    have key : (u⁻¹ * A0)^2 * u^2 = A0^2 := by field_simp
    have hr' : A0^2 = r * p * EE' := by
      rw [hr]; field_simp; linear_combination (-A0^2) * hE
    have : (u⁻¹ * A0)^2 * u^2 ≤ EE * p * u^2 := by
      rw [key, hr']
      have : r * EE' ≤ u^2 * EE := by
        have := mul_le_mul_of_nonneg_right hn2.le EE'_pos.le
        calc r * EE' ≤ u^2 * EE^2 * EE' := this
          _ = u^2 * EE * (EE * EE') := by ring
          _ = u^2 * EE := by rw [hE, mul_one]
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)

lemma tau_coords (z : OF) : tauPlus (z : F) = (cu z + cv z / 2 : ℝ) + (cv z / 2 : ℝ) * Real.sqrt 17 ∧
    tauMinus (z : F) = (cu z + cv z / 2 : ℝ) - (cv z / 2 : ℝ) * Real.sqrt 17 := by
  rw [c_spec z, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast; exact ⟨rfl, rfl⟩

lemma redP_apply (p : ℕ) (hp : admissible p) (z : OF) :
    redP p hp z = (cu z : ZMod p) + (cv z : ZMod p) * (smallerRoot p : ZMod p) := rfl

lemma test_of_balanced (p : ℕ) (hp : admissible p) (x : OF) (hxP : x ∈ P p) (hN : Nz x = p)
    (hA : 0 < tauPlus (x : F)) (hB : 0 < tauMinus (x : F)) (h1 : EE' * p ≤ tauPlus (x : F) ^ 2)
    (h2 : tauPlus (x : F) ^ 2 ≤ EE * p) : generatorTest p (smallerRoot p) (cu x, cv x) := by
  have hAB : tauPlus (x : F) * tauMinus (x : F) = p := by
    rw [tau_prod, ← Nz_cast, hN]; push_cast; ring
  obtain ⟨tA, tB⟩ := tau_coords x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nz] using hN
  · have : (0 : ℝ) < 2 * cu x + cv x := by linarith
    exact_mod_cast this
  · have hsum : ((2 * cu x + cv x : ℤ) : ℝ) = tauPlus (x : F) + tauMinus (x : F) := by
      rw [tA, tB]; push_cast; ring
    have : ((2 * cu x + cv x : ℤ) : ℝ)^2 ≤ ((68 * p : ℤ) : ℝ) := by
      rw [hsum]; push_cast
      set A := tauPlus (x : F); set B := tauMinus (x : F)
      have hEsum : EE + EE' = 66 := by unfold EE EE'; ring
      have hE := EE_mul
      have q1 : (A^2 - EE * p) * (A^2 - EE' * p) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have q2 : A^2 * (A^2 + B^2 - 66 * (A * B)) ≤ 0 := by
        have : (A^2 - EE * p) * (A^2 - EE' * p) = A^4 - (EE + EE') * p * A^2 + (EE * EE') * p^2 := by ring
        rw [this, hEsum, hE, ← hAB] at q1
        nlinarith [q1]
      have q3 : A^2 + B^2 - 66 * (A * B) ≤ 0 := by
        by_contra hc; push Not at hc
        have : 0 < A^2 * (A^2 + B^2 - 66 * (A * B)) := mul_pos (by positivity) hc
        linarith
      nlinarith [q3, hAB]
    exact_mod_cast this
  · have hz : redP p hp x = 0 := P_le_ker p hp hxP
    rw [redP_apply] at hz
    have hz' : ((cu x + cv x * smallerRoot p : ℤ) : ZMod p) = 0 := by push_cast; exact hz
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz')

lemma box_of_test (p s : ℕ) (a b : ℤ) (h : generatorTest p s (a, b)) :
    a ∈ Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉) ∧
    b ∈ Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉) := by
  obtain ⟨hN, hpos, hsq, -⟩ := h
  simp only at hN hpos hsq
  set c : ℤ := ⌈Real.sqrt p⌉
  have hc : (p : ℤ) ≤ c^2 := by
    have h1 : Real.sqrt p ≤ (c : ℝ) := Int.le_ceil _
    have h2 : (p : ℝ) ≤ (c : ℝ)^2 := by
      calc (p : ℝ) = Real.sqrt p ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (c : ℝ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    exact_mod_cast h2
  have hc0 : 0 ≤ c := Int.ceil_nonneg (Real.sqrt_nonneg _)
  have hb : b^2 ≤ (2*c)^2 := by nlinarith
  have hs : (2*a+b)^2 ≤ (9*c)^2 := by nlinarith
  have hb' := abs_le_of_sq_le_sq' hb (by linarith)
  have hs' := abs_le_of_sq_le_sq' hs (by linarith)
  simp only [Finset.mem_Icc]
  constructor <;> constructor <;> omega

lemma balancedCoordinates_spec (p : ℕ) (hp : admissible p) :
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by
  obtain ⟨x, hxP, hN, hA, hB, h1, h2⟩ := balanced_exists p hp
  have ht := test_of_balanced p hp x hxP hN hA hB h1 h2
  have hbox := box_of_test p (smallerRoot p) (cu x) (cv x) ht
  unfold balancedCoordinates
  simp only
  set pairs := ((Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉)).product
    (Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉))).filter (generatorTest p (smallerRoot p))
  have hmem : (cu x, cv x) ∈ pairs := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_product.2 ⟨hbox.1, hbox.2⟩, ht⟩
  have hne : pairs.toList.mergeSort pairLex ≠ [] := by
    intro h
    have : (cu x, cv x) ∈ pairs.toList.mergeSort pairLex := by
      rw [List.mem_mergeSort, Finset.mem_toList]; exact hmem
    rw [h] at this; simp at this
  obtain ⟨hd, tl, hl⟩ := List.exists_cons_of_ne_nil hne
  have hhd : hd ∈ pairs := by
    have : hd ∈ pairs.toList.mergeSort pairLex := by rw [hl]; simp
    rw [List.mem_mergeSort, Finset.mem_toList] at this; exact this
  rw [hl]; simp only [List.headD_cons]
  simp only [pairs, Finset.mem_filter] at hhd
  exact hhd.2

theorem balanced_arith (p : ℕ) (hp : admissible p) :
    totallyPositive (primeGenerator p) ∧
    principalIdeal (primeGenerator p) = idealAsModule (P p) ∧
    (∀ y ∈ ({tauPlus (primeGenerator p), tauMinus (primeGenerator p)} : Set ℝ),
      (4 + Real.sqrt 17)⁻¹ * Real.sqrt p ≤ y ∧ y ≤ (4 + Real.sqrt 17) * Real.sqrt p) ∧
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by
  have hT := balancedCoordinates_spec p hp
  set a := (balancedCoordinates p (smallerRoot p)).1
  set b := (balancedCoordinates p (smallerRoot p)).2
  have hT' : generatorTest p (smallerRoot p) (a, b) := hT
  obtain ⟨hN, hpos, hsq, hmod⟩ := hT'
  simp only at hN hpos hsq hmod
  let x : OF := (a : OF) + (b : OF) * omegaO
  have hxF : (x : F) = primeGenerator p := by
    show (((a : OF) + (b : OF) * omegaO : OF) : F) = _
    unfold primeGenerator; push_cast; rfl
  have hcx : cu x = a ∧ cv x = b := coords_eq x a b (coe_lin a b)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hAB : tauPlus (x : F) * tauMinus (x : F) = p := by
    rw [tau_prod, ← Nz_cast]
    have : Nz x = p := by unfold Nz; rw [hcx.1, hcx.2]; exact hN
    rw [this]; push_cast; ring
  obtain ⟨tA, tB⟩ := tau_coords x
  rw [hcx.1, hcx.2] at tA tB
  have hsumR : tauPlus (x : F) + tauMinus (x : F) = ((2 * a + b : ℤ) : ℝ) := by
    rw [tA, tB]; push_cast; ring
  have hsum_pos : 0 < tauPlus (x : F) + tauMinus (x : F) := by
    rw [hsumR]; exact_mod_cast hpos
  have hApos : 0 < tauPlus (x : F) := by
    by_contra h; push Not at h
    have : tauMinus (x : F) > 0 := by linarith
    nlinarith
  have hBpos : 0 < tauMinus (x : F) := by
    by_contra h; push Not at h
    nlinarith
  rw [← hxF]
  refine ⟨⟨hApos, hBpos⟩, ?_, ?_, hT⟩
  ·
    obtain ⟨π, htp, hP, hNπ⟩ := prime_gen p hp
    have hxP : x ∈ P p := by
      apply mem_P_of p hp
      rw [redP_apply, hcx.1, hcx.2]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b * smallerRoot p) p).2
        (Int.dvd_of_emod_eq_zero hmod)
      push_cast at this; exact this
    rw [hP, Ideal.mem_span_singleton'] at hxP
    obtain ⟨γ, hγ⟩ := hxP
    have hNx : Nz x = p := by unfold Nz; rw [hcx.1, hcx.2]; exact hN
    have hγ1 : Nz γ = 1 := by
      have := Nz_mul γ π
      rw [hγ, hNx, hNπ] at this
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      have := mul_right_cancel₀ hp0 (this.symm.trans (one_mul _).symm)
      exact this
    have hspan : P p = Ideal.span {x} := by
      rw [hP, ← hγ, Ideal.span_singleton_mul_left_unit (isUnit_of_Nz_one γ hγ1)]
    rw [hspan, idealAsModule_span x 1 isUnit_one]
    congr 1; rw [show ((1 : OF) : F) = 1 from rfl, one_mul]
  ·
    have hsq' : (tauPlus (x : F) + tauMinus (x : F))^2 ≤ 68 * p := by
      rw [hsumR]; exact_mod_cast hsq
    have hs17 := sqrt17_sq
    have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hpR.le
    have hsp0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
    have h17pos : 0 < Real.sqrt 17 := by positivity
    have hinv : (4 + Real.sqrt 17)⁻¹ = Real.sqrt 17 - 4 := by
      exact (eq_inv_of_mul_eq_one_right (by nlinarith)).symm
    rw [hinv]
    have hle : tauPlus (x : F) + tauMinus (x : F) ≤ 2 * Real.sqrt 17 * Real.sqrt p := by
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      calc (tauPlus (x : F) + tauMinus (x : F))^2 ≤ 68 * p := hsq'
        _ = (2 * Real.sqrt 17 * Real.sqrt p)^2 := by rw [mul_pow, mul_pow, hs17, hsp]; ring
    have key : ∀ A B : ℝ, 0 < A → 0 < B → A * B = p → A + B ≤ 2 * Real.sqrt 17 * Real.sqrt p →
        (Real.sqrt 17 - 4) * Real.sqrt p ≤ A ∧ A ≤ (4 + Real.sqrt 17) * Real.sqrt p := by
      intro A B hA hB hAB' hle'
      have q : (A - (4 + Real.sqrt 17) * Real.sqrt p) * (A - (Real.sqrt 17 - 4) * Real.sqrt p) ≤ 0 := by
        have e : (A - (4 + Real.sqrt 17) * Real.sqrt p) * (A - (Real.sqrt 17 - 4) * Real.sqrt p)
            = A * (A + B - 2 * Real.sqrt 17 * Real.sqrt p) := by
          have : (4 + Real.sqrt 17) * (Real.sqrt 17 - 4) = 1 := by nlinarith
          linear_combination (Real.sqrt p)^2 * this + hsp - hAB'
        rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
      have h4 : 4 < Real.sqrt 17 := four_lt_sqrt17
      constructor
      · by_contra hc; push Not at hc
        have : A - (4 + Real.sqrt 17) * Real.sqrt p < 0 := by nlinarith
        nlinarith
      · by_contra hc; push Not at hc
        have : A - (Real.sqrt 17 - 4) * Real.sqrt p > 0 := by nlinarith
        nlinarith
    intro y hy
    rcases hy with rfl | hy
    · exact key _ _ hApos hBpos hAB hle
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact key _ _ hBpos hApos (by rw [mul_comm]; exact hAB) (by linarith)

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma Nz_unit (w : OF) (hw : IsUnit w) : Nz w = 1 ∨ Nz w = -1 := by
  obtain ⟨u, rfl⟩ := hw
  have h : Nz (u : OF) * Nz ((u⁻¹ : OFˣ) : OF) = 1 := by
    rw [← Nz_mul, Units.mul_inv]
    unfold Nz; rw [cu_one.1, cu_one.2]; ring
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

lemma tau_prod_Nz (z : OF) : tauPlus (z : F) * tauMinus (z : F) = (Nz z : ℝ) := by
  rw [tau_prod, ← Nz_cast]; push_cast; rfl

lemma unit_small (w : OF) (hw : IsUnit w) (h1 : 1 ≤ tauPlus (w : F)) (h2 : tauPlus (w : F) < 4 + Real.sqrt 17) :
    w = 1 := by
  have hN := Nz_unit w hw
  have hprod := tau_prod_Nz w
  obtain ⟨tA, tB⟩ := tau_coords w
  set A := tauPlus (w : F)
  set B := tauMinus (w : F)
  have hs := four_lt_sqrt17
  have hs5 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hBabs : |B| ≤ 1 := by
    have hAp : 0 < A := by linarith
    have : |A * B| = 1 := by rw [hprod]; rcases hN with h | h <;> simp [h]
    rw [abs_mul, abs_of_pos hAp] at this
    have : |B| = 1 / A := by field_simp; linarith
    rw [this, div_le_one hAp]; exact h1
  have hB1 := (abs_le.1 hBabs)
  have hdiff : A - B = (cv w : ℝ) * Real.sqrt 17 := by rw [tA, tB]; ring
  have hsum : A + B = 2 * (cu w : ℝ) + cv w := by rw [tA, tB]; ring
  have hv0 : 0 ≤ cv w := by
    have : (0 : ℝ) ≤ (cv w : ℝ) * Real.sqrt 17 := by rw [← hdiff]; linarith
    have := nonneg_of_mul_nonneg_left this (by positivity)
    exact_mod_cast this
  have hv2 : cv w ≤ 2 := by
    by_contra hc; push Not at hc
    have : (3 : ℝ) ≤ cv w := by exact_mod_cast hc
    nlinarith
  have hu1 : -1 ≤ cu w := by
    have : (-1 : ℝ) ≤ cu w := by nlinarith
    exact_mod_cast this
  have hu4 : cu w ≤ 4 := by
    have : (cu w : ℝ) ≤ 4.5 := by nlinarith
    have : (cu w : ℝ) < 5 := by linarith
    have : cu w < 5 := by exact_mod_cast this
    omega
  have hNd : Nz w = (cu w)^2 + cu w * cv w - 4 * (cv w)^2 := rfl
  have key : cu w = 1 ∧ cv w = 0 := by
    interval_cases hcv : cv w <;> interval_cases hcu : cu w <;> simp_all (config := {decide := true})
    all_goals (first | linarith | norm_num at h1 h2)
  apply NumberField.RingOfIntegers.ext
  rw [c_spec w, key.1, key.2]; ext <;> simp

noncomputable def epsU1 : OFˣ :=
  ⟨epsO, epsInv, epsO_mul_inv, by rw [mul_comm]; exact epsO_mul_inv⟩

lemma tau_epsU1 : tauPlus ((epsU1 : OF) : F) = 4 + Real.sqrt 17 ∧ tauMinus ((epsU1 : OF) : F) = 4 - Real.sqrt 17 := by
  show tauPlus (epsO : F) = _ ∧ tauMinus (epsO : F) = _
  rw [coe_epsO, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast; constructor <;> ring

lemma tau_epsU1_inv : tauPlus (((epsU1⁻¹ : OFˣ) : OF) : F) = (4 + Real.sqrt 17)⁻¹ ∧
    tauMinus (((epsU1⁻¹ : OFˣ) : OF) : F) = (4 - Real.sqrt 17)⁻¹ := by
  show tauPlus (epsInv : F) = _ ∧ tauMinus (epsInv : F) = _
  rw [coe_epsInv, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast
  have h17 := sqrt17_sq
  have hs := four_lt_sqrt17
  constructor
  · symm; apply inv_eq_of_mul_eq_one_right; nlinarith
  · symm; apply inv_eq_of_mul_eq_one_right; nlinarith

lemma tau_epsU1_zpow (k : ℤ) : tauPlus (((epsU1 ^ k : OFˣ) : OF) : F) = (4 + Real.sqrt 17) ^ k ∧
    tauMinus (((epsU1 ^ k : OFˣ) : OF) : F) = (4 - Real.sqrt 17) ^ k := by
  have hs := four_lt_sqrt17
  have hne1 : (4 + Real.sqrt 17) ≠ 0 := by positivity
  have hne2 : (4 - Real.sqrt 17) ≠ 0 := by intro h; linarith
  induction k using Int.induction_on with
  | zero => simp [tauPlus, tauMinus]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul, ih.1, ih.2, tau_epsU1.1, tau_epsU1.2,
      zpow_add_one₀ hne1, zpow_add_one₀ hne2]
    exact ⟨rfl, rfl⟩
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul, ih.1, ih.2, tau_epsU1_inv.1,
      tau_epsU1_inv.2, zpow_sub_one₀ hne1, zpow_sub_one₀ hne2]
    exact ⟨rfl, rfl⟩

lemma unit_structure (w : OFˣ) : ∃ k : ℤ, (w : OF) = ((epsU1 ^ k : OFˣ) : OF) ∨
    (w : OF) = -((epsU1 ^ k : OFˣ) : OF) := by
  have hN := Nz_unit (w : OF) w.isUnit
  have hprod := tau_prod_Nz (w : OF)
  have hA0 : tauPlus ((w : OF) : F) ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; rcases hN with h' | h' <;> rw [h'] at hprod <;> norm_num at hprod
  have hs := four_lt_sqrt17
  have he : 1 < 4 + Real.sqrt 17 := by linarith
  have main : ∀ w' : OFˣ, 0 < tauPlus ((w' : OF) : F) → ∃ k : ℤ, (w' : OF) = ((epsU1 ^ k : OFˣ) : OF) := by
    intro w' hpos
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hpos he
    refine ⟨k, ?_⟩
    have hz : ((w' * epsU1 ^ (-k) : OFˣ) : OF) = 1 := by
      apply unit_small _ (Units.isUnit _)
      · rw [Units.val_mul, coe_mulOF, tauPlus_mul, (tau_epsU1_zpow (-k)).1, zpow_neg]
        rw [le_mul_inv_iff₀ (zpow_pos (by linarith) k), one_mul]; exact hk1
      · rw [Units.val_mul, coe_mulOF, tauPlus_mul, (tau_epsU1_zpow (-k)).1, zpow_neg]
        rw [mul_inv_lt_iff₀ (zpow_pos (by linarith) k), mul_comm, ← zpow_add_one₀ (show (4 + Real.sqrt 17) ≠ 0 by positivity)]; exact hk2
    have : w' * epsU1 ^ (-k) = 1 := Units.ext hz
    rw [mul_eq_one_iff_eq_inv, zpow_neg, inv_inv] at this
    rw [this]
  rcases hA0.lt_or_gt with h | h
  · obtain ⟨k, hk⟩ := main (-w) (by
      rw [Units.val_neg, show (((-(w : OF)) : OF) : F) = -((w : OF) : F) from rfl]
      unfold tauPlus at h ⊢; simp; linarith)
    exact ⟨k, Or.inr (by rw [← hk, Units.val_neg, neg_neg])⟩
  · obtain ⟨k, hk⟩ := main w h
    exact ⟨k, Or.inl hk⟩

lemma tp_unit_square (n : OF) (hn : IsUnit n) (htp : totallyPositive (n : F)) :
    ∃ η : OFˣ, n = (η : OF) * (η : OF) := by
  obtain ⟨u, rfl⟩ := hn
  obtain ⟨k, hk | hk⟩ := unit_structure u
  · have hm := htp.2
    rw [hk, (tau_epsU1_zpow k).2] at hm
    have hs := four_lt_sqrt17
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | hodd
    · refine ⟨epsU1 ^ j, ?_⟩
      rw [hk, ← Units.val_mul, ← zpow_add]
    · exfalso
      have : (4 - Real.sqrt 17) ^ k < 0 := Odd.zpow_neg hodd (by linarith)
      linarith
  · exfalso
    have hp := htp.1
    rw [hk, show (((-((epsU1 ^ k : OFˣ) : OF)) : OF) : F) = -((((epsU1 ^ k : OFˣ) : OF)) : F) from rfl] at hp
    have h1 := (tau_epsU1_zpow k).1
    unfold tauPlus at hp h1
    simp at hp
    have : 0 < (4 + Real.sqrt 17) ^ k := zpow_pos (by positivity) k
    linarith

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower.NG
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

section matrices
variable (p : ℕ) [Fact p.Prime]

noncomputable def xyP : ZMod p × ZMod p :=
  ((ZMod.sq_add_sq p (-3)).choose, (ZMod.sq_add_sq p (-3)).choose_spec.choose)

lemma xyP_spec : (xyP p).1 ^ 2 + (xyP p).2 ^ 2 = -3 :=
  (ZMod.sq_add_sq p (-3)).choose_spec.choose_spec

noncomputable def Am : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]
noncomputable def Bm : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(xyP p).1, (xyP p).2; (xyP p).2, -(xyP p).1]

noncomputable def redF (z : F) : ZMod p :=
  ((z.re : ℚ) : ZMod p) + ((z.im : ℚ) : ZMod p) * (2 * (smallerRoot p : ZMod p) - 1)

noncomputable def rho (q : D) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  redF p q.re • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + redF p q.imI • Am p +
    redF p q.imJ • Bm p + redF p q.imK • (Am p * Bm p)
end matrices

def Jset (L : Submodule OF D) (g : D) (π : OF) : Set D :=
  {y | ∃ e ∈ L, ∃ f ∈ L, y = g * e + (π : F) • f}

section lines
variable {K : Type*} [Field K]

noncomputable def lineIdx (M : Matrix (Fin 2) (Fin 2) K) : Option K :=
  if M 0 0 ≠ 0 then some (M 1 0 / M 0 0) else if M 0 1 ≠ 0 then some (M 1 1 / M 0 1) else none

def Mt : Option K → Matrix (Fin 2) (Fin 2) K
  | some a => !![1, 0; a, 0]
  | none => !![0, 0; 1, 0]
end lines

end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma nA_mem_level0 (x : D) (hx : x ∈ orderLattice) (h01 : ‖psi x 0 1‖ ≤ 1/2)
    (h10 : ‖psi x 1 0‖ ≤ 1/2) : x ∈ levelOrder 0 := by
  obtain ⟨b, hb⟩ := (norm_le_pow_iff (psi x 0 1) 1).1 (by simpa using h01)
  obtain ⟨c, hc⟩ := (norm_le_pow_iff (psi x 1 0) 1).1 (by simpa using h10)
  exact ⟨hx, ⟨b, by simpa using hb⟩, ⟨c, by simpa using hc⟩⟩

lemma nA_of_level0 (x : D) (hx : x ∈ levelOrder 0) :
    ‖psi x 0 1‖ ≤ 1/2 ∧ ‖psi x 1 0‖ ≤ 1/2 := by
  obtain ⟨-, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hx
  have h1 := (norm_le_pow_iff (psi x 0 1) 1).2 ⟨b, by simpa using hb⟩
  have h2 := (norm_le_pow_iff (psi x 1 0) 1).2 ⟨c, by simpa using hc⟩
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

lemma nA_two_mul (y : ℚ_[2]) (hy : ‖y‖ ≤ 1) : ‖2 * y‖ ≤ 1/2 := by
  rw [norm_mul, norm_two_Q2]; nlinarith [norm_nonneg y]

lemma nA_mul_le (a y : ℚ_[2]) (ha : ‖a‖ ≤ 1) (hy : ‖y‖ ≤ 1/2) : ‖a * y‖ ≤ 1/2 := by
  rw [norm_mul]; nlinarith [norm_nonneg y, norm_nonneg a]

lemma nA_zeta : ‖(zeta : ℚ_[2])‖ ≤ 1/2 := by
  rw [zeta_eq]; push_cast; exact nA_two_mul _ (norm_Z2_le _)

lemma nA_alpha : ‖(alpha : ℚ_[2])‖ ≤ 1/2 := by rw [norm_alpha]

lemma nA_Z (z : ℤ_[2]) : ‖(z : ℚ_[2])‖ ≤ 1 := norm_Z2_le z

lemma nA_third : ‖(1/3 : ℚ_[2])‖ = 1 := by
  rw [← coe_u3, ← PadicInt.norm_def, ← PadicInt.isUnit_iff]
  exact IsUnit.of_mul_eq_one_right (3 : ℤ_[2]) u3_mul

lemma nA_eta_OF : eta = ((omegaO + 2 : OF) : F) := by
  rw [eta, show ((omegaO + 2 : OF) : F) = (omegaO : F) + ((2:OF):F) from rfl, coe_two_OF,
    coe_omegaO, omega_eq']

lemma nA_ed_eta : embedDyadic eta = 2 * ((aH + 2 : ℤ_[2]) : ℚ_[2]) := by
  rw [eta, embed_add, show (2 : F) = ((2 : ℤ) : F) by push_cast; rfl]
  rw [show omega = (1/2 : F) * (1 + r) by rw [omega]; ring, embed_mul, embed_add, ed_half, ed_one, ed_r]
  rw [show embedDyadic ((2 : ℤ) : F) = 2 by simp [embedDyadic]]
  rw [coe_alpha]; push_cast [coe_ofNat_Zp]; ring

lemma nA_mul_one (a b : ℚ_[2]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]

lemma nA_P01 : ‖psiB 3 0 1‖ ≤ 1/2 := by
  have e : psiB 3 0 1 = 2 * (((zeta - alpha - 1 : ℤ_[2]) : ℚ_[2]) * (1/3)) := by
    simp [psiB]; ring
  rw [e]; exact nA_two_mul _ (nA_mul_one _ _ (nA_Z _) (le_of_eq nA_third))

lemma nA_P10 : ‖psiB 3 1 0‖ ≤ 1/2 := by
  have e : psiB 3 1 0 = 2 * (((alpha + cH + 1 : ℤ_[2]) : ℚ_[2]) * (1/3)) := by
    simp [psiB]; rw [zeta_eq]; push_cast [coe_ofNat_Zp]; ring
  rw [e]; exact nA_two_mul _ (nA_mul_one _ _ (nA_Z _) (le_of_eq nA_third))

lemma nA_psi_basis (k : Fin 4) : IntN (psiB k) := by
  intro i j; exact psiB_int k i j

lemma nA_O_basis (k : Fin 4) : orderBasis k ∈ orderLattice :=
  Submodule.subset_span ⟨k, rfl⟩

lemma nA_eta_smul_mem (k : Fin 4) : eta • orderBasis k ∈ levelOrder 0 := by
  apply nA_mem_level0
  · rw [nA_eta_OF, ← smul_OF_D'']; exact Submodule.smul_mem _ _ (nA_O_basis k)
  · rw [psi_smul, nA_ed_eta, psi_orderBasis]; simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_assoc]; exact nA_two_mul _ (nA_mul_one _ _ (nA_Z _) (psiB_int k 0 1))
  · rw [psi_smul, nA_ed_eta, psi_orderBasis]; simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_assoc]; exact nA_two_mul _ (nA_mul_one _ _ (nA_Z _) (psiB_int k 1 0))

lemma nA_qv_mem : orderBasis 3 ∈ levelOrder 0 := by
  apply nA_mem_level0 _ (nA_O_basis 3)
  · rw [psi_orderBasis]; exact nA_P01
  · rw [psi_orderBasis]; exact nA_P10

lemma nA_base_sub : (baseLattice : Set D) ⊆ levelOrder 0 := by
  obtain ⟨L, hL, -⟩ := (levelOrder_isOrder 0).1
  have hle : baseLattice ≤ L := by
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    rw [hL]
    fin_cases k
    · exact (levelOrder_isOrder 0).2.1
    · exact nA_eta_smul_mem 1
    · exact nA_eta_smul_mem 2
    · exact nA_qv_mem
  intro x hx
  rw [← hL]; exact hle hx

lemma nA_omegaO_alg : algebraMap OF F omegaO = omega := by
  rw [coe_alg, coe_omegaO, omega_eq']

lemma nA_etaQ : ((etaQ : OF) : F) = eta * ((5 - 2 * omegaO : OF) : F) := by
  rw [← coe_alg, ← coe_alg, etaQ, map_sub, map_sub, map_mul, map_ofNat, map_ofNat,
    nA_omegaO_alg, eta, omega_eq']
  ext <;> simp <;> norm_num

lemma nA_le_half_sub (a b : ℚ_[2]) (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2) : ‖a - b‖ ≤ 1/2 := by
  rw [sub_eq_add_neg]; exact na_le ha (by rwa [_root_.norm_neg])

lemma nA_mem_Q (z : OF) (h : ‖embedDyadic (z : F)‖ ≤ 1/2) : z ∈ Q := by
  by_contra hz; rw [norm_ed_unit z hz] at h; norm_num at h

lemma nA_smul_eta_mem (z : OF) (hz : z ∈ Q) (y : D) (hy : eta • y ∈ baseLattice) :
    z • y ∈ baseLattice := by
  rw [Q_eq_span] at hz
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hz
  have : z • y = (d * (5 - 2 * omegaO)) • (eta • y) := by
    rw [smul_OF_D'', smul_OF_D'', smul_smul, ← hd]
    congr 1
    rw [show ((d * etaQ : OF) : F) = (d : F) * (etaQ : F) from rfl, nA_etaQ,
      show ((d * (5 - 2 * omegaO) : OF) : F) = (d : F) * ((5 - 2 * omegaO : OF) : F) from rfl]
    ring
  rw [this]; exact Submodule.smul_mem _ _ hy

lemma nA_level_sub : levelOrder 0 ⊆ (baseLattice : Set D) := by
  intro x hx
  obtain ⟨h01, h10⟩ := nA_of_level0 x hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun OF).1 hx.1
  rw [Fin.sum_univ_four] at hc
  have hpsi : psi x = embedDyadic (c 0 : F) • psiB 0 + embedDyadic (c 1 : F) • psiB 1 +
      embedDyadic (c 2 : F) • psiB 2 + embedDyadic (c 3 : F) • psiB 3 := by
    rw [← hc]; simp only [smul_OF_D'', psi_add, psi_smul, psi_orderBasis]
  set a1 := embedDyadic (c 1 : F)
  set a2 := embedDyadic (c 2 : F)
  set a3 := embedDyadic (c 3 : F)
  have e01 : psi x 0 1 = a1 * (1 + (zeta : ℚ_[2])) - a2 + a3 * psiB 3 0 1 := by
    rw [hpsi]; simp [psiB, matI]; ring
  have e10 : psi x 1 0 = a1 * (zeta : ℚ_[2]) + a2 + a3 * psiB 3 1 0 := by
    rw [hpsi]; simp [psiB, matI]
  have ha1 : ‖a1‖ ≤ 1 := norm_ed_le _
  have ha3 : ‖a3‖ ≤ 1 := norm_ed_le _
  have h2 : ‖a2‖ ≤ 1/2 := by
    have : a2 = psi x 1 0 - a1 * (zeta : ℚ_[2]) - a3 * psiB 3 1 0 := by rw [e10]; ring
    rw [this]
    exact nA_le_half_sub _ _ (nA_le_half_sub _ _ h10 (nA_mul_le _ _ ha1 nA_zeta))
      (nA_mul_le _ _ ha3 nA_P10)
  have h1 : ‖a1‖ ≤ 1/2 := by
    have : a1 = psi x 0 1 + a2 - a1 * (zeta : ℚ_[2]) - a3 * psiB 3 0 1 := by rw [e01]; ring
    rw [this]
    exact nA_le_half_sub _ _ (nA_le_half_sub _ _ (na_le h01 h2) (nA_mul_le _ _ ha1 nA_zeta))
      (nA_mul_le _ _ ha3 nA_P01)
  have hb : ∀ k : Fin 4, baseBasis k ∈ baseLattice := fun k => Submodule.subset_span ⟨k, rfl⟩
  rw [← hc]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (hb 0)
  · exact nA_smul_eta_mem _ (nA_mem_Q _ h1) _ (hb 1)
  · exact nA_smul_eta_mem _ (nA_mem_Q _ h2) _ (hb 2)
  · exact Submodule.smul_mem _ _ (hb 3)

theorem base_eq_level : (baseLattice : Set D) = levelOrder 0 :=
  Set.Subset.antisymm nA_base_sub nA_level_sub

end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

section
variable (p : ℕ) [Fact p.Prime]

def pq (q : ℚ) : Prop := ((q.den : ℕ) : ZMod p) ≠ 0

lemma natcast_ne_of_dvd {d n : ℕ} (h : d ∣ n) (hn : (n : ZMod p) ≠ 0) : (d : ZMod p) ≠ 0 := by
  intro hd; apply hn
  have := Nat.cast_dvd_cast (α := ZMod p) h
  rw [hd] at this; exact zero_dvd_iff.1 this

variable {p}

lemma pq_add {q r : ℚ} (hq : pq p q) (hr : pq p r) : pq p (q + r) :=
  natcast_ne_of_dvd p (Rat.add_den_dvd q r) (by push_cast; exact mul_ne_zero hq hr)

lemma pq_mul {q r : ℚ} (hq : pq p q) (hr : pq p r) : pq p (q * r) :=
  natcast_ne_of_dvd p (Rat.mul_den_dvd q r) (by push_cast; exact mul_ne_zero hq hr)

lemma pq_neg {q : ℚ} (hq : pq p q) : pq p (-q) := by unfold pq; rw [Rat.neg_den]; exact hq

lemma pq_sub {q r : ℚ} (hq : pq p q) (hr : pq p r) : pq p (q - r) := by
  rw [sub_eq_add_neg]; exact pq_add hq (pq_neg hr)

lemma pq_int (m : ℤ) : pq p (m : ℚ) := by unfold pq; simp

lemma pq_nat (m : ℕ) : pq p (m : ℚ) := by unfold pq; simp

lemma pq_ofNat (m : ℕ) [m.AtLeastTwo] : pq p (OfNat.ofNat m : ℚ) := pq_nat m

lemma pq_zero : pq p 0 := by unfold pq; simp
lemma pq_one : pq p 1 := by unfold pq; simp

lemma pq_of_mul (n : ℕ) (hn : (n : ZMod p) ≠ 0) (q : ℚ) (m : ℤ) (h : (n : ℚ) * q = m) : pq p q := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hq : q = Rat.divInt m n := by
    rw [Rat.divInt_eq_div, ← h]; push_cast; field_simp
  have hd := Rat.den_dvd m n
  rw [← hq] at hd
  have hd' : q.den ∣ n := by exact_mod_cast hd
  exact natcast_ne_of_dvd p hd' hn

lemma castq_add {q r : ℚ} (hq : pq p q) (hr : pq p r) :
    ((q + r : ℚ) : ZMod p) = (q : ZMod p) + (r : ZMod p) := Rat.cast_add_of_ne_zero hq hr

lemma castq_mul {q r : ℚ} (hq : pq p q) (hr : pq p r) :
    ((q * r : ℚ) : ZMod p) = (q : ZMod p) * (r : ZMod p) := Rat.cast_mul_of_ne_zero hq hr

lemma castq_sub {q r : ℚ} (hq : pq p q) (hr : pq p r) :
    ((q - r : ℚ) : ZMod p) = (q : ZMod p) - (r : ZMod p) := by
  rw [sub_eq_add_neg, castq_add hq (pq_neg hr), Rat.cast_neg, sub_eq_add_neg]

lemma castq_eq (n : ℕ) (hn : (n : ZMod p) ≠ 0) (q : ℚ) (m : ℤ) (h : (n : ℚ) * q = m) :
    (q : ZMod p) = (m : ZMod p) / (n : ZMod p) := by
  have hq := pq_of_mul n hn q m h
  have := castq_mul (pq_nat (p := p) n) hq
  rw [h] at this; push_cast at this
  rw [eq_div_iff hn, this, mul_comm]

def pF (z : F) : Prop := pq p z.re ∧ pq p z.im

lemma pF_add {z w : F} (hz : pF z (p := p)) (hw : pF w (p := p)) : pF (z + w) (p := p) :=
  ⟨by simpa using pq_add hz.1 hw.1, by simpa using pq_add hz.2 hw.2⟩

lemma pF_mul {z w : F} (hz : pF z (p := p)) (hw : pF w (p := p)) : pF (z * w) (p := p) := by
  refine ⟨?_, ?_⟩
  · simp only [re_mul]; exact pq_add (pq_mul hz.1 hw.1) (pq_mul (pq_mul (pq_ofNat 17) hz.2) hw.2)
  · simp only [im_mul, zero_mul, add_zero]; exact pq_add (pq_mul hz.1 hw.2) (pq_mul hz.2 hw.1)

lemma pF_neg {z : F} (hz : pF z (p := p)) : pF (-z) (p := p) :=
  ⟨by simpa using pq_neg hz.1, by simpa using pq_neg hz.2⟩

lemma pF_sub {z w : F} (hz : pF z (p := p)) (hw : pF w (p := p)) : pF (z - w) (p := p) := by
  rw [sub_eq_add_neg]; exact pF_add hz (pF_neg hw)

lemma pF_mk {a b : ℚ} (ha : pq p a) (hb : pq p b) : pF (⟨a, b⟩ : F) (p := p) := ⟨ha, hb⟩

lemma pF_zero : pF (0 : F) (p := p) := ⟨by simpa using pq_zero, by simpa using pq_zero⟩
lemma pF_one : pF (1 : F) (p := p) := ⟨by simpa using pq_one, by simpa using pq_zero⟩

variable (p)
lemma t_sq (hp : admissible p) : (2 * (smallerRoot p : ZMod p) - 1) ^ 2 = 17 := by
  have := root_zmod p hp
  linear_combination 4 * this

variable {p}

lemma redF_add {z w : F} (hz : pF z (p := p)) (hw : pF w (p := p)) :
    redF p (z + w) = redF p z + redF p w := by
  unfold redF; simp only [re_add, im_add]
  rw [castq_add hz.1 hw.1, castq_add hz.2 hw.2]; ring

lemma redF_neg (z : F) : redF p (-z) = -redF p z := by
  unfold redF; simp only [re_neg, im_neg, Rat.cast_neg]; ring

lemma redF_sub {z w : F} (hz : pF z (p := p)) (hw : pF w (p := p)) :
    redF p (z - w) = redF p z - redF p w := by
  rw [sub_eq_add_neg, redF_add hz (pF_neg hw), redF_neg, sub_eq_add_neg]

lemma redF_mul (hp : admissible p) {z w : F} (hz : pF z (p := p)) (hw : pF w (p := p)) :
    redF p (z * w) = redF p z * redF p w := by
  unfold redF; simp only [re_mul, im_mul, zero_mul, add_zero]
  rw [castq_add (pq_mul hz.1 hw.1) (pq_mul (pq_mul (pq_ofNat 17) hz.2) hw.2),
    castq_mul hz.1 hw.1, castq_mul (pq_mul (pq_ofNat 17) hz.2) hw.2,
    castq_mul (pq_ofNat 17) hz.2,
    castq_add (pq_mul hz.1 hw.2) (pq_mul hz.2 hw.1), castq_mul hz.1 hw.2, castq_mul hz.2 hw.1]
  have := t_sq p hp
  push_cast
  linear_combination (-((z.im : ZMod p)) * (w.im : ZMod p)) * this

lemma redF_zero : redF p (0 : F) = 0 := by unfold redF; simp
lemma redF_one : redF p (1 : F) = 1 := by unfold redF; simp

lemma redF_mk (a b : ℚ) : redF p (⟨a, b⟩ : F) =
    (a : ZMod p) + (b : ZMod p) * (2 * (smallerRoot p : ZMod p) - 1) := rfl

def pD (x : D) : Prop := pF x.re (p := p) ∧ pF x.imI (p := p) ∧ pF x.imJ (p := p) ∧ pF x.imK (p := p)

lemma pD_add {x y : D} (hx : pD x (p := p)) (hy : pD y (p := p)) : pD (x + y) (p := p) :=
  ⟨pF_add hx.1 hy.1, pF_add hx.2.1 hy.2.1, pF_add hx.2.2.1 hy.2.2.1, pF_add hx.2.2.2 hy.2.2.2⟩

lemma pD_smul {c : F} {x : D} (hc : pF c (p := p)) (hx : pD x (p := p)) : pD (c • x) (p := p) :=
  ⟨pF_mul hc hx.1, pF_mul hc hx.2.1, pF_mul hc hx.2.2.1, pF_mul hc hx.2.2.2⟩

lemma pD_zero : pD (0 : D) (p := p) := ⟨pF_zero, pF_zero, pF_zero, pF_zero⟩

lemma pF_three : pF (3 : F) (p := p) := ⟨by simpa using pq_ofNat (p := p) 3, by simpa using pq_zero⟩

lemma D_re_mul (x y : D) : (x * y).re =
    x.re * y.re - x.imI * y.imI - 3 * x.imJ * y.imJ - 3 * x.imK * y.imK := by
  simp [QuaternionAlgebra.re_mul]; ring
lemma D_imI_mul (x y : D) : (x * y).imI =
    x.re * y.imI + x.imI * y.re + 3 * x.imJ * y.imK - 3 * x.imK * y.imJ := by
  simp [QuaternionAlgebra.imI_mul]; ring
lemma D_imJ_mul (x y : D) : (x * y).imJ =
    x.re * y.imJ - x.imI * y.imK + x.imJ * y.re + x.imK * y.imI := by
  simp [QuaternionAlgebra.imJ_mul]; ring
lemma D_imK_mul (x y : D) : (x * y).imK =
    x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re := by
  simp [QuaternionAlgebra.imK_mul]

lemma pD_mul {x y : D} (hx : pD x (p := p)) (hy : pD y (p := p)) : pD (x * y) (p := p) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [D_re_mul]
    exact pF_sub (pF_sub (pF_sub (pF_mul a1 b1) (pF_mul a2 b2)) (pF_mul (pF_mul pF_three a3) b3))
      (pF_mul (pF_mul pF_three a4) b4)
  · rw [D_imI_mul]
    exact pF_sub (pF_add (pF_add (pF_mul a1 b2) (pF_mul a2 b1)) (pF_mul (pF_mul pF_three a3) b4))
      (pF_mul (pF_mul pF_three a4) b3)
  · rw [D_imJ_mul]
    exact pF_add (pF_add (pF_sub (pF_mul a1 b3) (pF_mul a2 b4)) (pF_mul a3 b1)) (pF_mul a4 b2)
  · rw [D_imK_mul]
    exact pF_add (pF_sub (pF_add (pF_mul a1 b4) (pF_mul a2 b3)) (pF_mul a3 b2)) (pF_mul a4 b1)

end

end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

section
variable (p : ℕ) [Fact p.Prime]

noncomputable def Mq (a b c d : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • Am p + c • Bm p + d • (Am p * Bm p)

lemma rho_Mq (q : D) : rho p q = Mq p (redF p q.re) (redF p q.imI) (redF p q.imJ) (redF p q.imK) := rfl

lemma Mq_entries (a b c d : ZMod p) : Mq p a b c d =
    !![a + c * (xyP p).1 - d * (xyP p).2, -b + c * (xyP p).2 + d * (xyP p).1;
       b + c * (xyP p).2 + d * (xyP p).1, a - c * (xyP p).1 + d * (xyP p).2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mq, Am, Bm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Mq_mul (a b c d a' b' c' d' : ZMod p) : Mq p a b c d * Mq p a' b' c' d' =
    Mq p (a*a' - b*b' - 3*c*c' - 3*d*d') (a*b' + b*a' + 3*c*d' - 3*d*c')
      (a*c' - b*d' + c*a' + d*b') (a*d' + b*c' - c*b' + d*a') := by
  have h := xyP_spec p
  rw [Mq_entries, Mq_entries, Mq_entries]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (c' * c + d' * d) * h
  · linear_combination (-c' * d + d' * c) * h
  · linear_combination (c' * d - d' * c) * h
  · linear_combination (c' * c + d' * d) * h

lemma Mq_det (a b c d : ZMod p) : (Mq p a b c d).det = a^2 + b^2 + 3*c^2 + 3*d^2 := by
  have h := xyP_spec p
  rw [Mq_entries, Matrix.det_fin_two_of]
  linear_combination (-(c^2 + d^2)) * h

lemma Mq_trace (a b c d : ZMod p) : (Mq p a b c d).trace = 2 * a := by
  rw [Mq_entries]; simp [Matrix.trace, Fin.sum_univ_two]; ring

lemma Mq_adj (a b c d : ZMod p) : (Mq p a b c d).adjugate = Mq p a (-b) (-c) (-d) := by
  rw [Mq_entries, Mq_entries, Matrix.adjugate_fin_two_of]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

lemma Mq_add (a b c d a' b' c' d' : ZMod p) :
    Mq p a b c d + Mq p a' b' c' d' = Mq p (a + a') (b + b') (c + c') (d + d') := by
  unfold Mq; simp only [add_smul]; abel

lemma Mq_smul (z a b c d : ZMod p) : z • Mq p a b c d = Mq p (z * a) (z * b) (z * c) (z * d) := by
  unfold Mq; simp only [smul_add, smul_smul]

lemma Mq_neg (a b c d : ZMod p) : -Mq p a b c d = Mq p (-a) (-b) (-c) (-d) := by
  unfold Mq; simp only [neg_smul, neg_add]

lemma two_ne (hp : admissible p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  have := hp.1.two_le; have := hp.2; omega

lemma three_ne (hp : admissible p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  have := hp.1.two_le; have := hp.2; omega

lemma Mq_eq_zero (hp : admissible p) (a b c d : ZMod p) (h : Mq p a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hxy := xyP_spec p
  rw [Mq_entries] at h
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp at e00 e01 e10 e11
  have h2 := two_ne p hp
  have h3 := three_ne p hp
  have ha : 2 * a = 0 := by linear_combination e00 + e11
  have hb : 2 * b = 0 := by linear_combination e10 - e01
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have hc : 6 * c = 0 := by
    linear_combination (-(xyP p).1) * e00 + (xyP p).1 * e11 - (xyP p).2 * e01 - (xyP p).2 * e10 + 2 * c * hxy
  have hd : 6 * d = 0 := by
    linear_combination (xyP p).2 * e00 - (xyP p).2 * e11 - (xyP p).1 * e01 - (xyP p).1 * e10 + 2 * d * hxy
  exact ⟨(mul_eq_zero.1 ha).resolve_left h2, (mul_eq_zero.1 hb).resolve_left h2,
    (mul_eq_zero.1 hc).resolve_left h6, (mul_eq_zero.1 hd).resolve_left h6⟩

end
end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma inv2F : (2 : F)⁻¹ = (⟨1/2, 0⟩ : F) := by
  have := F_inv_nat' 2 (by norm_num); push_cast at this; exact this
lemma inv6F : (6 : F)⁻¹ = (⟨1/6, 0⟩ : F) := by
  have := F_inv_nat' 6 (by norm_num); push_cast at this; exact this
lemma eta_mk : eta = (⟨5/2, 1/2⟩ : F) := by
  unfold eta; rw [omega_eq']; ext <;> simp <;> norm_num
lemma qv_comps : qv.re = (⟨0, -1/2⟩ : F) ∧ qv.imI = (⟨1/2, 0⟩ : F) ∧ qv.imJ = (⟨0, 1/6⟩ : F) ∧
    qv.imK = (⟨1/6, 0⟩ : F) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [qv, scalar, r, qi, qj, qk, one_div, inv2F, inv6F] <;>
    (try ext) <;> norm_num
lemma qu_comps : qu.re = (⟨1/2, 0⟩ : F) ∧ qu.imI = 0 ∧ qu.imJ = (⟨1/2, 0⟩ : F) ∧ qu.imK = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [qu, qj, one_div, inv2F]

section
variable (p : ℕ) [Fact p.Prime] (hp : admissible p)
include hp

lemma natne (n : ℕ) (hn0 : 0 < n) (hn : n < 18) : ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; intro h
  have := Nat.le_of_dvd hn0 h; have := hp.1.two_le; have := hp.2; omega

lemma pq_lit (n : ℕ) (hn0 : 0 < n) (hn : n < 18) (q : ℚ) (m : ℤ) (h : (n : ℚ) * q = m) : pq p q :=
  pq_of_mul n (natne p hp n hn0 hn) q m h

lemma pF_OF (z : OF) : pF (z : F) (p := p) := by
  rw [c_spec z]
  exact pF_mk (pq_add (pq_int _) (pq_lit p hp 2 (by norm_num) (by norm_num) _ (cv z) (by push_cast; ring)))
    (pq_lit p hp 2 (by norm_num) (by norm_num) _ (cv z) (by push_cast; ring))

lemma redF_OF (z : OF) : redF p (z : F) = redP p hp z := by
  rw [c_spec z, redF_mk, redP_apply,
    castq_add (pq_int _) (pq_lit p hp 2 (by norm_num) (by norm_num) ((cv z : ℚ) / 2) (cv z) (by push_cast; ring)),
    castq_eq 2 (natne p hp 2 (by norm_num) (by norm_num)) ((cv z : ℚ) / 2) (cv z) (by push_cast; ring)]
  have h2 := two_ne p hp
  push_cast
  field_simp
  ring

lemma pF_eta : pF eta (p := p) := by
  rw [eta_mk]; exact pF_mk (pq_lit p hp 2 (by norm_num) (by norm_num) _ 5 (by norm_num))
    (pq_lit p hp 2 (by norm_num) (by norm_num) _ 1 (by norm_num))

lemma pF_half : pF (⟨1/2, 0⟩ : F) (p := p) :=
  pF_mk (pq_lit p hp 2 (by norm_num) (by norm_num) _ 1 (by norm_num)) pq_zero

lemma pD_basis (k : Fin 4) : pD (baseBasis k) (p := p) := by
  fin_cases k
  · simp only [baseBasis]; exact ⟨by simpa using pF_one, by simpa using pF_zero,
      by simpa using pF_zero, by simpa using pF_zero⟩
  · simp only [baseBasis]
    refine pD_smul (pF_eta p hp) ⟨?_, ?_, ?_, ?_⟩ <;> simp [qi] <;> first | exact pF_one | exact pF_zero
  · simp only [baseBasis]
    obtain ⟨h1, h2, h3, h4⟩ := qu_comps
    refine pD_smul (pF_eta p hp) ⟨?_, ?_, ?_, ?_⟩
    · show pF qu.re; rw [h1]; exact pF_half p hp
    · show pF qu.imI; rw [h2]; exact pF_zero
    · show pF qu.imJ; rw [h3]; exact pF_half p hp
    · show pF qu.imK; rw [h4]; exact pF_zero
  · simp only [baseBasis]
    obtain ⟨h1, h2, h3, h4⟩ := qv_comps
    refine ⟨?_, ?_, ?_, ?_⟩
    · show pF qv.re; rw [h1]
      exact pF_mk pq_zero (pq_lit p hp 2 (by norm_num) (by norm_num) _ (-1) (by norm_num))
    · show pF qv.imI; rw [h2]; exact pF_half p hp
    · show pF qv.imJ; rw [h3]
      exact pF_mk pq_zero (pq_lit p hp 6 (by norm_num) (by norm_num) _ 1 (by norm_num))
    · show pF qv.imK; rw [h4]
      exact pF_mk (pq_lit p hp 6 (by norm_num) (by norm_num) _ 1 (by norm_num)) pq_zero

lemma pD_base (x : D) (hx : x ∈ baseLattice) : pD x (p := p) := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact pD_basis p hp k
  | zero => exact pD_zero
  | add y z _ _ hy hz => exact pD_add hy hz
  | smul a y _ hy => rw [smul_OF_D'']; exact pD_smul (pF_OF p hp a) hy

lemma rhoD_add {x y : D} (hx : pD x (p := p)) (hy : pD y (p := p)) :
    rho p (x + y) = rho p x + rho p y := by
  rw [rho_Mq, rho_Mq, rho_Mq, Mq_add]
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add]
  rw [redF_add hx.1 hy.1, redF_add hx.2.1 hy.2.1, redF_add hx.2.2.1 hy.2.2.1, redF_add hx.2.2.2 hy.2.2.2]

lemma rhoD_smul {c : F} {x : D} (hc : pF c (p := p)) (hx : pD x (p := p)) :
    rho p (c • x) = redF p c • rho p x := by
  rw [rho_Mq, rho_Mq, Mq_smul]
  simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul]
  rw [redF_mul hp hc hx.1, redF_mul hp hc hx.2.1, redF_mul hp hc hx.2.2.1, redF_mul hp hc hx.2.2.2]

lemma redF_three : redF p (3 : F) = 3 := by unfold redF; simp

lemma rhoD_mul {x y : D} (hx : pD x (p := p)) (hy : pD y (p := p)) :
    rho p (x * y) = rho p x * rho p y := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  rw [rho_Mq, rho_Mq, rho_Mq, Mq_mul, D_re_mul, D_imI_mul, D_imJ_mul, D_imK_mul]
  have h3 : pF (3 : F) (p := p) := pF_three
  simp (disch := (apply_rules [pF_add, pF_sub, pF_mul])) only [redF_add, redF_sub, redF_mul hp]
  rw [redF_three p hp]

end
end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

section
variable (p : ℕ) [Fact p.Prime] (hp : admissible p)
include hp

lemma redF_eta : redF p eta = (smallerRoot p : ZMod p) + 2 := by
  have h2 := two_ne p hp
  rw [eta_mk, redF_mk, castq_eq 2 (natne p hp 2 (by norm_num) (by norm_num)) (5/2) 5 (by norm_num),
    castq_eq 2 (natne p hp 2 (by norm_num) (by norm_num)) (1/2) 1 (by norm_num)]
  push_cast; field_simp; ring

lemma redF_half : redF p (⟨1/2, 0⟩ : F) = (2 : ZMod p)⁻¹ := by
  rw [redF_mk, castq_eq 2 (natne p hp 2 (by norm_num) (by norm_num)) (1/2) 1 (by norm_num)]
  push_cast; simp

lemma redF_qv1 : redF p (⟨0, -1/2⟩ : F) = -((2 * (smallerRoot p : ZMod p) - 1) * (2 : ZMod p)⁻¹) := by
  rw [redF_mk, castq_eq 2 (natne p hp 2 (by norm_num) (by norm_num)) (-1/2) (-1) (by norm_num)]
  push_cast; simp; ring

lemma redF_qv3 : redF p (⟨0, 1/6⟩ : F) = (2 * (smallerRoot p : ZMod p) - 1) * (6 : ZMod p)⁻¹ := by
  rw [redF_mk, castq_eq 6 (natne p hp 6 (by norm_num) (by norm_num)) (1/6) 1 (by norm_num)]
  push_cast; simp; ring

lemma redF_qv4 : redF p (⟨1/6, 0⟩ : F) = (6 : ZMod p)⁻¹ := by
  rw [redF_mk, castq_eq 6 (natne p hp 6 (by norm_num) (by norm_num)) (1/6) 1 (by norm_num)]
  push_cast; simp

lemma rho_b0 : rho p (baseBasis 0) = Mq p 1 0 0 0 := by
  rw [rho_Mq]; simp [baseBasis, redF_one, redF_zero]

lemma rho_b1 : rho p (baseBasis 1) = Mq p 0 ((smallerRoot p : ZMod p) + 2) 0 0 := by
  rw [rho_Mq]; simp [baseBasis, qi, redF_zero, redF_eta p hp]

lemma rho_b2 : rho p (baseBasis 2) =
    Mq p (((smallerRoot p : ZMod p) + 2) * (2 : ZMod p)⁻¹) 0 (((smallerRoot p : ZMod p) + 2) * (2 : ZMod p)⁻¹) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := qu_comps
  rw [rho_Mq]
  simp only [baseBasis, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul, h1, h2, h3, h4, mul_zero, redF_zero]
  rw [redF_mul hp (pF_eta p hp) (pF_half p hp), redF_eta p hp, redF_half p hp]

lemma rho_b3 : rho p (baseBasis 3) =
    Mq p (-((2 * (smallerRoot p : ZMod p) - 1) * (2 : ZMod p)⁻¹)) (2 : ZMod p)⁻¹
      ((2 * (smallerRoot p : ZMod p) - 1) * (6 : ZMod p)⁻¹) (6 : ZMod p)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := qv_comps
  rw [rho_Mq]
  simp only [baseBasis, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, h1, h2, h3, h4]
  rw [redF_qv1 p hp, redF_half p hp, redF_qv3 p hp, redF_qv4 p hp]

end
end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

section B
variable (p : ℕ) [Fact p.Prime] (hp : admissible p)
include hp

theorem rho_add (x y : D) (hx : x ∈ baseLattice) (hy : y ∈ baseLattice) :
    rho p (x + y) = rho p x + rho p y :=
  rhoD_add p hp (pD_base p hp x hx) (pD_base p hp y hy)

theorem rho_mul (x y : D) (hx : x ∈ baseLattice) (hy : y ∈ baseLattice) :
    rho p (x * y) = rho p x * rho p y :=
  rhoD_mul p hp (pD_base p hp x hx) (pD_base p hp y hy)

theorem rho_smul (c : OF) (x : D) (hx : x ∈ baseLattice) :
    rho p ((c : F) • x) = redP p hp c • rho p x := by
  rw [rhoD_smul p hp (pF_OF p hp c) (pD_base p hp x hx), redF_OF p hp]

theorem rho_neg (x : D) : rho p (-x) = -rho p x := by
  rw [rho_Mq, rho_Mq, Mq_neg]
  simp only [QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg,
    QuaternionAlgebra.imK_neg, redF_neg]

theorem rho_one : rho p 1 = 1 := by
  rw [rho_Mq]; simp [redF_one, redF_zero, Mq]

theorem rho_conj (x : D) : rho p (conjugate x) = (rho p x).adjugate := by
  rw [rho_Mq, rho_Mq, Mq_adj]
  simp only [conjugate, redF_neg]

theorem det_rho (x : D) (hx : x ∈ baseLattice) (n : OF) (hn : (n : F) = nrd x) :
    (rho p x).det = redP p hp n := by
  obtain ⟨a1, a2, a3, a4⟩ := pD_base p hp x hx
  have h3 : pF (3 : F) (p := p) := pF_three
  rw [rho_Mq, Mq_det, ← redF_OF p hp n, hn]
  unfold nrd
  simp only [pow_two]
  rw [redF_add (pF_add (pF_add (pF_mul a1 a1) (pF_mul a2 a2)) (pF_mul h3 (pF_mul a3 a3)))
      (pF_mul h3 (pF_mul a4 a4)),
    redF_add (pF_add (pF_mul a1 a1) (pF_mul a2 a2)) (pF_mul h3 (pF_mul a3 a3)),
    redF_add (pF_mul a1 a1) (pF_mul a2 a2), redF_mul hp a1 a1, redF_mul hp a2 a2,
    redF_mul hp h3 (pF_mul a3 a3), redF_mul hp a3 a3, redF_mul hp h3 (pF_mul a4 a4),
    redF_mul hp a4 a4, redF_three p hp]

theorem trace_rho (x : D) (hx : x ∈ baseLattice) (t : OF) (ht : (t : F) = trd x) :
    (rho p x).trace = redP p hp t := by
  obtain ⟨a1, a2, a3, a4⟩ := pD_base p hp x hx
  have h2 : pF (2 : F) (p := p) := ⟨by simpa using pq_ofNat (p := p) 2, by simpa using pq_zero⟩
  rw [rho_Mq, Mq_trace, ← redF_OF p hp t, ht]
  unfold trd
  rw [redF_mul hp h2 a1]
  congr 1; unfold redF; simp

lemma E_ne : (smallerRoot p : ZMod p) + 2 ≠ 0 := by
  intro hE
  apply two_ne p hp
  have := root_zmod p hp
  have hs : (smallerRoot p : ZMod p) = -2 := by linear_combination hE
  rw [hs] at this; linear_combination this

lemma rho_comb (c : Fin 4 → OF) : rho p (∑ k, c k • baseBasis k) =
    Mq p (redP p hp (c 0) + redP p hp (c 2) * ((smallerRoot p : ZMod p) + 2) * (2 : ZMod p)⁻¹
          - redP p hp (c 3) * (2 * (smallerRoot p : ZMod p) - 1) * (2 : ZMod p)⁻¹)
      (redP p hp (c 1) * ((smallerRoot p : ZMod p) + 2) + redP p hp (c 3) * (2 : ZMod p)⁻¹)
      (redP p hp (c 2) * ((smallerRoot p : ZMod p) + 2) * (2 : ZMod p)⁻¹
          + redP p hp (c 3) * (2 * (smallerRoot p : ZMod p) - 1) * (6 : ZMod p)⁻¹)
      (redP p hp (c 3) * (6 : ZMod p)⁻¹) := by
  have hy : ∀ k, pD (c k • baseBasis k) (p := p) := fun k => by
    rw [smul_OF_D'']; exact pD_smul (pF_OF p hp _) (pD_basis p hp k)
  have hs : ∀ k, rho p (c k • baseBasis k) = redP p hp (c k) • rho p (baseBasis k) := fun k => by
    rw [smul_OF_D'', rhoD_smul p hp (pF_OF p hp _) (pD_basis p hp k), redF_OF p hp]
  rw [Fin.sum_univ_four, rhoD_add p hp (pD_add (pD_add (hy 0) (hy 1)) (hy 2)) (hy 3),
    rhoD_add p hp (pD_add (hy 0) (hy 1)) (hy 2), rhoD_add p hp (hy 0) (hy 1),
    hs, hs, hs, hs, rho_b0 p hp, rho_b1 p hp, rho_b2 p hp, rho_b3 p hp,
    Mq_smul, Mq_smul, Mq_smul, Mq_smul, Mq_add, Mq_add, Mq_add]
  congr 1 <;> ring

theorem rho_ker (x : D) (hx : x ∈ baseLattice) (h0 : rho p x = 0) (πO : OF)
    (hP : P p = Ideal.span {πO}) : ∃ e ∈ baseLattice, x = (πO : F) • e := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun OF).1 hx
  rw [rho_comb p hp] at h0
  obtain ⟨e0, e1, e2, e3⟩ := Mq_eq_zero p hp _ _ _ _ h0
  have h2 : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (two_ne p hp)
  have h6 : (6 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero (two_ne p hp) (three_ne p hp))
  have hE := E_ne p hp
  have c3 : redP p hp (c 3) = 0 := (mul_eq_zero.1 e3).resolve_right h6
  rw [c3] at e0 e1 e2
  have c2 : redP p hp (c 2) = 0 := by
    have : redP p hp (c 2) * ((smallerRoot p : ZMod p) + 2) * (2 : ZMod p)⁻¹ = 0 := by
      simpa using e2
    rcases mul_eq_zero.1 this with h | h
    · exact (mul_eq_zero.1 h).resolve_right hE
    · exact absurd h h2
  have c1 : redP p hp (c 1) = 0 := by
    have : redP p hp (c 1) * ((smallerRoot p : ZMod p) + 2) = 0 := by simpa using e1
    exact (mul_eq_zero.1 this).resolve_right hE
  have c0 : redP p hp (c 0) = 0 := by rw [c2] at e0; simpa using e0
  have hcP : ∀ k, c k ∈ P p := by
    intro k; apply mem_P_of p hp
    fin_cases k
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  have hd : ∀ k, ∃ d : OF, d * πO = c k := fun k => by
    have := hcP k; rw [hP] at this; exact Ideal.mem_span_singleton'.1 this
  choose d hd using hd
  refine ⟨∑ k, d k • baseBasis k, ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · rw [← smul_OF_D'', Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hd k, smul_smul, mul_comm]

lemma Mq_coords (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    M = Mq p ((M 0 0 + M 1 1) * (2 : ZMod p)⁻¹) ((M 1 0 - M 0 1) * (2 : ZMod p)⁻¹)
      (-((xyP p).1 * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) + (xyP p).2 * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹))
        * (3 : ZMod p)⁻¹)
      (-((xyP p).1 * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹) - (xyP p).2 * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹))
        * (3 : ZMod p)⁻¹) := by
  have hxy := xyP_spec p
  have i2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne p hp)
  have i3 : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (three_ne p hp)
  set h := (2 : ZMod p)⁻¹
  set t3 := (3 : ZMod p)⁻¹
  set u := (M 0 0 - M 1 1) * h
  set v := (M 0 1 + M 1 0) * h
  rw [Mq_entries]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-(M 0 0)) * i2 + (t3 * u) * hxy - u * i3
  · linear_combination (-(M 0 1)) * i2 + (t3 * v) * hxy - v * i3
  · linear_combination (-(M 1 0)) * i2 + (t3 * v) * hxy - v * i3
  · linear_combination (-(M 1 1)) * i2 - (t3 * u) * hxy + u * i3

theorem rho_surj (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : ∃ x ∈ baseLattice, rho p x = M := by
  set a := (M 0 0 + M 1 1) * (2 : ZMod p)⁻¹
  set b := (M 1 0 - M 0 1) * (2 : ZMod p)⁻¹
  set c := (-((xyP p).1 * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) + (xyP p).2 * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹))
        * (3 : ZMod p)⁻¹)
  set d := (-((xyP p).1 * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹) - (xyP p).2 * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹))
        * (3 : ZMod p)⁻¹)
  have hM := Mq_coords p hp M
  set E := (smallerRoot p : ZMod p) + 2
  set T := 2 * (smallerRoot p : ZMod p) - 1
  set h := (2 : ZMod p)⁻¹
  set w := (6 : ZMod p)⁻¹
  set ei := E⁻¹
  have i2 : 2 * h = 1 := mul_inv_cancel₀ (two_ne p hp)
  have i6 : 6 * w = 1 := mul_inv_cancel₀ (by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero (two_ne p hp) (three_ne p hp))
  have ie : E * ei = 1 := mul_inv_cancel₀ (E_ne p hp)
  set z3 := 6 * d
  set z2 := (c - d * T) * 2 * ei
  set z1 := (b - 3 * d) * ei
  set z0 := a - z2 * E * h + z3 * T * h
  let zf : Fin 4 → ZMod p := ![z0, z1, z2, z3]
  refine ⟨∑ k, (((zf k).val : ℕ) : OF) • baseBasis k,
    Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)), ?_⟩
  rw [rho_comb p hp]
  have hz : ∀ k, redP p hp (((zf k).val : ℕ) : OF) = zf k := fun k => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [hz, hz, hz, hz, hM]
  simp only [zf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  congr 1
  · simp only [z0]; ring
  · simp only [z1, z3]; linear_combination (b - 3 * d) * ie + 3 * d * i2
  · simp only [z2, z3]; linear_combination (c - d * T) * 2 * h * ie + (c - d * T) * i2 + d * T * i6
  · simp only [z3]; linear_combination d * i6

end B
end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical

section C
variable {K : Type*} [Field K]

theorem lineIdx_neg (M : Matrix (Fin 2) (Fin 2) K) : lineIdx (-M) = lineIdx M := by
  unfold lineIdx
  simp only [Matrix.neg_apply, ne_eq, neg_eq_zero, neg_div_neg_eq]

theorem lineIdx_smul (c : K) (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    lineIdx (c • M) = lineIdx M := by
  unfold lineIdx
  simp only [Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or,
    mul_div_mul_left _ _ hc]

lemma rhs_cases (e f g h : K) (t : Option K)
    (hl : t = (if e ≠ 0 then some (g / e) else if f ≠ 0 then some (h / f) else none)) :
    (e ≠ 0 ∧ t = some (g / e)) ∨ (e = 0 ∧ f ≠ 0 ∧ t = some (h / f)) ∨ (e = 0 ∧ f = 0 ∧ t = none) := by
  by_cases he : e = 0
  · by_cases hf : f = 0
    · right; right; simp_all
    · right; left; simp_all
  · left; simp_all

lemma cancel_left {x y : K} (hx : x ≠ 0) (h : x * y = 0) : y = 0 :=
  (mul_eq_zero.1 h).resolve_left hx

lemma adj_core (a b c d e f g h : K) (hM : a * d - b * c = 0) (hN : e * h - f * g = 0)
    (hl : (if a ≠ 0 then some (c / a) else if b ≠ 0 then some (d / b) else none) =
      (if e ≠ 0 then some (g / e) else if f ≠ 0 then some (h / f) else none)) :
    d * e - b * g = 0 ∧ d * f - b * h = 0 ∧ -c * e + a * g = 0 ∧ -c * f + a * h = 0 := by
  rcases rhs_cases e f g h _ hl with ⟨he, hr⟩ | ⟨he, hf, hr⟩ | ⟨he, hf, hr⟩
  · by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [ha, hb] at hr
      · simp only [ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, if_false, if_true,
          Option.some.injEq] at hr
        subst ha
        have hc : c = 0 := cancel_left hb (by linear_combination -hM)
        subst hc
        rw [div_eq_div_iff hb he] at hr
        refine ⟨by linear_combination hr, cancel_left he (by linear_combination f * hr - b * hN),
          by ring, by ring⟩
    · simp only [ha, ne_eq, not_false_eq_true, if_true, Option.some.injEq] at hr
      rw [div_eq_div_iff ha he] at hr
      refine ⟨cancel_left ha (by linear_combination e * hM + b * hr),
        cancel_left (mul_ne_zero ha he) (by linear_combination e * f * hM + b * f * hr - a * b * hN),
        by linear_combination -hr, cancel_left he (by linear_combination a * hN - f * hr)⟩
  · subst he
    have hg : g = 0 := cancel_left hf (by linear_combination -hN)
    subst hg
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [ha, hb] at hr
      · simp only [ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, if_false, if_true,
          Option.some.injEq] at hr
        subst ha
        have hc : c = 0 := cancel_left hb (by linear_combination -hM)
        subst hc
        rw [div_eq_div_iff hb hf] at hr
        refine ⟨by ring, by linear_combination hr, by ring, by ring⟩
    · simp only [ha, ne_eq, not_false_eq_true, if_true, Option.some.injEq] at hr
      rw [div_eq_div_iff ha hf] at hr
      refine ⟨by ring, cancel_left ha (by linear_combination f * hM + b * hr), by ring,
        by linear_combination -hr⟩
  · subst he hf
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha hb; refine ⟨by ring, by ring, by ring, by ring⟩
      · simp [ha, hb] at hr
    · simp [ha] at hr

theorem adj_mul_eq_zero (M N : Matrix (Fin 2) (Fin 2) K) (hM : M.det = 0) (hN : N.det = 0)
    (hM0 : M ≠ 0) (hN0 : N ≠ 0) (h : lineIdx M = lineIdx N) : M.adjugate * N = 0 := by
  rw [Matrix.det_fin_two] at hM hN
  unfold lineIdx at h
  obtain ⟨h1, h2, h3, h4⟩ := adj_core _ _ _ _ _ _ _ _ hM hN h
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

theorem lineIdx_Mt_mul (t : Option K) (N : Matrix (Fin 2) (Fin 2) K) (h : Mt t * N ≠ 0) :
    lineIdx (Mt t * N) = t := by
  cases t with
  | none =>
    unfold lineIdx Mt; simp [Matrix.mul_apply, Fin.sum_univ_two]
  | some a =>
    unfold lineIdx
    have e00 : (Mt (some a) * N) 0 0 = N 0 0 := by simp [Mt, Matrix.mul_apply, Fin.sum_univ_two]
    have e01 : (Mt (some a) * N) 0 1 = N 0 1 := by simp [Mt, Matrix.mul_apply, Fin.sum_univ_two]
    have e10 : (Mt (some a) * N) 1 0 = a * N 0 0 := by simp [Mt, Matrix.mul_apply, Fin.sum_univ_two]
    have e11 : (Mt (some a) * N) 1 1 = a * N 0 1 := by simp [Mt, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e00, e01, e10, e11]
    by_cases h0 : N 0 0 = 0
    · by_cases h1 : N 0 1 = 0
      · exfalso; apply h; ext i j
        fin_cases i <;> fin_cases j <;> simp [Mt, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
      · simp [h0, h1]
    · simp [h0]

theorem det_Mt (t : Option K) : (Mt t).det = 0 := by
  cases t <;> simp [Mt, Matrix.det_fin_two]

theorem exists_trace_Mt (t : Option K) : ∃ N : Matrix (Fin 2) (Fin 2) K, (Mt t * N).trace = 1 := by
  cases t with
  | none => exact ⟨!![0, 1; 0, 0], by simp [Mt, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]⟩
  | some a => exact ⟨!![1, 0; 0, 0], by simp [Mt, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]⟩
end C

end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

lemma ngd_exists_approx (R : Place) (c : OF) (hc : c ∉ R.asIdeal) (m : ℕ) :
    ∃ t : OF, R.intValuation (1 - c * t) ≤ exp (-(m:ℤ)) := by
  obtain ⟨t, ht⟩ := Ideal.IsMaximal.exists_inv R.isMaximal hc

  obtain ⟨i, hi, hti⟩ := ht
  set a : OF := 1 - c * t with ha
  have haR : a ∈ R.asIdeal := by
    have : a = i := by rw [ha, ← hti]; ring
    rw [this]; exact hi
  refine ⟨t * ∑ i ∈ Finset.range m, a ^ i, ?_⟩
  have e : 1 - c * (t * ∑ i ∈ Finset.range m, a ^ i) = a ^ m := by
    rw [← mul_assoc, show c * t = 1 - a by rw [ha]; ring, mul_neg_geom_sum]; ring
  rw [e, HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact Ideal.pow_mem_pow haR m

lemma ngd_v_coe (R : Place) (z : OF) :
    R.valuation F (z : F) = R.intValuation z := by
  rw [show ((z : F)) = algebraMap OF F z from rfl, HeightOneSpectrum.valuation_of_algebraMap]

lemma ngd_inv_mem (L : Submodule OF D) (R : Place) (c : OF) (hc : c ∉ R.asIdeal)
    (y : D) (hy : y ∈ L) : localize R ((c : F)⁻¹ • y) ∈ completed (L : Set D) R := by
  choose t ht using ngd_exists_approx R c hc
  have hc0 : (c : F) ≠ 0 := by
    intro h; apply hc; rw [(NumberField.RingOfIntegers.coe_eq_zero_iff).1 h]; exact R.asIdeal.zero_mem
  have hvc : R.valuation F (c : F) = 1 := by
    rw [ngd_v_coe]; exact HeightOneSpectrum.intValuation_eq_one_iff.2 hc
  have hlim : Tendsto (fun m => algebraMap F (LocalField R) ((t m : OF) : F)) atTop
      (𝓝 (algebraMap F (LocalField R) (c : F)⁻¹)) := by
    apply tendsto_of_v_le R
    intro m
    rw [← map_sub, vF_alg]
    have e : ((t m : OF) : F) - (c : F)⁻¹ = (c : F)⁻¹ * (-(((1 - c * t m : OF)) : F)) := by
      push_cast; field_simp; ring
    rw [e, map_mul, Valuation.map_neg, map_inv₀, hvc, inv_one, one_mul, ngd_v_coe]
    exact ht m
  have hc' := ((continuous_smul_local R (localize R y)).tendsto _).comp hlim
  have hc'' : Tendsto (fun m => localize R (((t m : OF) : F) • y)) atTop
      (𝓝 (localize R ((c : F)⁻¹ • y))) := by
    rw [localize_smul_H]
    refine hc'.congr (fun m => ?_)
    simp only [Function.comp_apply]
    rw [localize_smul_H]
  refine mem_closure_of_tendsto hc'' (Eventually.of_forall fun m => ⟨_, ?_, rfl⟩)
  rw [← smul_OF_D'']; exact L.smul_mem _ hy

lemma ngd_add_mem (L : Submodule OF D) (R : Place) {a b : LocalD R}
    (ha : a ∈ completed (L : Set D) R) (hb : b ∈ completed (L : Set D) R) :
    a + b ∈ completed (L : Set D) R := by
  refine map_mem_closure₂ (f := fun a b : LocalD R => a + b) (continuous_add_local R) ha hb ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨x + y, L.add_mem hx hy, localize_add_H x y⟩

lemma ngd_mulLeft (R : Place) (X : LocalD R) : Continuous (fun Z : LocalD R => X * Z) := by
  apply continuous_induced_rng.2
  have hc : ∀ i : Fin 4, Continuous (fun Z : LocalD R => (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)) Z i) :=
    fun i => (continuous_apply i).comp continuous_induced_dom
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp only [QuaternionAlgebra.equivTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    apply_rules [Continuous.add, Continuous.sub, Continuous.neg, Continuous.mul, continuous_const]

lemma ngd_mul_conj (x : D) : x * conjugate x = nrd x • (1 : D) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [conjugate, nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

lemma ngd_conj_mul (x : D) : conjugate x * x = nrd x • (1 : D) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [conjugate, nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

def JS (L : Submodule OF D) (g : D) (π : OF) : Submodule OF D where
  carrier := Jset L g π
  add_mem' := by
    rintro _ _ ⟨e1, he1, f1, hf1, rfl⟩ ⟨e2, he2, f2, hf2, rfl⟩
    exact ⟨e1 + e2, L.add_mem he1 he2, f1 + f2, L.add_mem hf1 hf2, by rw [mul_add, smul_add]; abel⟩
  zero_mem' := ⟨0, L.zero_mem, 0, L.zero_mem, by simp⟩
  smul_mem' := by
    rintro a _ ⟨e, he, f, hf, rfl⟩
    refine ⟨a • e, L.smul_mem a he, a • f, L.smul_mem a hf, ?_⟩
    simp only [smul_OF_D'', smul_add, mul_smul_comm]
    rw [smul_comm (a : F) (π : F) f]

lemma JS_coe (L : Submodule OF D) (g : D) (π : OF) : ((JS L g π : Submodule OF D) : Set D) = Jset L g π := rfl

lemma ngd_coe_ne (z : OF) (hz : z ≠ 0) : (z : F) ≠ 0 := fun h =>
  hz ((NumberField.RingOfIntegers.coe_eq_zero_iff).1 h)

theorem J_locPrin (L : Submodule OF D) (hone : (1 : D) ∈ L)
    (hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L) (hconj : ∀ x ∈ L, conjugate x ∈ L)
    (hfull : fullLattice (L : Set D))
    (Pp : Ideal OF) (πO w : OF) (g : D) (hg : g ∈ L) (hπ0 : πO ≠ 0) (hw0 : w ≠ 0)
    (hπR : ∀ R : Place, R.asIdeal ≠ Pp → πO ∉ R.asIdeal)
    (hwR : ∀ R : Place, R.asIdeal = Pp → w ∉ R.asIdeal)
    (hnrd : nrd g = (πO : F) * (w : F)) :
    locallyPrincipal (L : Set D) (Jset L g πO) := by
  have hπF := ngd_coe_ne πO hπ0
  have hwF := ngd_coe_ne w hw0
  obtain ⟨L', hL'c, hfg, hspan⟩ := hfull
  have hL' : L' = L := SetLike.coe_injective hL'c
  subst hL'
  have hJL : JS L' g πO ≤ L' := by
    rintro _ ⟨e, he, f, hf, rfl⟩
    exact L'.add_mem (hmul _ hg _ he) (by rw [← smul_OF_D'']; exact L'.smul_mem _ hf)
  have hπmem : ∀ y ∈ L', (πO : F) • y ∈ Jset L' g πO := fun y hy =>
    ⟨0, L'.zero_mem, y, hy, by simp⟩
  have hgmem : ∀ e ∈ L', g * e ∈ Jset L' g πO := fun e he =>
    ⟨e, he, 0, L'.zero_mem, by simp⟩

  have hright : rightIdeal (L' : Set D) (Jset L' g πO) := by
    refine ⟨⟨JS L' g πO, rfl, ?_, ?_⟩, ?_⟩
    · have : IsNoetherian OF L' := isNoetherian_of_fg_of_noetherian L' hfg
      exact Submodule.FG.of_le_of_isNoetherian hJL
    · rw [eq_top_iff, ← hspan]
      apply Submodule.span_le.2
      intro y hy
      have : y = (πO : F)⁻¹ • ((πO : F) • y) := by rw [smul_smul, inv_mul_cancel₀ hπF, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hπmem y hy))
    · rintro _ ⟨e, he, f, hf, rfl⟩ a ha
      exact ⟨e * a, hmul _ he _ ha, f * a, hmul _ hf _ ha, by rw [add_mul, mul_assoc, smul_mul_assoc]⟩
  refine ⟨hright, fun R => ?_⟩
  by_cases hR : R.asIdeal = Pp
  ·
    have hn0 : nrd g ≠ 0 := by rw [hnrd]; exact mul_ne_zero hπF hwF
    set ginv : D := (nrd g)⁻¹ • conjugate g with hginv
    have h1 : g * ginv = 1 := by
      rw [hginv, mul_smul_comm, ngd_mul_conj, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    have h2 : ginv * g = 1 := by
      rw [hginv, smul_mul_assoc, ngd_conj_mul, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    let x : (LocalD R)ˣ := ⟨localize R g, localize R ginv,
      by rw [← localize_mul, h1, localize_one], by rw [← localize_mul, h2, localize_one]⟩
    refine ⟨x, ?_⟩
    have himg : (fun a => (x : LocalD R) * a) '' completed (L' : Set D) R =
        (fun a => ((x⁻¹ : (LocalD R)ˣ) : LocalD R) * a) ⁻¹' completed (L' : Set D) R := by
      refine congrFun (Set.image_eq_preimage_of_inverse ?_ ?_) _
      · intro a; simp [← mul_assoc]
      · intro a; simp [← mul_assoc]
    apply Set.Subset.antisymm
    · apply closure_minimal _ (by rw [himg]; exact isClosed_closure.preimage (ngd_mulLeft R _))
      rintro _ ⟨y, ⟨e, he, f, hf, rfl⟩, rfl⟩
      rw [himg, Set.mem_preimage]
      show localize R ginv * localize R (g * e + (πO : F) • f) ∈ _
      rw [← localize_mul]
      have e1 : ginv * (g * e + (πO : F) • f) = e + (w : F)⁻¹ • (conjugate g * f) := by
        rw [mul_add, ← mul_assoc, h2, one_mul, mul_smul_comm, hginv, smul_mul_assoc, smul_smul,
          hnrd]
        congr 2
        field_simp
      rw [e1, localize_add_H]
      refine ngd_add_mem L' R (subset_closure ⟨e, he, rfl⟩) ?_
      exact ngd_inv_mem L' R w (hwR R hR) _ (hmul _ (hconj _ hg) _ hf)
    · rintro _ ⟨z, hz, rfl⟩
      have := image_closure_subset_closure_image (f := fun a => (x : LocalD R) * a)
        (s := localize R '' (L' : Set D)) (ngd_mulLeft R _) ⟨z, hz, rfl⟩
      refine closure_mono ?_ this
      rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨g * e, hgmem e he, localize_mul R g e⟩
  · refine ⟨1, ?_⟩
    simp only [Units.val_one, one_mul, Set.image_id']
    apply Set.Subset.antisymm
    · exact closure_mono (Set.image_mono hJL)
    · apply closure_minimal _ isClosed_closure
      rintro _ ⟨y, hy, rfl⟩
      have : y = (πO : F)⁻¹ • ((πO : F) • y) := by rw [smul_smul, inv_mul_cancel₀ hπF, one_smul]
      rw [this]
      exact ngd_inv_mem (JS L' g πO) R πO (hπR R hR) _ (hπmem y hy)

end RamanujanLiftTower136.Tower.NG

namespace RamanujanLiftTower136.Tower.NG
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma nrd_smul_NG (c : F) (x : D) : nrd (c • x) = c ^ 2 * nrd x := by
  simp only [nrd, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul]; ring

lemma mul_conj_NG (x : D) : x * conjugate x = nrd x • (1 : D) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [conjugate, nrd, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

lemma conj_mul_NG (x : D) : conjugate x * x = nrd x • (1 : D) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [conjugate, nrd, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

lemma conj_eq_NG (x : D) : conjugate x = trd x • (1 : D) - x := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [conjugate, trd] <;> ring

lemma nrd_add_NG (a b : D) : nrd (a + b) = nrd a + trd (a * conjugate b) + nrd b := by
  simp only [nrd, trd, conjugate, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul]; ring

lemma conj_smul_NG (c : F) (x : D) : conjugate (c • x) = c • conjugate x := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [conjugate]

lemma trd_smul_NG (c : F) (x : D) : trd (c • x) = c * trd x := by
  simp [trd]; ring

lemma nrd_scalar_NG (c : F) : nrd (scalar c) = c ^ 2 := by
  simp [nrd, scalar]

lemma mul_eq_zero_NG {x z : D} (hx : x ≠ 0) (h : x * z = 0) : z = 0 := by
  have := congrArg nrd h
  rw [nrd_mul''] at this
  have h0 : nrd (0 : D) = 0 := by simp [nrd]
  rw [h0] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (nrd_eq_zero' h1) hx
  · exact nrd_eq_zero' h1

lemma tauPlus_eq_zero_NG (z : F) (h : tauPlus z = 0) : z = 0 := by
  have := tau_prod z
  rw [h, zero_mul] at this
  have h2 : QuadraticAlgebra.norm z = 0 := by exact_mod_cast this.symm
  by_contra hz
  exact norm_ne_zero' z hz h2

lemma tauMinus_eq_zero_NG (z : F) (h : tauMinus z = 0) : z = 0 := by
  have := tau_prod z
  rw [h, mul_zero] at this
  have h2 : QuadraticAlgebra.norm z = 0 := by exact_mod_cast this.symm
  by_contra hz
  exact norm_ne_zero' z hz h2

noncomputable def tauPHom : F →+* ℝ where
  toFun := tauPlus
  map_one' := by unfold tauPlus; simp
  map_mul' := tauPlus_mul
  map_zero' := by unfold tauPlus; simp
  map_add' := by intro x y; unfold tauPlus; simp; ring

noncomputable def tauMHom : F →+* ℝ where
  toFun := tauMinus
  map_one' := by unfold tauMinus; simp
  map_mul' := tauMinus_mul
  map_zero' := by unfold tauMinus; simp
  map_add' := by intro x y; unfold tauMinus; simp; ring

lemma nrd_tp_NG (x : D) (hx : x ≠ 0) : totallyPositive (nrd x) := by
  have hsum : ∀ τ : F →+* ℝ, (∀ z, τ z = 0 → z = 0) → 0 < τ (nrd x) := by
    intro τ hτ
    have e : τ (nrd x) = (τ x.re)^2 + (τ x.imI)^2 + 3 * (τ x.imJ)^2 + 3 * (τ x.imK)^2 := by
      simp [nrd, map_add, map_mul, map_pow, map_ofNat]
    rw [e]
    by_contra hle; push Not at hle
    have h1 : τ x.re = 0 := by nlinarith [sq_nonneg (τ x.re), sq_nonneg (τ x.imI), sq_nonneg (τ x.imJ), sq_nonneg (τ x.imK)]
    have h2 : τ x.imI = 0 := by nlinarith [sq_nonneg (τ x.re), sq_nonneg (τ x.imI), sq_nonneg (τ x.imJ), sq_nonneg (τ x.imK)]
    have h3 : τ x.imJ = 0 := by nlinarith [sq_nonneg (τ x.re), sq_nonneg (τ x.imI), sq_nonneg (τ x.imJ), sq_nonneg (τ x.imK)]
    have h4 : τ x.imK = 0 := by nlinarith [sq_nonneg (τ x.re), sq_nonneg (τ x.imI), sq_nonneg (τ x.imJ), sq_nonneg (τ x.imK)]
    apply hx; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · exact hτ _ h1
    · exact hτ _ h2
    · exact hτ _ h3
    · exact hτ _ h4
  exact ⟨hsum tauPHom tauPlus_eq_zero_NG, hsum tauMHom tauMinus_eq_zero_NG⟩

lemma idealEquivalent_equivalence : Equivalence idealEquivalent where
  refl I := ⟨1, by simp⟩
  symm := by
    rintro I J ⟨x, rfl⟩
    refine ⟨x⁻¹, ?_⟩
    rw [Set.image_image]; simp [← mul_assoc]
  trans := by
    rintro I J K ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨y * x, ?_⟩
    rw [Set.image_image]; simp [mul_assoc]

lemma class_one_principal (A : Set D) (hA : isOrder A) (hcl : Nat.card (ClassSet A) = 1)
    (J : Set D) (hJ : locallyPrincipal A J) : ∃ h : Dˣ, J = (fun a => (h : D) * a) '' A := by
  have hAA : locallyPrincipal A A :=
    ⟨⟨hA.1, fun x hx a ha => hA.2.2 x hx a ha⟩, fun R => ⟨1, by simp⟩⟩
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 hcl
  have := Subsingleton.elim (α := ClassSet A) ⟨idealClass J, J, hJ, rfl⟩ ⟨idealClass A, A, hAA, rfl⟩
  have hq : idealClass J = idealClass A := congrArg Subtype.val this
  have hrel := (Equivalence.eqvGen_iff idealEquivalent_equivalence).1 (Quot.eqvGen_exact hq)
  obtain ⟨x, hx⟩ := hrel
  refine ⟨x⁻¹, ?_⟩
  rw [hx, Set.image_image]; simp [← mul_assoc]

lemma idealAsModule_mem (I : Ideal OF) (z : F) (hz : z ∈ idealAsModule I) :
    ∃ a ∈ I, (a : F) = z := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact ⟨a, ha, rfl⟩
  | zero => exact ⟨0, I.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, I.add_mem ha hb, by push_cast; rfl⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨c * a, I.mul_mem_left c ha, by rw [Algebra.smul_def]; rfl⟩

lemma pi_gen (p : ℕ) (pi : F) (hprincipal : principalIdeal pi = idealAsModule (P p)) :
    ∃ πO : OF, (πO : F) = pi ∧ P p = Ideal.span {πO} := by
  have hpi : pi ∈ idealAsModule (P p) := hprincipal ▸ Submodule.subset_span rfl
  obtain ⟨πO, hπP, hπ⟩ := idealAsModule_mem _ _ hpi
  refine ⟨πO, hπ, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 hπP)⟩
  intro a ha
  have : (a : F) ∈ principalIdeal pi := hprincipal ▸ Submodule.subset_span ⟨a, ha, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
  rw [Ideal.mem_span_singleton']
  refine ⟨c, NumberField.RingOfIntegers.ext ?_⟩
  rw [← hc, ← hπ, Algebra.smul_def]; rfl

lemma P_eq_ker (p : ℕ) (hp : admissible p) : P p = RingHom.ker (redP p hp) :=
  le_antisymm (P_le_ker p hp) (fun x hx => mem_P_of p hp x hx)

lemma P_prime (p : ℕ) (hp : admissible p) : (P p).IsPrime := by
  haveI : Fact p.Prime := ⟨hp.1⟩
  rw [P_eq_ker p hp]; exact RingHom.ker_isPrime _

lemma E0_order : isOrder (baseLattice : Set D) := base_eq_level ▸ levelOrder_isOrder 0

lemma E0_one : (1 : D) ∈ baseLattice := E0_order.2.1
lemma E0_mul {x y : D} (hx : x ∈ baseLattice) (hy : y ∈ baseLattice) : x * y ∈ baseLattice :=
  E0_order.2.2 x hx y hy
lemma E0_smul (c : OF) {x : D} (hx : x ∈ baseLattice) : (c : F) • x ∈ baseLattice := by
  rw [← smul_OF_D'']; exact baseLattice.smul_mem c hx

lemma E0_trd {x : D} (hx : x ∈ baseLattice) : ∃ t : OF, (t : F) = trd x :=
  order_trd E0_order hx

lemma E0_conj {x : D} (hx : x ∈ baseLattice) : conjugate x ∈ baseLattice := by
  obtain ⟨t, ht⟩ := E0_trd hx
  rw [conj_eq_NG, ← ht]
  exact baseLattice.sub_mem (E0_smul t E0_one) hx

lemma E0_sub_O {x : D} (hx : x ∈ baseLattice) : x ∈ orderLattice := by
  have : x ∈ levelOrder 0 := base_eq_level ▸ hx
  exact levelOrder_sub_O 0 this

lemma E0_nrd {x : D} (hx : x ∈ baseLattice) : ∃ n : OF, (n : F) = nrd x := by
  obtain ⟨t, ht⟩ := E0_trd hx
  have hmem : nrd x • (1 : D) ∈ baseLattice := by
    have e : nrd x • (1 : D) = trd x • x - x * x := by
      have := quat_rel x; rw [← sub_eq_zero]; rw [← this]; abel
    rw [e, ← ht]
    exact baseLattice.sub_mem (E0_smul t hx) (E0_mul hx hx)
  obtain ⟨w, hw⟩ := gc_int (E0_sub_O hmem) 0
  refine ⟨w, ?_⟩
  rw [hw, gc_smul]
  have : gc (1 : D) 0 = 1 := by
    have := gc_basis 0 0; simpa [orderBasis] using this
  rw [this, mul_one]

section main
variable (p : ℕ) (hp : admissible p) (pi : F) (πO : OF) (hπ : (πO : F) = pi)
  (hP : P p = Ideal.span {πO})

include hp hP in
lemma redP_pi : redP p hp πO = 0 := by
  have : πO ∈ P p := hP ▸ Ideal.mem_span_singleton_self _
  rw [P_eq_ker p hp] at this; exact this

include hP in
lemma mem_P_iff_dvd (a : OF) : a ∈ P p ↔ ∃ k, a = πO * k := by
  rw [hP, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, mul_comm _ _⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, mul_comm _ _⟩

include hp hP in
lemma piO_ne_zero : πO ≠ 0 := by
  intro h
  have := P_ne_bot p hp
  rw [hP, h, Ideal.span_singleton_eq_bot.2 rfl] at this
  exact this rfl

include hp hP in
lemma piO_not_unit : ¬ IsUnit πO := by
  intro hu
  have := (P_prime p hp).ne_top
  rw [hP, Ideal.span_singleton_eq_top.2 hu] at this
  exact this rfl

include hp hπ hP in

lemma rho_ne_zero [Fact p.Prime] (x : D) (hx : x ∈ baseLattice) (hn : nrd x = pi) :
    rho p x ≠ 0 := by
  intro h0
  obtain ⟨e, he, rfl⟩ := rho_ker p hp x hx h0 πO hP
  obtain ⟨ne, hne⟩ := E0_nrd he
  rw [nrd_smul_NG, ← hne, ← hπ] at hn
  have hπ0 : (πO : F) ≠ 0 := by exact_mod_cast piO_ne_zero p hp πO hP
  have h1 : ((πO * ne : OF) : F) = 1 := by
    push_cast
    have : (πO : F) * ((πO : F) * (ne : F) - 1) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hπ0
    · linear_combination h
  have : πO * ne = 1 := NumberField.RingOfIntegers.ext (by simpa using h1)
  exact piO_not_unit p hp πO hP (isUnit_of_mul_one _ _ this)

include hp hπ hP in
lemma det_rho_pi [Fact p.Prime] (x : D) (hx : x ∈ baseLattice) (hn : nrd x = pi) :
    (rho p x).det = 0 := by
  rw [det_rho p hp x hx πO (by rw [hπ, hn]), redP_pi p hp πO hP]

include hp hπ hP in

lemma right_factor [Fact p.Prime] (x y : D) (hx : x ∈ baseLattice) (hy : y ∈ baseLattice)
    (hnx : nrd x = pi) (hny : nrd y = pi) (hl : lineIdx (rho p x) = lineIdx (rho p y)) :
    ∃ e ∈ baseLattice, y = x * e := by
  have hadj := adj_mul_eq_zero (rho p x) (rho p y) (det_rho_pi p hp pi πO hπ hP x hx hnx)
    (det_rho_pi p hp pi πO hπ hP y hy hny) (rho_ne_zero p hp pi πO hπ hP x hx hnx)
    (rho_ne_zero p hp pi πO hπ hP y hy hny) hl
  have h0 : rho p (conjugate x * y) = 0 := by
    rw [rho_mul p hp _ _ (E0_conj hx) hy, rho_conj p hp]; exact hadj
  obtain ⟨e, he, hce⟩ := rho_ker p hp _ (E0_mul (E0_conj hx) hy) h0 πO hP
  refine ⟨e, he, ?_⟩
  have hpi0 : pi ≠ 0 := by rw [← hπ]; exact_mod_cast piO_ne_zero p hp πO hP
  have : pi • y = pi • (x * e) := by
    calc pi • y = (x * conjugate x) * y := by rw [mul_conj_NG, hnx, smul_mul_assoc, one_mul]
      _ = x * (conjugate x * y) := by rw [mul_assoc]
      _ = pi • (x * e) := by rw [hce, hπ, mul_smul_comm]
  exact smul_right_injective D hpi0 this

lemma unit_of_mul_one (e e' : D) (h : e * e' = 1) : e' * e = 1 := by
  have he0 : nrd e ≠ 0 := by
    intro h0
    have := congrArg nrd h
    rw [nrd_mul'', h0, zero_mul] at this
    simp [nrd] at this
  set u := (nrd e)⁻¹ • conjugate e
  have hue : u * e = 1 := by
    simp only [u, smul_mul_assoc, conj_mul_NG, smul_smul, inv_mul_cancel₀ he0, one_smul]
  have : e' = u := by
    calc e' = (u * e) * e' := by rw [hue, one_mul]
      _ = u := by rw [mul_assoc, h, mul_one]
  rw [this, hue]

include hp hπ hP in

lemma same_line [Fact p.Prime] (x y : D) (hx : x ∈ baseLattice) (hy : y ∈ baseLattice)
    (hnx : nrd x = pi) (hny : nrd y = pi) (hl : lineIdx (rho p x) = lineIdx (rho p y)) :
    y = x ∨ y = -x := by
  obtain ⟨e, he, rfl⟩ := right_factor p hp pi πO hπ hP x y hx hy hnx hny hl
  obtain ⟨e', he', hxe⟩ := right_factor p hp pi πO hπ hP (x * e) x hy hx hny hnx hl.symm
  have hpi0 : pi ≠ 0 := by rw [← hπ]; exact_mod_cast piO_ne_zero p hp πO hP
  have hx0 : x ≠ 0 := by intro h; rw [h] at hnx; simp [nrd] at hnx; exact hpi0 hnx.symm
  have hee : e * e' = 1 := by
    have : x * (e * e' - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← hxe, sub_self]
    exact sub_eq_zero.1 (mul_eq_zero_NG hx0 this)
  have hunit : orderUnit (levelOrder 0) ⟨e, e', hee, unit_of_mul_one e e' hee⟩ := by
    refine ⟨?_, ?_⟩
    · show e ∈ levelOrder 0; exact base_eq_level ▸ he
    · show e' ∈ levelOrder 0; exact base_eq_level ▸ he'
  obtain ⟨a, ha⟩ := (level_zero_units _).1 hunit
  simp only at ha
  have hn : nrd (x * e) = nrd x * nrd e := nrd_mul'' x e
  rw [hny, hnx, ha, nrd_scalar_NG] at hn
  have hsq : (algebraMap OF F (a : OF)) ^ 2 = 1 := by
    have : pi * ((algebraMap OF F (a : OF)) ^ 2 - 1) = 0 := by linear_combination -hn
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpi0
    · linear_combination h
  have hsq' : algebraMap OF F (a : OF) * algebraMap OF F (a : OF) = 1 := by rw [← sq]; exact hsq
  rcases mul_self_eq_one_iff.1 hsq' with h1 | h1
  · left; rw [ha, h1]; simp [scalar]
  · right; rw [ha, h1]; simp [scalar]

include hp hπ hP in
lemma piR (R : Place) (hR : R.asIdeal ≠ P p) : πO ∉ R.asIdeal := by
  intro hmem
  have hle : P p ≤ R.asIdeal := by rw [hP, Ideal.span_le]; simpa using hmem
  have hmax : (P p).IsMaximal := (P_prime p hp).isMaximal (P_ne_bot p hp)
  exact hR (hmax.eq_of_le R.isPrime.ne_top hle).symm

include hp hπ hP in

lemma exists_line [Fact p.Prime] (hpos : totallyPositive pi)
    (hcl : Nat.card (ClassSet (levelOrder 0)) = 1) (t : Option (ZMod p)) :
    ∃ x ∈ baseLattice, nrd x = pi ∧ lineIdx (rho p x) = t := by
  have hπ0 : πO ≠ 0 := piO_ne_zero p hp πO hP
  have hπF : (πO : F) ≠ 0 := by exact_mod_cast hπ0
  have hred : redP p hp πO = 0 := redP_pi p hp πO hP
  have kerP : ∀ z : OF, z ∈ P p ↔ redP p hp z = 0 := fun z => by rw [P_eq_ker p hp]; rfl
  obtain ⟨g0, hg0, hrg0⟩ := rho_surj p hp (Mt t)
  obtain ⟨N, hN⟩ := exists_trace_Mt t
  obtain ⟨f, hf, hrf⟩ := rho_surj p hp N
  obtain ⟨n0, hn0⟩ := E0_nrd hg0
  have hn0P : n0 ∈ P p := by
    rw [kerP, ← det_rho p hp g0 hg0 n0 hn0, hrg0, det_Mt]
  obtain ⟨w0, hw0⟩ := (mem_P_iff_dvd p πO hP n0).1 hn0P
  have key : ∃ g ∈ baseLattice, ∃ w : OF, rho p g = Mt t ∧ w ∉ P p ∧
      nrd g = (πO : F) * (w : F) := by
    by_cases hw0P : w0 ∈ P p
    · obtain ⟨t1, ht1⟩ := E0_trd (E0_mul hg0 hf)
      obtain ⟨nf, hnf⟩ := E0_nrd hf
      have hcf := E0_smul πO (E0_conj hf)
      refine ⟨g0 + (πO : F) • conjugate f, baseLattice.add_mem hg0 hcf, w0 + t1 + πO * nf, ?_, ?_, ?_⟩
      · rw [rho_add p hp _ _ hg0 hcf, rho_smul p hp πO _ (E0_conj hf), hred, zero_smul, add_zero, hrg0]
      · intro hmem
        rw [kerP] at hmem hw0P
        have h3 : redP p hp t1 = 1 := by
          rw [← trace_rho p hp _ (E0_mul hg0 hf) t1 ht1, rho_mul p hp _ _ hg0 hf, hrg0, hrf, hN]
        rw [map_add, map_add, map_mul, hw0P, h3, hred] at hmem
        simp at hmem
      · rw [nrd_add_NG, conj_smul_NG, conj_conj, mul_smul_comm, trd_smul_NG, nrd_smul_NG, nrd_conj,
          ← hn0, hw0, ← ht1, ← hnf]
        push_cast; ring
    · exact ⟨g0, hg0, w0, hrg0, hw0P, by rw [← hn0, hw0]; push_cast; ring⟩
  obtain ⟨g, hg, w, hrg, hwP, hng⟩ := key
  have hw0' : w ≠ 0 := by rintro rfl; exact hwP (P p).zero_mem
  have hloc := J_locPrin baseLattice E0_one (fun x hx y hy => E0_mul hx hy) (fun x hx => E0_conj hx)
    E0_order.1 (P p) πO w g hg hπ0 hw0' (piR p hp pi πO hπ hP) (by intro R hR; rw [hR]; exact hwP) hng
  rw [base_eq_level] at hloc
  obtain ⟨h, hJ⟩ := class_one_principal (levelOrder 0) (levelOrder_isOrder 0) hcl _ hloc
  rw [← base_eq_level] at hJ
  have memJ : ∀ y, y ∈ Jset baseLattice g πO ↔ ∃ e ∈ baseLattice, y = (h : D) * e := by
    intro y; rw [hJ]; constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
  have hJsub : ∀ y ∈ Jset baseLattice g πO, y ∈ baseLattice := by
    rintro y ⟨e, he, f, hf, rfl⟩; exact baseLattice.add_mem (E0_mul hg he) (E0_smul πO hf)
  have hhJ : (h : D) ∈ Jset baseLattice g πO := (memJ _).2 ⟨1, E0_one, (mul_one _).symm⟩
  have hhE : (h : D) ∈ baseLattice := hJsub _ hhJ
  obtain ⟨e3, he3, e4, he4, hh⟩ := hhJ
  obtain ⟨e1, he1, hge⟩ := (memJ g).1 ⟨1, E0_one, 0, baseLattice.zero_mem, by simp⟩
  obtain ⟨e2, he2, hpe⟩ := (memJ ((πO : F) • 1)).1 ⟨0, baseLattice.zero_mem, 1, E0_one, by simp⟩
  obtain ⟨nh, hnh⟩ := E0_nrd hhE
  have hrh : rho p h = Mt t * rho p e3 := by
    rw [hh, rho_add p hp _ _ (E0_mul hg he3) (E0_smul πO he4), rho_smul p hp πO _ he4, hred, zero_smul,
      add_zero, rho_mul p hp _ _ hg he3, hrg]
  have hnhP : nh ∈ P p := by
    rw [kerP, ← det_rho p hp h hhE nh hnh, hrh, Matrix.det_mul, det_Mt, zero_mul]
  obtain ⟨a, ha⟩ := (mem_P_iff_dvd p πO hP nh).1 hnhP
  obtain ⟨n1, hn1⟩ := E0_nrd he1
  obtain ⟨n2, hn2⟩ := E0_nrd he2
  have hw_eq : w = a * n1 := by
    have e := congrArg nrd hge
    rw [nrd_mul'', hng, ← hnh, ← hn1, ha] at e
    apply NumberField.RingOfIntegers.ext
    push_cast at e ⊢
    have : (πO : F) * ((w : F) - (a : F) * (n1 : F)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hπF
    · linear_combination h0
  have hπ_eq : πO = a * n2 := by
    have e := congrArg nrd hpe
    rw [nrd_mul'', nrd_smul_NG, ← hnh, ← hn2, ha] at e
    have hn1' : nrd (1 : D) = 1 := by simp [nrd]
    rw [hn1'] at e
    apply NumberField.RingOfIntegers.ext
    push_cast at e ⊢
    have : (πO : F) * ((πO : F) - (a : F) * (n2 : F)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hπF
    · linear_combination h0
  have haP : a ∉ P p := fun haP => hwP (hw_eq ▸ (P p).mul_mem_right n1 haP)
  have haU : IsUnit a := by
    have hmem : a * n2 ∈ P p := hπ_eq ▸ (hP ▸ Ideal.mem_span_singleton_self πO)
    rcases (P_prime p hp).mem_or_mem hmem with h1 | h1
    · exact absurd h1 haP
    · obtain ⟨k, hk⟩ := (mem_P_iff_dvd p πO hP n2).1 h1
      have h2 : πO * (a * k - 1) = 0 := by
        have : πO = a * (πO * k) := by rw [← hk]; exact hπ_eq
        linear_combination -this
      have := (mul_eq_zero.1 h2).resolve_left hπ0
      exact isUnit_of_mul_one a k (sub_eq_zero.1 this)
  have hh0 : (h : D) ≠ 0 := h.ne_zero
  have hatp : totallyPositive (a : F) := by
    have htp := nrd_tp_NG _ hh0
    rw [← hnh, ha] at htp
    push_cast at htp
    have hp1 : 0 < tauPlus (πO : F) := hπ ▸ hpos.1
    have hp2 : 0 < tauMinus (πO : F) := hπ ▸ hpos.2
    obtain ⟨h1, h2⟩ := htp
    rw [tauPlus_mul] at h1; rw [tauMinus_mul] at h2
    exact ⟨(mul_pos_iff_of_pos_left hp1).1 h1, (mul_pos_iff_of_pos_left hp2).1 h2⟩
  obtain ⟨δ, hδ⟩ := tp_unit_square a haU hatp
  have hdd : (((δ⁻¹ : OFˣ) : OF) : F) * ((δ : OF) : F) = 1 := by
    have : ((δ⁻¹ : OFˣ) : OF) * (δ : OF) = 1 := by simp
    exact_mod_cast congrArg (fun z : OF => (z : F)) this
  have hxE := E0_smul ((δ⁻¹ : OFˣ) : OF) hhE
  have hnx : nrd ((((δ⁻¹ : OFˣ) : OF) : F) • (h : D)) = pi := by
    rw [nrd_smul_NG, ← hnh, ha, hδ, ← hπ]; push_cast
    linear_combination (πO : F) * ((((δ⁻¹ : OFˣ) : OF) : F) * ((δ : OF) : F) + 1) * hdd
  refine ⟨_, hxE, hnx, ?_⟩
  have hred0 : redP p hp ((δ⁻¹ : OFˣ) : OF) ≠ 0 := ((δ⁻¹ : OFˣ).isUnit.map (redP p hp)).ne_zero
  have hne := rho_ne_zero p hp pi πO hπ hP _ hxE hnx
  rw [rho_smul p hp _ _ hhE] at hne ⊢
  rw [lineIdx_smul _ hred0, hrh]
  apply lineIdx_Mt_mul
  rw [← hrh]; intro h0; rw [h0, smul_zero] at hne; exact hne rfl

end main

theorem norm_generators_count_NG (p : ℕ) (hp : admissible p) (pi : F)
    (hpositive : totallyPositive pi) (hprincipal : principalIdeal pi = idealAsModule (P p))
    (hcl : Nat.card (ClassSet (levelOrder 0)) = 1) :
    Nat.card (SignClass pi) = p + 1 := by
  haveI : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨πO, hπ, hP⟩ := pi_gen p pi hprincipal
  let Φ : SignClass pi → Option (ZMod p) := Quot.lift (fun x => lineIdx (rho p x.val)) (by
    rintro x y (h | h)
    · show lineIdx (rho p x.val) = lineIdx (rho p y.val); rw [h]
    · show lineIdx (rho p x.val) = lineIdx (rho p y.val); rw [h, rho_neg p hp, lineIdx_neg])
  have hinj : Function.Injective Φ := by
    intro q1 q2
    induction q1 using Quot.ind with | mk x => ?_
    induction q2 using Quot.ind with | mk y => ?_
    intro hxy
    apply Quot.sound
    rcases same_line p hp pi πO hπ hP x.val y.val x.2.1 y.2.1 x.2.2 y.2.2 hxy with h | h
    · left; exact h.symm
    · right; rw [h, neg_neg]
  have hsurj : Function.Surjective Φ := by
    intro t
    obtain ⟨x, hx, hn, hl⟩ := exists_line p hp pi πO hπ hP hpositive hcl t
    exact ⟨Quot.mk _ ⟨x, hx, hn⟩, hl⟩
  rw [Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_option, ZMod.card]

end RamanujanLiftTower136.Tower.NG


