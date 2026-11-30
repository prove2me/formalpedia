-- Prove2me | Definitions.hex_d3.hex_4e.Def_IMCEPTAS_Iface
-- name    : IMCEPTAS_Iface
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:00:45.478888+00:00
-- url     : https://prove2.me/theorems/d34eb01c-402e-4bfe-adc3-58ccd9224d0c
-- title:
--   EPTAS for interval Max-Cut: the mathematical facts of the final assembly
-- statement:
--   The mathematical facts used by the final assembly of Theorem 1.1, all proved.
--
--   1. The rank representation computed from $J$ has the same graph as the original representation $I$ and is a ranking of it.
--   2. The parameter $b$ satisfies $9 \le b$, $2^b \le 2048q$ and $448q \le p\,2^b$; the least good shift $\theta$ is below $2M$ and good (Lemma 4.2); $0<\gamma<1$.
--   3. Rejection is decided by residues: $v$ is rejected iff $D_v < 4M$ and the residue of $l_v-\theta+2M$ modulo $D_v$ is $0$ or at least $D_v - L_v$.
--   4. The time estimate $\omega^{\Lambda}(\Lambda+1)^2(b+1)^2 \le 2^{C_0\varepsilon^{-2}\log^3(2/\varepsilon)}$ for an absolute constant $C_0$.
--   5. **Max-Cut** (Section 5.3): the set reconstructed from a best root entry has $\mathrm{cut}_G \ge (1-\varepsilon)\,\mathrm{mc}(G)$.
--   6. **Max-Bisection**: an eligible root entry exists, and the adjusted set $X$ has $|X| = \lfloor n/2 \rfloor$ and $\mathrm{cut}_G(X) \ge (1-\varepsilon)\,\mathrm{mb}(G)$.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_56.hex_62.Def_IMCEPTAS_MathA1
import Definitions.hex_bc.hex_da.Def_IMCEPTAS_MathB
import Definitions.hex_c3.hex_ff.Def_IMCEPTAS_MathC1
import Theorems.hex_28.hex_34.Thm_IntervalMaxCutEPTAS_Scheme_eq_3
import Theorems.hex_4c.hex_6a.Thm_IntervalMaxCutEPTAS_Scheme_lemma_4_4
import Theorems.hex_63.hex_14.Thm_IntervalMaxCutEPTAS_Scheme_lemma_5_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Classical

variable {n : ℕ}

theorem rk_props (J : Rep ℤ n) :
    Function.Injective (endsOf (rkL J) (rkR J)) ∧
    (∀ a, 1 ≤ endsOf (rkL J) (rkR J) a ∧ endsOf (rkL J) (rkR J) a ≤ 2 * n) ∧
    ∀ v, rkL J v < rkR J v := by
  exact rk_props_pf J

noncomputable def rhoJ (J : Rep ℤ n) : RankRep n :=
  ⟨rkL J, rkR J, (rk_props J).1, (rk_props J).2.1, (rk_props J).2.2⟩

theorem dpFacts (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (γ : ℝ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) : DPFacts S γ := by
  apply dpFacts_pf <;> assumption

theorem tableTotal_le (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    tableTotal S γ ≤ 8 * bigM n * omegaOf γ ^ bigLam S.b * (n + 1) := by
  apply tableTotal_le_pf <;> assumption

theorem consist_card (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (y : Fin n → ℕ) (ts : ℕ → ℕ) (h : Consist S γ y ts) :
    (chosenSet S y).card = ts 1 := by
  apply consist_card_pf <;> assumption

theorem consist_val (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (y : Fin n → ℕ) (ts : ℕ → ℕ) (h : Consist S γ y ts) :
    chosenSet S y ⊆ VC S 1 ∧ Allowed S γ (chosenSet S y) ∧ (chosenSet S y).card = ts 1 ∧
      (((cutCount (H S) (chosenSet S y) : ℕ) : ℤ) : WithBot ℤ) = F S γ 1 (fun _ => 0) (ts 1) := by
  apply consist_val_pf <;> assumption

end IntervalMaxCutEPTAS.Impl

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.MA

variable {n : ℕ}

theorem ma_rhoJ_ends (J : Rep ℤ n) : (rhoJ J).ends = ma_epos J := ma_endsOf_rk J

theorem rhoJ_ranking_pf {R : Type} [LinearOrder R] (I : Rep R n) (J : Rep ℤ n)
    (h : SameComparisons I J) : IsRankingOf I (rhoJ J) := by
  unfold IsRankingOf
  rw [ma_rhoJ_ends]
  exact ma_admissible_transfer I J h _ (ma_epos_admissible J)

theorem rhoJ_graph_pf {R : Type} [LinearOrder R] (I : Rep R n) (J : Rep ℤ n)
    (h : SameComparisons I J) : (rhoJ J).graph = I.graph := by
  have hadm := rhoJ_ranking_pf I J h
  have := ma_rankOf_graph I _ hadm
  rw [← this]
  congr 1

theorem ma_bOf_ex (p q : ℕ) (hp : 0 < p) : ∃ b, 448 * q ≤ p * 2 ^ b :=
  ⟨448 * q, le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ hp)⟩

theorem bOf_props_pf (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    9 ≤ bOf p q ∧ 2 ^ bOf p q ≤ 2048 * q ∧ 448 * q ≤ p * 2 ^ bOf p q := by
  classical
  have hex := ma_bOf_ex p q hp
  have hb : bOf p q = Nat.find hex := by unfold bOf; rw [dif_pos hex]
  have hspec : 448 * q ≤ p * 2 ^ bOf p q := hb ▸ Nat.find_spec hex
  have hmin : ∀ c < bOf p q, ¬ 448 * q ≤ p * 2 ^ c := fun c hc => by rw [hb] at hc; exact Nat.find_min hex hc
  have h9 : 9 ≤ bOf p q := by
    by_contra hc
    have h8 : 2 ^ bOf p q ≤ 256 :=
      calc 2 ^ bOf p q ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 256 := by norm_num
    have : p * 2 ^ bOf p q ≤ p * 256 := Nat.mul_le_mul_left _ h8
    omega
  refine ⟨h9, ?_, hspec⟩
  have := hmin (bOf p q - 1) (by omega)
  have e : 2 ^ bOf p q = 2 * 2 ^ (bOf p q - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e]
  have : 2 ^ (bOf p q - 1) ≤ p * 2 ^ (bOf p q - 1) := Nat.le_mul_of_pos_left _ hp
  omega

theorem ma_bOf_upper (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    p * 2 ^ bOf p q < 896 * q := by
  classical
  have hex := ma_bOf_ex p q hp
  have hb : bOf p q = Nat.find hex := by unfold bOf; rw [dif_pos hex]
  have h9 := (bOf_props_pf p q hp hpq).1
  have := hb ▸ Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  have e : 2 ^ bOf p q = 2 * 2 ^ (bOf p q - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e, show p * (2 * 2 ^ (bOf p q - 1)) = 2 * (p * 2 ^ (bOf p q - 1)) by ring]; omega

theorem gam_pos_pf (p q : ℕ) (hp : 0 < p) (hpq : p < q) : 0 < gam p q ∧ gam p q < 1 := by
  unfold gam
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hq0 : (0 : ℝ) < q := by linarith
  have : (p : ℝ) / q < 1 := (div_lt_one hq0).2 hq'
  constructor
  · positivity
  · linarith [div_pos hp' hq0]

theorem timeF_pos_pf (c : ℕ) (ε : ℝ) : 0 < timeF c ε := by
  unfold timeF; positivity

theorem timeF_mul_pf (a c : ℕ) (ε : ℝ) : timeF a ε * timeF c ε = timeF (a + c) ε := by
  unfold timeF
  rw [← Real.rpow_add (by norm_num)]
  congr 1; push_cast; ring

theorem ma_logb_ge_one (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : 1 ≤ Real.logb 2 (2 / ε) := by
  have : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ h0]; linarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (2 / ε) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) this

theorem timeF_two_pow_pf (c : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    (2 : ℝ) ^ c ≤ timeF c ε := by
  unfold timeF
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hL := ma_logb_ge_one ε h0 h1
  have he : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ (one_le_inv₀ h0 |>.2 h1.le)
  have hL3 : 1 ≤ Real.logb 2 (2 / ε) ^ 3 := one_le_pow₀ hL
  have hc : (0 : ℝ) ≤ c := by positivity
  calc (c : ℝ) = c * 1 * 1 := by ring
    _ ≤ c * ε⁻¹ ^ 2 * Real.logb 2 (2 / ε) ^ 3 := by gcongr

theorem ma_logb_two_pow (k : ℕ) (x : ℝ) (hx : 0 < x) :
    Real.logb 2 ((2 : ℝ) ^ k * x) = k + Real.logb 2 x := by
  rw [Real.logb_mul (by positivity) hx.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one]

theorem ma_bigLam_le (b : ℕ) : bigLam b ≤ 18 * (b + 1) ^ 2 * (2 ^ b) ^ 2 := by
  unfold bigLam
  have h1 : 2 ^ (b + 1) + 1 ≤ 3 * 2 ^ b := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [pow_succ]; omega
  calc 2 * b * (b + 1) * (2 ^ (b + 1) + 1) ^ 2 ≤ 2 * (b + 1) * (b + 1) * (3 * 2 ^ b) ^ 2 := by
        gcongr; omega
    _ = 18 * (b + 1) ^ 2 * (2 ^ b) ^ 2 := by ring

theorem ma_b_le_bigLam (b : ℕ) : b ≤ bigLam b := by
  unfold bigLam
  have : 1 ≤ (b + 1) * (2 ^ (b + 1) + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc b = b * 1 := by ring
    _ ≤ b * ((b + 1) * (2 ^ (b + 1) + 1) ^ 2) := Nat.mul_le_mul_left _ this
    _ ≤ 2 * b * (b + 1) * (2 ^ (b + 1) + 1) ^ 2 := by nlinarith

theorem time_aux_pf : ∃ C₀ : ℕ, ∀ p q : ℕ, 0 < p → p < q →
    ((omegaOf (gam p q) ^ bigLam (bOf p q) * (bigLam (bOf p q) + 1) ^ 2 * (bOf p q + 1) ^ 2 : ℕ) : ℝ)
      ≤ timeF C₀ ((p : ℝ) / q) := by
  refine ⟨17485332480, fun p q hp hpq => ?_⟩
  set b := bOf p q with hbdef
  set Λ := bigLam b with hΛ
  set ω := omegaOf (gam p q) with hω
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hq0 : (0 : ℝ) < q := by linarith
  set ε : ℝ := (p : ℝ) / q with hε
  have hε0 : 0 < ε := div_pos hp' hq0
  have hε1 : ε < 1 := (div_lt_one hq0).2 hq'
  set L := Real.logb 2 (2 / ε) with hL
  have hL1 : 1 ≤ L := ma_logb_ge_one ε hε0 hε1
  have h2e : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith

  have hω2 : 2 ≤ ω := by rw [hω]; unfold omegaOf; omega
  have hnat : ω ^ Λ * (Λ + 1) ^ 2 * (b + 1) ^ 2 ≤ ω ^ Λ * 2 ^ (4 * Λ) := by
    have h1 : Λ + 1 ≤ 2 ^ Λ := Nat.lt_two_pow_self
    have h2 : b + 1 ≤ 2 ^ Λ :=
      (Nat.lt_two_pow_self (n := b)).trans_le (Nat.pow_le_pow_right (by norm_num) (ma_b_le_bigLam b))
    calc ω ^ Λ * (Λ + 1) ^ 2 * (b + 1) ^ 2 ≤ ω ^ Λ * (2 ^ Λ) ^ 2 * (2 ^ Λ) ^ 2 := by gcongr
      _ = ω ^ Λ * 2 ^ (4 * Λ) := by rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
  have hreal : ((ω ^ Λ * (Λ + 1) ^ 2 * (b + 1) ^ 2 : ℕ) : ℝ) ≤ (ω : ℝ) ^ Λ * (2 : ℝ) ^ (4 * Λ) := by
    exact_mod_cast hnat
  refine hreal.trans ?_

  have hωpos : (0 : ℝ) < ω := by exact_mod_cast (show 0 < ω by omega)
  have hpow : (ω : ℝ) ^ Λ * (2 : ℝ) ^ (4 * Λ) =
      (2 : ℝ) ^ ((Λ : ℝ) * (Real.logb 2 ω + 4)) := by
    have e1 : (ω : ℝ) = (2 : ℝ) ^ (Real.logb 2 ω) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hωpos).symm
    rw [e1, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast 2 (4 * Λ),
      ← Real.rpow_add (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
    congr 1; push_cast; ring
  rw [hpow]
  unfold timeF
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)

  have hωle : (ω : ℝ) ≤ (2 : ℝ) ^ 5 * (2 / ε) := by
    have hf : (⌊(2 : ℝ) / gam p q⌋₊ : ℝ) ≤ 2 / gam p q :=
      Nat.floor_le (by unfold gam; positivity)
    have hg : (2 : ℝ) / gam p q = 32 / ε := by
      unfold gam; rw [← hε]; field_simp; ring
    have : (ω : ℝ) = (⌊(2 : ℝ) / gam p q⌋₊ : ℝ) + 2 := by
      rw [hω]; unfold omegaOf; push_cast; ring
    rw [this]
    have : (32 : ℝ) / ε = 16 * (2 / ε) := by ring
    nlinarith
  have hlogω : Real.logb 2 ω ≤ 5 + L := by
    calc Real.logb 2 ω ≤ Real.logb 2 ((2 : ℝ) ^ 5 * (2 / ε)) :=
          Real.logb_le_logb_of_le (by norm_num) hωpos hωle
      _ = 5 + L := by rw [ma_logb_two_pow 5 _ (by positivity), hL]; norm_num
  have hlogω0 : 0 ≤ Real.logb 2 ω := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ ω by omega))
  have hbup : (2 : ℝ) ^ b ≤ 896 * ε⁻¹ := by
    have h := ma_bOf_upper p q hp hpq
    rw [← hbdef] at h
    have h' : (p : ℝ) * 2 ^ b ≤ 896 * q := by exact_mod_cast h.le
    rw [hε, inv_div, mul_div_assoc', le_div_iff₀ hp']
    linarith
  have hb9 : (b : ℝ) ≤ 9 + L := by
    have h1 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ 9 * (2 / ε) := by
      have : (896 : ℝ) * ε⁻¹ ≤ 2 ^ 9 * (2 / ε) := by
        rw [div_eq_mul_inv]; have := inv_pos.2 hε0; nlinarith
      linarith
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), ma_logb_two_pow 9 _ (by positivity)] at h2
    push_cast at h2; linarith
  have hΛr : (Λ : ℝ) ≤ 18 * (11 * L) ^ 2 * (896 * ε⁻¹) ^ 2 := by
    have h := ma_bigLam_le b
    rw [← hΛ] at h
    have h' : (Λ : ℝ) ≤ 18 * ((b : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ b) ^ 2 := by exact_mod_cast h
    have hb1 : (b : ℝ) + 1 ≤ 11 * L := by linarith
    have hb0 : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
    have h2b : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
    calc (Λ : ℝ) ≤ 18 * ((b : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ b) ^ 2 := h'
      _ ≤ 18 * (11 * L) ^ 2 * (896 * ε⁻¹) ^ 2 := by gcongr
  have hΛ0 : (0 : ℝ) ≤ Λ := by positivity
  calc (Λ : ℝ) * (Real.logb 2 ω + 4) ≤ (18 * (11 * L) ^ 2 * (896 * ε⁻¹) ^ 2) * (10 * L) := by
        apply mul_le_mul hΛr (by linarith) (by linarith) (by positivity)
    _ = ((17485332480 : ℕ) : ℝ) * ε⁻¹ ^ 2 * L ^ 3 := by push_cast; ring

theorem theta_props_pf (ρ : RankRep n) (b : ℕ) (hb : 4 ≤ b) :
    thetaOf ρ b < 2 * bigM n ∧ GoodShift ⟨ρ, b, thetaOf ρ b⟩ := by
  classical
  have hex := ma_lemma_4_2_core ρ b
  unfold thetaOf
  rw [dif_pos hex]
  exact Nat.find_spec hex

theorem rejected_iff_pf (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (v : Fin n) :
    Rejected S v ↔ homeLen S v < 4 * bigM n ∧
      (((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) = 0 ∨
        (homeLen S v : ℤ) ≤ ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) + rankLen S v) :=
  ma_rejected_iff_core S hθ v

end IntervalMaxCutEPTAS.Impl
end

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Classical

variable {n : ℕ}

theorem rhoJ_ranking {R : Type} [LinearOrder R] (I : Rep R n) (J : Rep ℤ n)
    (h : SameComparisons I J) : IsRankingOf I (rhoJ J) := by
  apply rhoJ_ranking_pf <;> assumption

theorem rhoJ_graph {R : Type} [LinearOrder R] (I : Rep R n) (J : Rep ℤ n)
    (h : SameComparisons I J) : (rhoJ J).graph = I.graph := by
  apply rhoJ_graph_pf <;> assumption

theorem bOf_props (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    9 ≤ bOf p q ∧ 2 ^ bOf p q ≤ 2048 * q ∧ 448 * q ≤ p * 2 ^ bOf p q := by
  apply bOf_props_pf <;> assumption

theorem theta_props (ρ : RankRep n) (b : ℕ) (hb : 4 ≤ b) :
    thetaOf ρ b < 2 * bigM n ∧ GoodShift ⟨ρ, b, thetaOf ρ b⟩ := by
  apply theta_props_pf <;> assumption

theorem gam_pos (p q : ℕ) (hp : 0 < p) (hpq : p < q) : 0 < gam p q ∧ gam p q < 1 := by
  apply gam_pos_pf <;> assumption

theorem rejected_iff (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (v : Fin n) :
    Rejected S v ↔ homeLen S v < 4 * bigM n ∧
      (((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) = 0 ∨
        (homeLen S v : ℤ) ≤ ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) + rankLen S v) := by
  apply rejected_iff_pf <;> assumption

theorem time_aux : ∃ C₀ : ℕ, ∀ p q : ℕ, 0 < p → p < q →
    ((omegaOf (gam p q) ^ bigLam (bOf p q) * (bigLam (bOf p q) + 1) ^ 2 * (bOf p q + 1) ^ 2 : ℕ) : ℝ)
      ≤ timeF C₀ ((p : ℝ) / q) := by
  exact time_aux_pf

theorem timeF_mul (a c : ℕ) (ε : ℝ) : timeF a ε * timeF c ε = timeF (a + c) ε := by
  apply timeF_mul_pf <;> assumption

theorem timeF_two_pow (c : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : (2 : ℝ) ^ c ≤ timeF c ε := by
  apply timeF_two_pow_pf <;> assumption

theorem timeF_pos (c : ℕ) (ε : ℝ) : 0 < timeF c ε := by
  apply timeF_pos_pf <;> assumption

end IntervalMaxCutEPTAS.Impl

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Classical

section General
variable {V : Type} [Fintype V] [DecidableEq V]

theorem mc2_cut_mono (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : H ≤ G) (T : Finset V) : cutCount H T ≤ cutCount G T := by
  unfold cutCount
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

theorem mc2_cut_le_add (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : H ≤ G) (T : Finset V) :
    cutCount G T ≤ cutCount H T + (G.edgeFinset \ H.edgeFinset).card := by
  unfold cutCount
  set A := (T ×ˢ Tᶜ).filter (fun p => G.Adj p.1 p.2)
  have hA : A = A.filter (fun p => H.Adj p.1 p.2) ∪ A.filter (fun p => ¬ H.Adj p.1 p.2) :=
    (Finset.filter_union_filter_not_eq _ _).symm
  rw [hA]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · apply Finset.card_le_card
    intro x hx
    simp only [A, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  · refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
    · intro x hx
      simp only [A, Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      exact ⟨hx.1.2, hx.2⟩
    · intro x hx x' hx' he
      simp only [A, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl, Set.mem_setOf_eq] at hx hx'
      simp only [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact hx'.1.1.2 (h1 ▸ hx.1.1.1)

theorem mc2_cut_congr (G : SimpleGraph V) [DecidableRel G.Adj] (R : V → Prop)
    (hR : ∀ u w, G.Adj u w → R u ∧ R w) (X Y : Finset V)
    (h : ∀ u, R u → (u ∈ X ↔ u ∈ Y)) : cutCount G X = cutCount G Y := by
  unfold cutCount
  congr 1
  ext ⟨u, w⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
  constructor
  · rintro ⟨⟨hu, hw⟩, ha⟩
    have := hR u w ha
    exact ⟨⟨(h u this.1).1 hu, fun hw' => hw ((h w this.2).2 hw')⟩, ha⟩
  · rintro ⟨⟨hu, hw⟩, ha⟩
    have := hR u w ha
    exact ⟨⟨(h u this.1).2 hu, fun hw' => hw ((h w this.2).1 hw')⟩, ha⟩

theorem mc2_card_adj_filter (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    ((D ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2)).card =
      ∑ u ∈ D, G.degree u := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]

theorem mc2_cut_moved (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    cutCount G Y ≤ cutCount G X + ∑ u ∈ Y \ X, G.degree u + ∑ u ∈ X \ Y, G.degree u := by
  unfold cutCount
  set P1 := ((Y \ X) ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2)
  set P2 := ((Finset.univ : Finset V) ×ˢ (X \ Y)).filter (fun p => G.Adj p.1 p.2)
  have hsub : (Y ×ˢ Yᶜ).filter (fun p => G.Adj p.1 p.2) ⊆
      ((X ×ˢ Xᶜ).filter (fun p => G.Adj p.1 p.2) ∪ P1) ∪ P2 := by
    rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
      Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
    by_cases hu : u ∈ X
    · by_cases hw : w ∈ X
      · right; exact ⟨⟨hw, hp.1.2⟩, hp.2⟩
      · left; left; exact ⟨⟨hu, hw⟩, hp.2⟩
    · left; right; exact ⟨⟨hp.1.1, hu⟩, hp.2⟩
  have h2 : P2.card ≤ ∑ u ∈ X \ Y, G.degree u := by
    rw [← mc2_card_adj_filter]
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro x hx
      simp only [P2, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq, Prod.fst_swap,
        Prod.snd_swap, Finset.mem_univ, and_true]
      exact ⟨hx.1.2, hx.2.symm⟩
    · intro x _ x' _ he
      exact Prod.swap_injective he
  have h1 : P1.card = ∑ u ∈ Y \ X, G.degree u := mc2_card_adj_filter G _
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ ((X ×ˢ Xᶜ).filter (fun p => G.Adj p.1 p.2)).card + P1.card + P2.card := by
        have := Finset.card_union_le ((X ×ˢ Xᶜ).filter (fun p => G.Adj p.1 p.2)) P1
        omega
    _ ≤ _ := by omega

theorem mc2_sum_small (Cl Dm : Finset V) (f : V → ℕ) (hsub : Dm ⊆ Cl)
    (h : ∀ u ∈ Dm, ∀ w ∈ Cl \ Dm, f u ≤ f w) :
    (∑ u ∈ Dm, f u) * Cl.card ≤ Dm.card * ∑ u ∈ Cl, f u := by
  have key : (Cl \ Dm).card * ∑ u ∈ Dm, f u ≤ Dm.card * ∑ w ∈ Cl \ Dm, f w := by
    calc (Cl \ Dm).card * ∑ u ∈ Dm, f u = ∑ w ∈ Cl \ Dm, ∑ u ∈ Dm, f u := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ Cl \ Dm, ∑ u ∈ Dm, f w :=
          Finset.sum_le_sum (fun w hw => Finset.sum_le_sum (fun u hu => h u hu w hw))
      _ = ∑ w ∈ Cl \ Dm, Dm.card * f w := by simp [Finset.sum_const]
      _ = Dm.card * ∑ w ∈ Cl \ Dm, f w := by rw [Finset.mul_sum]
  have hc : Cl.card = (Cl \ Dm).card + Dm.card := (Finset.card_sdiff_add_card_eq_card hsub).symm
  have hs : ∑ u ∈ Cl, f u = ∑ u ∈ Cl \ Dm, f u + ∑ u ∈ Dm, f u := (Finset.sum_sdiff hsub).symm
  rw [hc, hs]; nlinarith [key]

theorem mc2_sum_deg_le (G : SimpleGraph V) [DecidableRel G.Adj] (Cl : Finset V) :
    ∑ u ∈ Cl, G.degree u ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end General

variable {n : ℕ}

theorem mc2_descend_ge (a b : ℤ) : ∀ (fuel C : ℕ), C ≤ descend n a b fuel C := by
  intro fuel
  induction fuel with
  | zero => intro C; simp [descend]
  | succ f ih =>
    intro C
    simp only [descend]
    split_ifs
    · exact le_trans (by omega) (ih (2 * C))
    · exact le_trans (by omega) (ih (2 * C + 1))
    · exact le_rfl

theorem mc2_anchor_pos (S : Setup n) (v : Fin n) : 1 ≤ anchor S v := by
  unfold anchor
  refine le_trans ?_ (mc2_descend_ge _ _ _ _)
  unfold home
  have := Nat.one_le_two_pow (n := Nat.log 2 (4 * bigM n) - Nat.log 2 (homeLen S v))
  omega

theorem mc2_inSubtree_one (C : ℕ) (h : 1 ≤ C) : InSubtree 1 C := by
  refine ⟨Nat.log 2 C, ?_⟩
  have h1 := Nat.pow_log_le_self 2 (show C ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) C
  rw [pow_succ] at h2
  have hp : 0 < 2 ^ Nat.log 2 C := by positivity
  have e1 : 1 ≤ C / 2 ^ Nat.log 2 C := (Nat.one_le_div_iff hp).2 h1
  have e2 : C / 2 ^ Nat.log 2 C < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by linarith)
  omega

theorem mc2_mem_VC1 (S : Setup n) (v : Fin n) : v ∈ VC S 1 ↔ ¬ Rejected S v := by
  simp only [VC, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, mc2_inSubtree_one _ (mc2_anchor_pos S v)⟩⟩

theorem mc2_H_adj (S : Setup n) (u w : Fin n) (h : (H S).Adj u w) :
    ¬ Rejected S u ∧ ¬ Rejected S w := ⟨h.2.1, h.2.2.1⟩

theorem mc2_mem_Z (S : Setup n) (v : Fin n) : v ∈ Z S ↔ Rejected S v := by
  simp [Z]

theorem mc2_val1_ge (S : Setup n) (T : Finset (Fin n)) (hT : T ⊆ VC S 1) :
    (cutCount (H S) T : ℤ) ≤ val S 1 T (fun _ => 0) := by
  unfold val
  have h1 : cutCount (H S) T ≤
      ((T ×ˢ (VC S 1 \ T)).filter (fun p => (H S).Adj p.1 p.2)).card := by
    unfold cutCount
    apply Finset.card_le_card
    rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_sdiff] at hp ⊢
    exact ⟨⟨hp.1.1, (mc2_mem_VC1 S w).2 (mc2_H_adj S u w hp.2).2, hp.1.2⟩, hp.2⟩
  have h2 : (0 : ℤ) ≤ ∑ g ∈ recent S 1, ∑ v ∈ (VC S 1).filter (fun v => (H S).Adj v g),
      (if v ∈ T then (gsize S g : ℤ) - ((0 : ℕ) : ℤ) else ((0 : ℕ) : ℤ)) := by
    apply Finset.sum_nonneg; intro g _
    apply Finset.sum_nonneg; intro v _
    split_ifs <;> simp
  have h1' : (cutCount (H S) T : ℤ) ≤
      (((T ×ˢ (VC S 1 \ T)).filter (fun p => (H S).Adj p.1 p.2)).card : ℤ) := by exact_mod_cast h1
  linarith

theorem mc2_F_ge (S : Setup n) (γ : ℝ) (T : Finset (Fin n)) (hT : T ⊆ VC S 1)
    (hA : Allowed S γ T) :
    ((cutCount (H S) T : ℤ) : WithBot ℤ) ≤ F S γ 1 (fun _ => 0) T.card := by
  unfold F
  have hmem : val S 1 T (fun _ => 0) ∈
      ((Finset.univ.powerset.filter (fun S' => S' ⊆ VC S 1 ∧ Allowed S γ S' ∧
        S'.card = T.card)).image (fun S' => val S 1 S' (fun _ => 0))) := by
    apply Finset.mem_image_of_mem
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hT, hA, rfl⟩
  exact (WithBot.coe_le_coe.2 (mc2_val1_ge S T hT)).trans (Finset.le_max hmem)

theorem mc2_cut_sdiffZ (S : Setup n) (X : Finset (Fin n)) :
    cutCount (H S) (X \ Z S) = cutCount (H S) X := by
  refine mc2_cut_congr (H S) (fun v => ¬ Rejected S v) (mc2_H_adj S) _ _ ?_
  intro u hu
  simp only [Finset.mem_sdiff, mc2_mem_Z]
  tauto

theorem mc2_F_ne_bot (S : Setup n) (γ : ℝ) (T : Finset (Fin n)) (hT : T ⊆ VC S 1)
    (hA : Allowed S γ T) : F S γ 1 (fun _ => 0) T.card ≠ ⊥ :=
  ne_bot_of_le_ne_bot WithBot.coe_ne_bot (mc2_F_ge S γ T hT hA)

theorem mc2_edges_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : n < 2) :
    G.edgeFinset.card = 0 := by
  have := G.card_edgeFinset_le_card_choose_two
  simp only [Fintype.card_fin] at this
  rw [Nat.choose_eq_zero_of_lt hn] at this
  omega

theorem mc2_m_le_mb (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ 2 * mb G := by
  by_cases hn : 2 ≤ n
  · exact (eq_3 G).2 (by simpa using hn)
  · rw [mc2_edges_zero G (by omega)]; omega

theorem mc2_elig (S : Setup n) (p q : ℕ) (hq : 0 < q) (S2 S0 : Finset (Fin n))
    (h0 : S0.card = n / 2) (hd : |(S2.card : ℝ) - S0.card| ≤ gam p q * n) :
    Eligible S p q (S2 \ Z S).card := by
  refine ⟨(S2 ∩ Z S).card, Finset.card_le_card Finset.inter_subset_right, ?_⟩
  have hc := Finset.card_sdiff_add_card_inter S2 (Z S)
  set x : ℤ := ((S2 \ Z S).card : ℤ) + ((S2 ∩ Z S).card : ℕ) - ((n / 2 : ℕ) : ℤ) with hx
  have hxr : (x : ℝ) = (S2.card : ℝ) - S0.card := by
    rw [hx, ← h0]; push_cast
    have : ((S2 \ Z S).card : ℝ) + ((S2 ∩ Z S).card : ℝ) = S2.card := by exact_mod_cast hc
    linarith
  have hab : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have key : (16 : ℝ) * q * (x.natAbs : ℕ) ≤ p * n := by
    rw [hab, hxr]
    have : gam p q * n * (16 * q) = p * n := by unfold gam; field_simp
    nlinarith [abs_nonneg ((S2.card : ℝ) - S0.card)]
  exact_mod_cast key

theorem mc2_card_firstRej (S : Setup n) (z : ℕ) (hz : z ≤ (Z S).card) :
    (firstRej S z).card = z := by
  set Zs := Z S
  let r : Fin n → ℕ := fun v => (Zs.filter (fun u => u < v)).card
  have hmono : ∀ v ∈ Zs, ∀ w ∈ Zs, v < w → r v < r w := by
    intro v hv w hw hvw
    apply Finset.card_lt_card
    refine ⟨fun u hu => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans hu.2 hvw⟩
    · have : v ∈ Zs.filter (fun u => u < w) := by simp [hv, hvw]
      have := h this
      simp at this
  have hinj : Set.InjOn r Zs := by
    intro v hv w hw he
    rcases lt_trichotomy v w with h | h | h
    · exact absurd he (ne_of_lt (hmono v hv w hw h))
    · exact h
    · exact absurd he (ne_of_gt (hmono w hw v hv h))
  have hlt : ∀ v ∈ Zs, r v < Zs.card := by
    intro v hv
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hv
    simp at this
  have himg : Zs.image r = Finset.range Zs.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact Finset.mem_range.2 (hlt v hv)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hF : firstRej S z = Zs.filter (fun v => r v < z) := rfl
  rw [hF, ← Finset.card_image_of_injOn (hinj.mono (fun v hv => (Finset.mem_filter.1 hv).1))]
  have : (Zs.filter (fun v => r v < z)).image r = Finset.range z := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨v, ⟨_, hvz⟩, rfl⟩; exact hvz
    · intro hxz
      have hx : x ∈ Zs.image r := by rw [himg, Finset.mem_range]; omega
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨v, ⟨hv, hxz⟩, rfl⟩
  rw [this, Finset.card_range]

theorem mc2_zstar_dist (k t c z : ℕ) (hz : z ≤ c) :
    Int.natAbs ((t : ℤ) + (min (k - t) c : ℕ) - k) ≤ Int.natAbs ((t : ℤ) + z - k) := by
  omega

theorem final_cut_pf (S : Setup n) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hb : S.b = bOf p q) (hθ : S.θ < 2 * bigM n) (hgood : GoodShift S)
    (y : Fin n → ℕ) (ts : ℕ → ℕ) (hcons : Consist S (gam p q) y ts)
    (hmax : ∀ t' ≤ W S 1, F S (gam p q) 1 (fun _ => 0) t' ≤ F S (gam p q) 1 (fun _ => 0) (ts 1)) :
    (1 - (p : ℝ) / q) * (mc S.ρ.graph : ℝ) ≤ (cutCount S.ρ.graph (chosenSet S y) : ℝ) := by
  obtain ⟨hb9, -, h448⟩ := bOf_props p q hp hpq
  have hb4 : 4 ≤ S.b := by omega
  obtain ⟨hγ0, hγ1⟩ := gam_pos p q hp hpq
  obtain ⟨hHG, hdel⟩ := lemma_4_4 S hb4 hθ hgood
  obtain ⟨-, -, -, hval⟩ := consist_val S hb4 hθ _ hγ0 hγ1 y ts hcons
  obtain ⟨Sst, -, hSst⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin n)))
    Finset.univ_nonempty (cutCount S.ρ.graph)
  obtain ⟨S2, -, hA2, -, hcut2⟩ := lemma_5_1 S hb4 hθ (gam p q) hγ0 hγ1 Sst
  have hT : S2 \ Z S ⊆ VC S 1 := by
    intro v hv
    rw [mc2_mem_VC1]; rw [Finset.mem_sdiff, mc2_mem_Z] at hv; exact hv.2
  have hFT := mc2_F_ge S (gam p q) _ hT hA2
  have hTW : (S2 \ Z S).card ≤ W S 1 := Finset.card_le_card hT
  have h3 : cutCount (H S) S2 ≤ cutCount (H S) (chosenSet S y) := by
    have := hFT.trans ((hmax _ hTW).trans hval.symm.le)
    rw [mc2_cut_sdiffZ] at this
    exact_mod_cast WithBot.coe_le_coe.1 this
  have h1 := mc2_cut_le_add S.ρ.graph (H S) hHG Sst
  have h4 := mc2_cut_mono S.ρ.graph (H S) hHG (chosenSet S y)
  have h5 : (H S).edgeFinset.card ≤ S.ρ.graph.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.2 hHG)
  have h8 := (eq_3 S.ρ.graph).1
  have hmc : mc S.ρ.graph = cutCount S.ρ.graph Sst := hSst

  set m := S.ρ.graph.edgeFinset.card
  set D := (S.ρ.graph.edgeFinset \ (H S).edgeFinset).card
  set eH := (H S).edgeFinset.card
  have r1 : (mc S.ρ.graph : ℝ) ≤ cutCount (H S) Sst + D := by
    rw [hmc]; exact_mod_cast h1
  have r3 : (cutCount (H S) S2 : ℝ) ≤ cutCount (H S) (chosenSet S y) := by exact_mod_cast h3
  have r4 : (cutCount (H S) (chosenSet S y) : ℝ) ≤ cutCount S.ρ.graph (chosenSet S y) := by
    exact_mod_cast h4
  have r5 : (eH : ℝ) ≤ m := by exact_mod_cast h5
  have r6 : ((2 ^ S.b * D : ℕ) : ℝ) ≤ ((28 * m : ℕ) : ℝ) := by exact_mod_cast hdel
  have r7 : ((448 * q : ℕ) : ℝ) ≤ ((p * 2 ^ S.b : ℕ) : ℝ) := by rw [hb]; exact_mod_cast h448
  have r8 : (m : ℝ) ≤ 2 * mc S.ρ.graph := by exact_mod_cast h8
  push_cast at r6 r7
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpr : (0 : ℝ) ≤ p := by positivity
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have hpow : (0 : ℝ) < 2 ^ S.b := by positivity
  have hD : 16 * (q : ℝ) * D ≤ m * p := by nlinarith
  have hγq : 2 * gam p q * q = p / 8 := by unfold gam; field_simp; ring
  have hc : (mc S.ρ.graph : ℝ) - D - 2 * gam p q * eH ≤ cutCount S.ρ.graph (chosenSet S y) := by
    linarith
  have key : (q : ℝ) * mc S.ρ.graph - q * D - (p / 8) * eH ≤
      q * cutCount S.ρ.graph (chosenSet S y) := by
    have := mul_le_mul_of_nonneg_left hc hq.le
    rw [← hγq]; nlinarith
  have e1 : (p / 8 : ℝ) * eH ≤ (p / 8) * m := mul_le_mul_of_nonneg_left r5 (by positivity)
  have e2 : (p : ℝ) * m ≤ p * (2 * mc S.ρ.graph) := mul_le_mul_of_nonneg_left r8 hpr
  have : (1 - (p : ℝ) / q) * mc S.ρ.graph = (q * mc S.ρ.graph - p * mc S.ρ.graph) / q := by
    field_simp
  rw [this, div_le_iff₀ hq]
  nlinarith

theorem bis_exists_pf (S : Setup n) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) :
    ∃ t ≤ W S 1, Eligible S p q t ∧ F S (gam p q) 1 (fun _ => 0) t ≠ ⊥ := by
  obtain ⟨hγ0, hγ1⟩ := gam_pos p q hp hpq
  obtain ⟨S0, -, hS0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := n / 2) (by simp; omega)
  obtain ⟨S2, -, hA2, hd2, -⟩ := lemma_5_1 S hb hθ (gam p q) hγ0 hγ1 S0
  have hT : S2 \ Z S ⊆ VC S 1 := by
    intro v hv
    rw [mc2_mem_VC1]; rw [Finset.mem_sdiff, mc2_mem_Z] at hv; exact hv.2
  exact ⟨_, Finset.card_le_card hT, mc2_elig S p q (by omega) S2 S0 hS0 hd2,
    mc2_F_ne_bot S _ _ hT hA2⟩

theorem mc2_adjust (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S1 X : Finset (Fin n))
    (hX : Adjusted G S1 X) (p q : ℕ)
    (hd : 16 * q * Int.natAbs ((S1.card : ℤ) - (n / 2 : ℕ)) ≤ p * n) :
    4 * q * (∑ u ∈ S1 \ X, G.degree u + ∑ u ∈ X \ S1, G.degree u) ≤ p * G.edgeFinset.card := by
  set d := Int.natAbs ((S1.card : ℤ) - (n / 2 : ℕ)) with hddef
  set sm := ∑ u ∈ S1 \ X, G.degree u + ∑ u ∈ X \ S1, G.degree u with hsmdef
  have hsd : ∀ Cl : Finset (Fin n), ∑ u ∈ Cl, G.degree u ≤ 2 * G.edgeFinset.card :=
    fun Cl => mc2_sum_deg_le G Cl
  have hmain : sm * n ≤ 4 * d * G.edgeFinset.card := by
    obtain ⟨hXc, hA, hB⟩ := hX
    by_cases hk : n / 2 ≤ S1.card
    · obtain ⟨hXS, hdeg⟩ := hA hk
      have hX0 : X \ S1 = ∅ := Finset.sdiff_eq_empty_iff_subset.2 hXS
      have hDc : (S1 \ X).card = d := by
        rw [Finset.card_sdiff_of_subset hXS, hXc, hddef]; omega
      have hsm := mc2_sum_small S1 (S1 \ X) (fun u => G.degree u) Finset.sdiff_subset
        (by
          intro u hu w hw
          have : w ∈ X := by
            rw [Finset.mem_sdiff, Finset.mem_sdiff] at hw; tauto
          exact hdeg u hu w this)
      rw [hDc] at hsm
      have hsm' : sm = ∑ u ∈ S1 \ X, G.degree u := by
        rw [hsmdef, hX0, Finset.sum_empty, add_zero]
      rw [hsm']
      by_cases hd0 : d = 0
      · rw [hd0] at hDc
        rw [Finset.card_eq_zero.1 hDc]; simp
      · have h2 : n ≤ 2 * S1.card := by
          have : (n / 2 : ℕ) + 1 ≤ S1.card := by
            have : d = S1.card - n / 2 := by rw [hddef]; omega
            omega
          omega
        calc (∑ u ∈ S1 \ X, G.degree u) * n
            ≤ (∑ u ∈ S1 \ X, G.degree u) * (2 * S1.card) := Nat.mul_le_mul_left _ h2
          _ = 2 * ((∑ u ∈ S1 \ X, G.degree u) * S1.card) := by ring
          _ ≤ 2 * (d * ∑ u ∈ S1, G.degree u) := Nat.mul_le_mul_left _ hsm
          _ ≤ 2 * (d * (2 * G.edgeFinset.card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hsd S1))
          _ = 4 * d * G.edgeFinset.card := by ring
    · have hk' : S1.card ≤ n / 2 := by omega
      obtain ⟨hSX, hdeg⟩ := hB hk'
      have hS0 : S1 \ X = ∅ := Finset.sdiff_eq_empty_iff_subset.2 hSX
      have hDc : (X \ S1).card = d := by
        rw [Finset.card_sdiff_of_subset hSX, hXc, hddef]; omega
      have hsub : X \ S1 ⊆ Finset.univ \ S1 :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      have hsm := mc2_sum_small (Finset.univ \ S1) (X \ S1) (fun u => G.degree u) hsub
        (by
          intro u hu w hw
          have : w ∈ Finset.univ \ X := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hw ⊢; tauto
          exact hdeg u hu w this)
      rw [hDc] at hsm
      have hsm' : sm = ∑ u ∈ X \ S1, G.degree u := by
        rw [hsmdef, hS0, Finset.sum_empty, zero_add]
      rw [hsm']
      have hcl : (Finset.univ \ S1).card = n - S1.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
      have h2 : n ≤ 2 * (Finset.univ \ S1).card := by rw [hcl]; omega
      calc (∑ u ∈ X \ S1, G.degree u) * n
          ≤ (∑ u ∈ X \ S1, G.degree u) * (2 * (Finset.univ \ S1).card) :=
            Nat.mul_le_mul_left _ h2
        _ = 2 * ((∑ u ∈ X \ S1, G.degree u) * (Finset.univ \ S1).card) := by ring
        _ ≤ 2 * (d * ∑ u ∈ Finset.univ \ S1, G.degree u) := Nat.mul_le_mul_left _ hsm
        _ ≤ 2 * (d * (2 * G.edgeFinset.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hsd _))
        _ = 4 * d * G.edgeFinset.card := by ring
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 : S1 \ X = ∅ := by ext v; exact Fin.elim0 v
    have h2 : X \ S1 = ∅ := by ext v; exact Fin.elim0 v
    rw [hsmdef, h1, h2]; simp
  · have h16 : 16 * q * sm * n ≤ 4 * G.edgeFinset.card * p * n := by
      calc 16 * q * sm * n = 16 * q * (sm * n) := by ring
        _ ≤ 16 * q * (4 * d * G.edgeFinset.card) := Nat.mul_le_mul_left _ hmain
        _ = 4 * G.edgeFinset.card * (16 * q * d) := by ring
        _ ≤ 4 * G.edgeFinset.card * (p * n) := Nat.mul_le_mul_left _ hd
        _ = 4 * G.edgeFinset.card * p * n := by ring
    have h' := Nat.le_of_mul_le_mul_right h16 hn
    have e : 4 * (4 * q * sm) ≤ 4 * (p * G.edgeFinset.card) := by
      calc 4 * (4 * q * sm) = 16 * q * sm := by ring
        _ ≤ 4 * G.edgeFinset.card * p := h'
        _ = 4 * (p * G.edgeFinset.card) := by ring
    exact Nat.le_of_mul_le_mul_left e (by norm_num)

theorem mc2_arith (p q γ m D eH OPT a b c e sm : ℝ) (hq : 0 < q) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (r1 : OPT ≤ a + D) (r2 : a - 2 * γ * eH ≤ b) (r3 : b ≤ c) (r4 : c ≤ e + sm)
    (rsm : 4 * q * sm ≤ p * m) (r5 : eH ≤ m) (hD : 16 * q * D ≤ m * p)
    (hγq : 2 * γ * q = p / 8) (r8 : m ≤ 2 * OPT) :
    (1 - p / q) * OPT ≤ e := by
  have hc : OPT - D - 2 * γ * eH - sm ≤ e := by linarith
  have key : q * OPT - q * D - (p / 8) * eH - q * sm ≤ q * e := by
    have := mul_le_mul_of_nonneg_left hc hq.le
    rw [← hγq]; nlinarith
  have e1 : (p / 8) * eH ≤ (p / 8) * m := mul_le_mul_of_nonneg_left r5 (by positivity)
  have e2 : p * m ≤ p * (2 * OPT) := mul_le_mul_of_nonneg_left r8 hp
  have : (1 - p / q) * OPT = (q * OPT - p * OPT) / q := by field_simp
  rw [this, div_le_iff₀ hq]
  nlinarith

theorem final_bis_pf (S : Setup n) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hb : S.b = bOf p q) (hθ : S.θ < 2 * bigM n) (hgood : GoodShift S)
    (y : Fin n → ℕ) (ts : ℕ → ℕ) (hcons : Consist S (gam p q) y ts)
    (helig : Eligible S p q (ts 1))
    (hmax : ∀ t' ≤ W S 1, Eligible S p q t' →
      F S (gam p q) 1 (fun _ => 0) t' ≤ F S (gam p q) 1 (fun _ => 0) (ts 1))
    (X : Finset (Fin n)) (hX : Adjusted S.ρ.graph (chosenSet S y ∪ firstRej S (zStar S (ts 1))) X) :
    X.card = n / 2 ∧
      (1 - (p : ℝ) / q) * (mb S.ρ.graph : ℝ) ≤ (cutCount S.ρ.graph X : ℝ) := by
  refine ⟨hX.1, ?_⟩
  obtain ⟨hb9, -, h448⟩ := bOf_props p q hp hpq
  have hb4 : 4 ≤ S.b := by omega
  obtain ⟨hγ0, hγ1⟩ := gam_pos p q hp hpq
  obtain ⟨hHG, hdel⟩ := lemma_4_4 S hb4 hθ hgood
  obtain ⟨-, -, hcard, hval⟩ := consist_val S hb4 hθ _ hγ0 hγ1 y ts hcons

  have hne : ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun S' => S'.card = Fintype.card (Fin n) / 2)).Nonempty := by
    obtain ⟨S0, -, hS0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := n / 2) (by simp; omega)
    exact ⟨S0, by simp [hS0]⟩
  obtain ⟨Sst, hSmem, hSst⟩ := Finset.exists_mem_eq_sup _ hne (cutCount S.ρ.graph)
  have hScard : Sst.card = n / 2 := by simpa using hSmem
  obtain ⟨S2, -, hA2, hd2, hcut2⟩ := lemma_5_1 S hb4 hθ (gam p q) hγ0 hγ1 Sst
  have hT : S2 \ Z S ⊆ VC S 1 := by
    intro v hv
    rw [mc2_mem_VC1]; rw [Finset.mem_sdiff, mc2_mem_Z] at hv; exact hv.2
  have hFT := mc2_F_ge S (gam p q) _ hT hA2
  have hTW : (S2 \ Z S).card ≤ W S 1 := Finset.card_le_card hT
  have helT := mc2_elig S p q (by omega) S2 Sst hScard hd2
  have h3 : cutCount (H S) S2 ≤ cutCount (H S) (chosenSet S y) := by
    have := hFT.trans ((hmax _ hTW helT).trans hval.symm.le)
    rw [mc2_cut_sdiffZ] at this
    exact_mod_cast WithBot.coe_le_coe.1 this

  have hS1H : cutCount (H S) (chosenSet S y ∪ firstRej S (zStar S (ts 1))) =
      cutCount (H S) (chosenSet S y) := by
    refine mc2_cut_congr (H S) (fun v => ¬ Rejected S v) (mc2_H_adj S) _ _ ?_
    intro u hu
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact h
      · exfalso; apply hu
        have : u ∈ Z S := Finset.mem_of_mem_filter u h
        exact (mc2_mem_Z S u).1 this
    · exact fun h => Or.inl h
  have hdisj : Disjoint (chosenSet S y) (firstRej S (zStar S (ts 1))) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    have h1 : ¬ Rejected S u := (Finset.mem_filter.1 hu).2.1
    exact h1 ((mc2_mem_Z S u).1 (Finset.mem_of_mem_filter u hu'))
  have hzle : zStar S (ts 1) ≤ (Z S).card := min_le_right _ _
  have hS1card : (chosenSet S y ∪ firstRej S (zStar S (ts 1))).card = ts 1 + zStar S (ts 1) := by
    rw [Finset.card_union_of_disjoint hdisj, hcard, mc2_card_firstRej S _ hzle]

  obtain ⟨z, hz, hzd⟩ := helig
  have hdd := mc2_zstar_dist (n / 2) (ts 1) (Z S).card z hz
  have hd : 16 * q * Int.natAbs
      (((chosenSet S y ∪ firstRej S (zStar S (ts 1))).card : ℤ) - (n / 2 : ℕ)) ≤ p * n := by
    rw [hS1card]
    refine le_trans (Nat.mul_le_mul_left _ ?_) hzd
    have : ((ts 1 + zStar S (ts 1) : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) =
        (ts 1 : ℤ) + ((min (n / 2 - ts 1) (Z S).card : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) := by
      simp only [zStar]; push_cast; ring
    rw [this]; exact hdd
  have hSm := mc2_adjust S.ρ.graph _ X hX p q hd
  have hmove := mc2_cut_moved S.ρ.graph X (chosenSet S y ∪ firstRej S (zStar S (ts 1)))

  have h1 := mc2_cut_le_add S.ρ.graph (H S) hHG Sst
  have h4 := mc2_cut_mono S.ρ.graph (H S) hHG (chosenSet S y ∪ firstRej S (zStar S (ts 1)))
  have h5 : (H S).edgeFinset.card ≤ S.ρ.graph.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.2 hHG)
  have h8 := mc2_m_le_mb S.ρ.graph
  have hmb : mb S.ρ.graph = cutCount S.ρ.graph Sst := hSst
  rw [hS1H] at h4
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have r6 : ((2 ^ S.b * (S.ρ.graph.edgeFinset \ (H S).edgeFinset).card : ℕ) : ℝ) ≤
      ((28 * S.ρ.graph.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hdel
  have r7 : ((448 * q : ℕ) : ℝ) ≤ ((p * 2 ^ S.b : ℕ) : ℝ) := by rw [hb]; exact_mod_cast h448
  push_cast at r6 r7
  have hpow : (0 : ℝ) < 2 ^ S.b := by positivity
  have hD0 : (0 : ℝ) ≤ ((S.ρ.graph.edgeFinset \ (H S).edgeFinset).card : ℝ) := by positivity
  have hD : 16 * (q : ℝ) * ((S.ρ.graph.edgeFinset \ (H S).edgeFinset).card : ℝ) ≤
      (S.ρ.graph.edgeFinset.card : ℝ) * p := by nlinarith
  have hγq : 2 * gam p q * q = p / 8 := by unfold gam; field_simp; ring
  refine mc2_arith p q (gam p q) S.ρ.graph.edgeFinset.card
    (S.ρ.graph.edgeFinset \ (H S).edgeFinset).card (H S).edgeFinset.card (mb S.ρ.graph)
    (cutCount (H S) Sst) (cutCount (H S) S2) (cutCount (H S) (chosenSet S y))
    (cutCount S.ρ.graph X)
    ((∑ u ∈ (chosenSet S y ∪ firstRej S (zStar S (ts 1))) \ X, S.ρ.graph.degree u +
      ∑ u ∈ X \ (chosenSet S y ∪ firstRej S (zStar S (ts 1))), S.ρ.graph.degree u : ℕ) : ℝ)
    hq (by positivity) (by positivity) ?_ hcut2 (by exact_mod_cast h3) ?_ ?_
    (by exact_mod_cast h5) hD hγq (by exact_mod_cast h8)
  · rw [hmb]; exact_mod_cast h1
  · have := h4.trans hmove
    exact_mod_cast (by omega : cutCount (H S) (chosenSet S y) ≤ cutCount S.ρ.graph X +
      (∑ u ∈ (chosenSet S y ∪ firstRej S (zStar S (ts 1))) \ X, S.ρ.graph.degree u +
      ∑ u ∈ X \ (chosenSet S y ∪ firstRej S (zStar S (ts 1))), S.ρ.graph.degree u))
  · exact_mod_cast hSm

end IntervalMaxCutEPTAS.Impl
end

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Classical

variable {n : ℕ}

theorem final_cut (S : Setup n) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hb : S.b = bOf p q) (hθ : S.θ < 2 * bigM n) (hgood : GoodShift S)
    (y : Fin n → ℕ) (ts : ℕ → ℕ) (hcons : Consist S (gam p q) y ts)
    (hmax : ∀ t' ≤ W S 1, F S (gam p q) 1 (fun _ => 0) t' ≤ F S (gam p q) 1 (fun _ => 0) (ts 1)) :
    (1 - (p : ℝ) / q) * (mc S.ρ.graph : ℝ) ≤ (cutCount S.ρ.graph (chosenSet S y) : ℝ) := by
  apply final_cut_pf <;> assumption

theorem bis_exists (S : Setup n) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) :
    ∃ t ≤ W S 1, Eligible S p q t ∧ F S (gam p q) 1 (fun _ => 0) t ≠ ⊥ := by
  apply bis_exists_pf <;> assumption

theorem final_bis (S : Setup n) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hb : S.b = bOf p q) (hθ : S.θ < 2 * bigM n) (hgood : GoodShift S)
    (y : Fin n → ℕ) (ts : ℕ → ℕ) (hcons : Consist S (gam p q) y ts)
    (helig : Eligible S p q (ts 1))
    (hmax : ∀ t' ≤ W S 1, Eligible S p q t' →
      F S (gam p q) 1 (fun _ => 0) t' ≤ F S (gam p q) 1 (fun _ => 0) (ts 1))
    (X : Finset (Fin n)) (hX : Adjusted S.ρ.graph (chosenSet S y ∪ firstRej S (zStar S (ts 1))) X) :
    X.card = n / 2 ∧
      (1 - (p : ℝ) / q) * (mb S.ρ.graph : ℝ) ≤ (cutCount S.ρ.graph X : ℝ) := by
  apply final_bis_pf <;> assumption

end IntervalMaxCutEPTAS.Impl


