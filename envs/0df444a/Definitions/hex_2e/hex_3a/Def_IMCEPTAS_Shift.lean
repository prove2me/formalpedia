-- Prove2me | Definitions.hex_2e.hex_3a.Def_IMCEPTAS_Shift
-- name    : IMCEPTAS_Shift
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:07:56.778816+00:00
-- url     : https://prove2.me/theorems/2e3ac7ea-45ef-49cc-b609-93f6e64959fb
-- title:
--   EPTAS for interval Max-Cut: shift, rounding and anchor procedures
-- statement:
--   The shift, rounding and anchor procedures of the program of Theorem 1.1 (Section 4 of the source), with correctness and cost proofs in the `Light` language.
--
--   1. **Shift**: given $\sum_v \deg(v) = 2m$, finds the least shift $\theta < 2M$ whose rejected vertices have small total degree (the good shift of Lemma 4.2) and leaves the residues $(l_v - \theta + 2M) \bmod D_v$ in memory, in $3000(n+1)^2$ steps. All values stay polynomial in $n$.
--   2. **Round**: the rejection flag of every vertex and the rounded interval $[A_v, B_v)$, computed from residues modulo the rounding unit $h_v$ (which divides $2M$), in $1000(n+1)^2$ steps.
--   3. **Anchor**: the anchor cell of every retained vertex, obtained by descending from its home cell, in $1000(n+1)^2$ steps.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_d3.hex_4e.Def_IMCEPTAS_Iface

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

namespace F2

@[simp] theorem tn1 (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
@[simp] theorem tn2 (a b : ℕ) : ((a : ℤ) + 2 * (b : ℤ)).toNat = a + 2 * b := by omega
@[simp] theorem tn3 (a b : ℕ) : ((a : ℤ) + (2 * (b : ℤ) + 1)).toNat = a + (2 * b + 1) := by omega
@[simp] theorem tn0 (a : ℕ) : ((a : ℤ)).toNat = a := by omega

abbrev vbE (j : ℕ) : Expr := k 3 +' k (2 + j) *' v 0

theorem vbE_val (σ : State) (j n : ℕ) (h0 : σ.loc 0 = n) : (vbE j).val σ = (vb n j : ℤ) := by
  simp [vb, h0]; ring

abbrev cbE (j : ℕ) : Expr := k 3 +' k 29 *' v 0 +' k j *' v 1

theorem cbE_val (σ : State) (j n K : ℕ) (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) :
    (cbE j).val σ = (cb n K j : ℤ) := by
  simp [cb, h0, h1]

theorem setv_setv (σ : State) (x : ℕ) (a b : ℤ) : (σ.setv x a).setv x b = σ.setv x b := by
  cases σ; simp [State.setv]

theorem setv_comm (σ : State) (x y : ℕ) (a b : ℤ) (hxy : x ≠ y) :
    (σ.setv x a).setv y b = (σ.setv y b).setv x a := by
  cases σ; simp [State.setv, Function.update_comm hxy]

theorem setv_self (σ : State) (x : ℕ) : σ.setv x (σ.loc x) = σ := by
  cases σ; simp [State.setv]

theorem setv_eq (σ : State) (x : ℕ) (a b : ℤ) (h : a = b) : σ.setv x a = σ.setv x b := by rw [h]

theorem setv2_eq (σ : State) (x y : ℕ) (a a' b b' : ℤ) (h : a = a') (h' : b = b') :
    (σ.setv x a).setv y b = (σ.setv x a').setv y b' := by rw [h, h']

def modLoop (u h : ℕ) : Stmt :=
  .while (.lt (.var h) (.op .add (.var u) (.const 1))) (.set u (.op .sub (.var u) (.var h)))

theorem modLoop_spec {lim : Limits} {P : Program} {d : ℕ} {σ : State} (u h : ℕ) (huh : u ≠ h)
    (X H : ℤ) (hX : 0 ≤ X) (hH : 0 < H) (hu : σ.loc u = X) (hh : σ.loc h = H)
    (hw : X + 1 ≤ lim.word) :
    Ends lim P d (modLoop u h) σ (10 * (X / H).toNat + 6) (fun σ' => σ' = σ.setv u (X % H)) := by
  have hq : 0 ≤ X / H := Int.ediv_nonneg hX hH.le
  have hdm := Int.emod_add_mul_ediv X H
  have hm0 : 0 ≤ X % H := Int.emod_nonneg X (ne_of_gt hH)
  have hm1 : X % H < H := Int.emod_lt_of_pos X hH
  have e : ((X / H).toNat : ℤ) = X / H := Int.toNat_of_nonneg hq
  unfold modLoop
  refine Ends.whileL (I := fun i σ' => σ' = σ.setv u (X - i * H)) ((X / H).toNat) 4 ?_
    (by simp; omega) ?_ ?_
  · simp [← hu, setv_self]
  · rintro i σ' hi rfl
    have hi' : ((i : ℕ) : ℤ) + 1 ≤ X / H := by omega
    have h1 : ((i:ℤ) + 1) * H ≤ X / H * H := by nlinarith
    have hiH : (0:ℤ) ≤ i * H := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [huh.symm, hh, abs_le]; constructorm* _ ∧ _ <;> nlinarith
    · simp [huh.symm, hh]; nlinarith
    · refine Ends.setL ?_ (by simp) ?_
      · simp [huh.symm, hh, abs_le]; constructorm* _ ∧ _ <;> nlinarith
      · simp only [Expr.val, State.setv_loc, Function.update_self, Function.update_apply,
          huh.symm, if_false, hh, Op.eval]
        rw [setv_setv]; apply setv_eq; push_cast; ring
  · rintro σ' rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [huh.symm, hh, abs_le, e]; constructorm* _ ∧ _ <;> nlinarith
    · simp [huh.symm, hh, e]; nlinarith
    · apply setv_eq; rw [e]; linarith

def divLoop (u h c : ℕ) : Stmt :=
  .while (.lt (.var h) (.op .add (.var u) (.const 1)))
    (.seq (.set u (.op .sub (.var u) (.var h))) (.set c (.op .add (.var c) (.const 1))))

theorem divLoop_spec {lim : Limits} {P : Program} {d : ℕ} {σ : State} (u h c : ℕ) (huh : u ≠ h)
    (huc : u ≠ c) (hhc : h ≠ c)
    (X H : ℤ) (hX : 0 ≤ X) (hH : 0 < H) (hu : σ.loc u = X) (hh : σ.loc h = H) (hc : σ.loc c = 0)
    (hw : X + 1 ≤ lim.word) :
    Ends lim P d (divLoop u h c) σ (14 * (X / H).toNat + 6)
      (fun σ' => σ' = (σ.setv u (X % H)).setv c (X / H)) := by
  have hq : 0 ≤ X / H := Int.ediv_nonneg hX hH.le
  have hdm := Int.emod_add_mul_ediv X H
  have hm0 : 0 ≤ X % H := Int.emod_nonneg X (ne_of_gt hH)
  have hm1 : X % H < H := Int.emod_lt_of_pos X hH
  have e : ((X / H).toNat : ℤ) = X / H := Int.toNat_of_nonneg hq
  have hqX : X / H ≤ X := by
    have : X / H * 1 ≤ X / H * H := by apply mul_le_mul_of_nonneg_left (by omega) hq
    nlinarith
  unfold divLoop
  refine Ends.whileL (I := fun i σ' => σ' = (σ.setv u (X - i * H)).setv c i) ((X / H).toNat) 8 ?_
    (by simp; omega) ?_ ?_
  · simp only [Nat.cast_zero, zero_mul, sub_zero]; rw [← hu, ← hc, setv_self, setv_self]
  · rintro i σ' hi rfl
    have hi' : ((i : ℕ) : ℤ) + 1 ≤ X / H := by omega
    have h1 : ((i:ℤ) + 1) * H ≤ X / H * H := by nlinarith
    have hiH : (0:ℤ) ≤ i * H := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [huh.symm, hh, abs_le, huc, hhc]; constructorm* _ ∧ _ <;> nlinarith
    · simp [huh.symm, hh, huc, hhc]; nlinarith
    · refine Ends.setB ?_ (by simp) ?_
      · simp [huh.symm, hh, huc, hhc, abs_le]; constructorm* _ ∧ _ <;> nlinarith
      · refine Ends.setL ?_ (by simp) ?_
        · simp [huc.symm, abs_le]; constructorm* _ ∧ _ <;> omega
        · simp only [Expr.val, State.setv_loc, Function.update_self, Function.update_apply,
            huh.symm, huc, huc.symm, hhc, if_false, hh, Op.eval]
          rw [setv_comm _ c u _ _ huc.symm, setv_setv, setv_setv]
          apply setv2_eq <;> push_cast <;> ring
  · rintro σ' rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [huh.symm, hh, abs_le, e, huc, hhc]; constructorm* _ ∧ _ <;> nlinarith
    · simp [huh.symm, hh, e, huc, hhc]; nlinarith
    · rw [e]; apply setv2_eq <;> linarith

theorem bigM_eq (n : ℕ) : bigM n = 2 ^ Nat.clog 2 (2 * n + 1) := rfl

theorem bigM_ge (n : ℕ) : 2 * n + 1 ≤ bigM n := Nat.le_pow_clog (by norm_num) _

theorem bigM_le (n : ℕ) : bigM n ≤ 4 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [bigM]
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * n + 1) (by omega)
    rw [bigM_eq]
    have key : 2 ^ Nat.clog 2 (2*n+1) ≤ 2 * 2 ^ (Nat.clog 2 (2*n+1)).pred := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.pred_eq_sub_one]; omega)
    omega

theorem bigM_pos (n : ℕ) : 1 ≤ bigM n := by have := bigM_ge n; omega

def twoMLoop (m Kv : ℕ) : Stmt :=
  .while (.lt (.op .mul (.const 4) (.var m)) (.var Kv)) (.set m (.op .mul (.var m) (.const 2)))

theorem twoMLoop_spec {lim : Limits} {P : Program} {d : ℕ} {σ : State} (m Kv : ℕ) (hmK : m ≠ Kv)
    (n : ℕ) (hm : σ.loc m = 1) (hK : σ.loc Kv = (8 * bigM n : ℕ))
    (hw : ((16 * bigM n : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (twoMLoop m Kv) σ (10 * (Nat.clog 2 (2 * n + 1) + 1) + 6)
      (fun σ' => σ' = σ.setv m (2 * bigM n : ℕ)) := by
  set c := Nat.clog 2 (2 * n + 1) with hc
  have hM : bigM n = 2 ^ c := rfl
  rw [hM] at hK hw ⊢
  push_cast at hK hw ⊢
  unfold twoMLoop
  refine Ends.whileL (I := fun i σ' => σ' = σ.setv m ((2:ℤ) ^ i)) (c + 1) 4 ?_
    (by simp; omega) ?_ ?_
  · simp [← hm, setv_self]
  · rintro i σ' hi rfl
    have h2 : (2:ℤ) ^ i ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (0:ℤ) < 2 ^ i := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [hmK.symm, hK, abs_le]; constructorm* _ ∧ _ <;> nlinarith
    · simp [hmK.symm, hK]; nlinarith
    · refine Ends.setL ?_ (by simp) ?_
      · simp [abs_le]; constructorm* _ ∧ _ <;> nlinarith
      · simp only [Expr.val, State.setv_loc, Function.update_self, Op.eval]
        rw [setv_setv]; apply setv_eq; ring
  · rintro σ' rfl
    have h3 : (0:ℤ) < 2 ^ c := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [hmK.symm, hK, abs_le, pow_succ]; constructorm* _ ∧ _ <;> nlinarith
    · simp [hmK.symm, hK, pow_succ]; nlinarith
    · apply setv_eq; ring

section Helpers
variable {lim : Limits} {P : Program} {d : ℕ}

theorem setVB {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr} {s : Stmt}
    (V : ℤ) (hV : e.val σ = V) (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x V) (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  Ends.setB hs hT (by rw [hV]; exact h)

theorem setVL {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr}
    (V : ℤ) (hV : e.val σ = V) (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Q (σ.setv x V)) : Ends lim P d (.set x e) σ T Q :=
  Ends.setL hs hT (by rw [hV]; exact h)

theorem storeNB {σ : State} {T : ℕ} {Q : State → Prop} {a e : Expr} {s : Stmt}
    (N : ℕ) (V : ℤ) (hN : a.val σ = N) (hV : e.val σ = V) (ha : a.Safe lim σ) (he : e.Safe lim σ)
    (hNs : N < lim.space) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setm N V) (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) σ T Q := by
  refine Ends.storeB ha he ?_ hT ?_
  · rw [hN]; exact ⟨by omega, by exact_mod_cast hNs⟩
  · rw [hN, hV, Int.toNat_natCast]; exact h

theorem storeNL {σ : State} {T : ℕ} {Q : State → Prop} {a e : Expr}
    (N : ℕ) (V : ℤ) (hN : a.val σ = N) (hV : e.val σ = V) (ha : a.Safe lim σ) (he : e.Safe lim σ)
    (hNs : N < lim.space) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Q (σ.setm N V)) : Ends lim P d (.store a e) σ T Q := by
  refine Ends.storeL ha he ?_ hT ?_
  · rw [hN]; exact ⟨by omega, by exact_mod_cast hNs⟩
  · rw [hN, hV, Int.toNat_natCast]; exact h

end Helpers

def adr (x j : ℕ) : Expr := k 3 +' k (2 + j) *' v 0 +' v x

@[simp] theorem adr_cost (x j : ℕ) : (adr x j).cost = 7 := by simp [adr]

theorem adr_spec {lim : Limits} (σ : State) (x j n w : ℕ) (h0 : σ.loc 0 = n) (hx : σ.loc x = w)
    (hj : j ≤ 11) (hw : w < n) (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 16 ≤ lim.word) :
    (adr x j).Safe lim σ ∧ (adr x j).val σ = ((vb n j + w : ℕ) : ℤ) ∧ vb n j + w < lim.space ∧
      (adr x j).cost = 7 := by
  have hb : vb n j + w < vb n 12 := by unfold vb; nlinarith
  have hb' : ((vb n 12 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hS
  have hj' : ((j : ℕ) : ℤ) ≤ 11 := by exact_mod_cast hj
  have hw' : ((w : ℕ) : ℤ) < n := by exact_mod_cast hw
  unfold vb at hb'; push_cast at hb'
  refine ⟨?_, ?_, by omega, by simp [adr]⟩
  · have hab : |(2:ℤ) + j| = 2 + j := abs_of_nonneg (by positivity)
    simp [adr, h0, hx, hab, abs_le]
    have : (0:ℤ) ≤ n := by positivity
    have : (0:ℤ) ≤ w := by positivity
    constructorm* _ ∧ _ <;> nlinarith
  · simp [adr, h0, hx, vb]; ring

section VFacts
variable {n : ℕ}

theorem l_ge (ρ : RankRep n) (v : Fin n) : 1 ≤ ρ.l v := by
  have := (ρ.range (Sum.inl v)).1; simpa [endsOf] using this

theorem r_le (ρ : RankRep n) (v : Fin n) : ρ.r v ≤ 2 * n := by
  have := (ρ.range (Sum.inr v)).2; simpa [endsOf] using this

theorem rankLen_pos (S : Setup n) (v : Fin n) : 1 ≤ rankLen S v := by
  unfold rankLen; have := S.ρ.lt v; omega

theorem rankLen_lt (S : Setup n) (v : Fin n) : rankLen S v < 2 * n := by
  unfold rankLen; have := S.ρ.lt v; have := l_ge S.ρ v; have := r_le S.ρ v; omega

theorem scale_le (S : Setup n) (v : Fin n) : scale S v ≤ rankLen S v :=
  Nat.pow_log_le_self 2 (by have := rankLen_pos S v; omega)

theorem roundUnit_pow (S : Setup n) (v : Fin n) :
    ∃ e, roundUnit S v = 2 ^ e ∧ roundUnit S v ≤ scale S v := by
  unfold roundUnit scale
  set e := Nat.log 2 (rankLen S v)
  rcases le_or_gt S.b e with h | h
  · have hd : 2 ^ e / 2 ^ S.b = 2 ^ (e - S.b) := Nat.pow_div h (by norm_num)
    rw [hd]
    have h1 : 1 ≤ 2 ^ (e - S.b) := Nat.one_le_two_pow
    rw [max_eq_right h1]
    exact ⟨_, rfl, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  · have hd : 2 ^ e / 2 ^ S.b = 0 :=
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)
    rw [hd, max_eq_left (Nat.zero_le 1)]
    exact ⟨0, by simp, Nat.one_le_two_pow⟩

theorem roundUnit_pos (S : Setup n) (v : Fin n) : 1 ≤ roundUnit S v := le_max_left _ _

theorem roundUnit_le (S : Setup n) (v : Fin n) : roundUnit S v < 2 * n := by
  obtain ⟨e, he, hle⟩ := roundUnit_pow S v
  have := scale_le S v; have := rankLen_lt S v; omega

theorem roundUnit_dvd (S : Setup n) (v : Fin n) : roundUnit S v ∣ 2 * bigM n := by
  obtain ⟨e, he, hle⟩ := roundUnit_pow S v
  have h1 := scale_le S v; have h2 := rankLen_lt S v; have h3 := bigM_ge n
  have h2M : 2 * bigM n = 2 ^ (Nat.clog 2 (2 * n + 1) + 1) := by rw [bigM_eq, pow_succ]; ring
  rw [he, h2M]
  apply Nat.pow_dvd_pow
  have : 2 ^ e ≤ 2 ^ (Nat.clog 2 (2 * n + 1) + 1) := by rw [← h2M, ← he]; omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

theorem homeLen_pos (S : Setup n) (v : Fin n) : 1 ≤ homeLen S v := by
  unfold homeLen
  have := bigM_pos n
  have : 1 ≤ scale S v * 2 ^ S.b := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  omega

theorem homeLen_le (S : Setup n) (v : Fin n) : homeLen S v ≤ 4 * bigM n := min_le_left _ _

end VFacts

theorem ceil_formula (s M2 : ℤ) (h : ℕ) (hh : 0 < h) (hd : (h:ℤ) ∣ M2) :
    (h : ℤ) * ⌈((s : ℚ) / (h : ℚ))⌉ =
      if (s + M2) % h = 0 then s else s + h - (s + M2) % h := by
  rw [Rat.ceil_intCast_div_natCast]
  have hh' : (0:ℤ) < h := by exact_mod_cast hh
  obtain ⟨t, ht⟩ := hd
  have hr : (s + M2) % h = s % h := by rw [ht, Int.add_mul_emod_self_left]
  rw [hr]
  have e1 := Int.emod_add_mul_ediv s h
  have e2 := Int.emod_nonneg s (ne_of_gt hh')
  have e3 := Int.emod_lt_of_pos s hh'
  split_ifs with h0
  · have : (-s) / h = -(s / h) :=
      ((Int.ediv_emod_unique (r := 0) hh').mpr ⟨by linarith, le_refl _, hh'⟩).1
    rw [this]; linarith
  · have : (-s) / h = -(s / h) - 1 :=
      ((Int.ediv_emod_unique (r := h - s % h) hh').mpr ⟨by linarith, by omega, by omega⟩).1
    rw [this]; linarith

theorem floor_formula (s M2 : ℤ) (h : ℕ) (hd : (h:ℤ) ∣ M2) :
    (h : ℤ) * ⌊((s : ℚ) / (h : ℚ))⌋ = s - (s + M2) % h := by
  rw [Rat.floor_intCast_div_natCast]
  obtain ⟨t, ht⟩ := hd
  have hr : (s + M2) % h = s % h := by rw [ht, Int.add_mul_emod_self_left]
  rw [hr]
  have e1 := Int.emod_add_mul_ediv s h
  linarith

theorem A_formula {n : ℕ} (S : Setup n) (v : Fin n) :
    A S v = if ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (roundUnit S v : ℤ) = 0
      then (S.ρ.l v : ℤ) - S.θ
      else (S.ρ.l v : ℤ) - S.θ + roundUnit S v -
        ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (roundUnit S v : ℤ) := by
  unfold A sl
  have hd : (roundUnit S v : ℤ) ∣ 2 * (bigM n : ℤ) := by exact_mod_cast roundUnit_dvd S v
  rw [ceil_formula _ _ _ (roundUnit_pos S v) hd]

theorem B_formula {n : ℕ} (S : Setup n) (v : Fin n) :
    B S v = (S.ρ.r v : ℤ) - S.θ - ((S.ρ.r v : ℤ) - S.θ + 2 * bigM n) % (roundUnit S v : ℤ) := by
  unfold B sr
  have hd : (roundUnit S v : ℤ) ∣ 2 * (bigM n : ℤ) := by exact_mod_cast roundUnit_dvd S v
  rw [floor_formula _ _ _ hd]

theorem rej_formula {n : ℕ} (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (v : Fin n) :
    bit (Rejected S v) =
      if 2 * (homeLen S v : ℤ) < 8 * bigM n then
        (if ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) = 0 then 1
         else if ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) + rankLen S v <
           homeLen S v then 0 else 1)
      else 0 := by
  unfold bit
  rw [rejected_iff S hb hθ v]
  have e : (2 * (homeLen S v : ℤ) < 8 * bigM n) ↔ homeLen S v < 4 * bigM n := by
    constructor <;> intro h <;> [exact_mod_cast (by linarith : (homeLen S v : ℤ) < 4 * bigM n);
      (have : ((homeLen S v : ℕ) : ℤ) < ((4 * bigM n : ℕ) : ℤ) := by exact_mod_cast h
       push_cast at this; linarith)]
  by_cases h1 : homeLen S v < 4 * bigM n
  · rw [if_pos (e.2 h1)]
    split_ifs <;> simp_all <;> omega
  · rw [if_neg (fun h => h1 (e.1 h))]
    simp [h1]

def rejVal (K D res L : ℤ) : ℤ := if 2 * D < K then (if res = 0 then 1 else if res + L < D then 0 else 1) else 0

def rejS : Stmt :=
  .ite (k 2 *' v 9 <' v 1)
    (.ite (v 10 =' k 0) (.store (adr 7 8) (k 1))
      (.ite (v 10 +' v 8 <' v 9) (.store (adr 7 8) (k 0)) (.store (adr 7 8) (k 1))))
    (.store (adr 7 8) (k 0))

theorem rejS_spec {lim : Limits} {P : Program} {d : ℕ} (σ : State) (n w : ℕ) (Kz L D res : ℤ)
    (h0 : σ.loc 0 = n) (h7 : σ.loc 7 = w) (hw : w < n) (hS : vb n 12 ≤ lim.space)
    (hW : (lim.space : ℤ) + 16 ≤ lim.word)
    (h1 : σ.loc 1 = Kz) (h8 : σ.loc 8 = L) (h9 : σ.loc 9 = D) (h10 : σ.loc 10 = res)
    (hb : |2 * D| ≤ lim.word ∧ |res + L| ≤ lim.word) :
    Ends lim P d rejS σ 30 (fun σ' => σ' = σ.setm (vb n 8 + w) (rejVal Kz D res L)) := by
  obtain ⟨as, av, an, ac⟩ := adr_spec (lim := lim) σ 7 8 n w h0 h7 (by norm_num) hw hS hW
  have h1w : (1:ℤ) ≤ lim.word := by have : (0:ℤ) ≤ lim.space := by positivity
                                    linarith
  unfold rejS
  refine Ends.iteL ⟨⟨by simp; linarith, trivial, by simpa [h9] using hb.1⟩,
    trivial⟩ (by simp) ?_ ?_
  · intro hc
    simp [h9, h1] at hc
    refine Ends.iteL ⟨trivial, by simp; linarith⟩ (by simp) ?_ ?_
    · intro hc2; simp [h10] at hc2
      refine storeNL _ 1 av (by simp) as (by simpa using h1w) an (by simp [ac]) ?_
      simp [rejVal, hc, hc2]
    · intro hc2; simp [h10] at hc2
      refine Ends.iteL ⟨⟨trivial, trivial, by simpa [h10, h8] using hb.2⟩, trivial⟩ (by simp) ?_ ?_
      · intro hc3; simp [h10, h8, h9] at hc3
        refine storeNL _ 0 av (by simp) as (by simp; linarith) an (by simp [ac]) ?_
        simp [rejVal, hc, hc2, hc3]
      · intro hc3; simp [h10, h8, h9] at hc3
        refine storeNL _ 1 av (by simp) as (by simpa using h1w) an (by simp [ac]) ?_
        have : rejVal Kz D res L = 1 := by
          unfold rejVal; rw [if_pos hc, if_neg hc2, if_neg (by linarith)]
        rw [this]
  · intro hc
    simp [h9, h1] at hc
    refine storeNL _ 0 av (by simp) as (by simp; linarith) an (by simp [ac]) ?_
    have : rejVal Kz D res L = 0 := by unfold rejVal; rw [if_neg (by linarith)]
    rw [this]

theorem load_val (σ : State) (a : Expr) (N : ℕ) (h : a.val σ = N) : (M a).val σ = σ.mem N := by
  show σ.mem (a.val σ).toNat = _; rw [h, Int.toNat_natCast]

theorem load_safe {lim : Limits} (σ : State) (a : Expr) (N : ℕ) (hs : a.Safe lim σ)
    (h : a.val σ = N) (hN : N < lim.space) : (M a).Safe lim σ :=
  ⟨hs, by rw [h]; exact ⟨by omega, by exact_mod_cast hN⟩⟩

theorem vb_succ (n j : ℕ) : vb n (j + 1) = vb n j + n := by unfold vb; ring

def roundV : Stmt :=
  .set 8 (M (adr 7 3)) ;;
  .set 9 (M (adr 7 5)) ;;
  .set 10 (M (adr 7 7)) ;;
  .set 11 (M (adr 7 6)) ;;
  .set 12 (M (adr 7 0) -' v 5) ;;
  .set 13 (M (adr 7 1) -' v 5) ;;
  rejS ;;
  .set 14 (v 12 +' v 6) ;;
  modLoop 14 11 ;;
  .ite (v 14 =' k 0) (.store (adr 7 9) (v 12)) (.store (adr 7 9) (v 12 +' v 11 -' v 14)) ;;
  .set 14 (v 13 +' v 6) ;;
  modLoop 14 11 ;;
  .store (adr 7 10) (v 13 -' v 14)

section RoundV
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem roundV_spec {lim : Limits} {P : Program} {d : ℕ} (S : Setup n) (hb : 4 ≤ S.b)
    (hθ : S.θ < 2 * bigM n) (K : ℕ) (hK : K = 8 * bigM n)
    (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (σ : State) (w : Fin n) (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h5 : σ.loc 5 = S.θ)
    (h6 : σ.loc 6 = ((2 * bigM n : ℕ) : ℤ)) (h7 : σ.loc 7 = (w : ℕ))
    (m0 : σ.mem (vb n 0 + w) = S.ρ.l w) (m1 : σ.mem (vb n 1 + w) = S.ρ.r w)
    (m3 : σ.mem (vb n 3 + w) = rankLen S w) (m5 : σ.mem (vb n 5 + w) = homeLen S w)
    (m6 : σ.mem (vb n 6 + w) = roundUnit S w)
    (m7 : σ.mem (vb n 7 + w) = ((S.ρ.l w : ℤ) - S.θ + 2 * bigM n) % (homeLen S w : ℤ)) :
    Ends lim P d roundV σ (200 * n + 300) (fun σ' => σ'.loc 0 = n ∧ σ'.loc 1 = K ∧
      σ'.loc 5 = S.θ ∧ σ'.loc 6 = ((2 * bigM n : ℕ) : ℤ) ∧ σ'.loc 7 = (w : ℕ) ∧
      σ'.mem = Function.update (Function.update (Function.update σ.mem (vb n 8 + w)
        (bit (Rejected S w))) (vb n 9 + w) (A S w)) (vb n 10 + w) (B S w)) := by

  have hwn : (w : ℕ) < n := w.2
  have hMle := bigM_le n
  have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast hMle
  have hM1 : (1 : ℤ) ≤ (bigM n : ℤ) := by exact_mod_cast bigM_pos n
  have hl1 : (1 : ℤ) ≤ S.ρ.l w := by exact_mod_cast l_ge S.ρ w
  have hr2 : (S.ρ.r w : ℤ) ≤ 2 * n := by exact_mod_cast r_le S.ρ w
  have hlr : (S.ρ.l w : ℤ) < S.ρ.r w := by exact_mod_cast S.ρ.lt w
  have hθz : (S.θ : ℤ) < 2 * bigM n := by exact_mod_cast hθ
  have hθ0 : (0 : ℤ) ≤ S.θ := by positivity
  have hL1 : (1 : ℤ) ≤ rankLen S w := by exact_mod_cast rankLen_pos S w
  have hL2 : (rankLen S w : ℤ) < 2 * n := by exact_mod_cast rankLen_lt S w
  have hD1 : (1 : ℤ) ≤ homeLen S w := by exact_mod_cast homeLen_pos S w
  have hD2 : (homeLen S w : ℤ) ≤ 4 * bigM n := by exact_mod_cast homeLen_le S w
  have hh1 : (1 : ℤ) ≤ roundUnit S w := by exact_mod_cast roundUnit_pos S w
  have hh2 : (roundUnit S w : ℤ) < 2 * n := by exact_mod_cast roundUnit_le S w
  have hK' : (K : ℤ) = 8 * bigM n := by rw [hK]; push_cast; ring
  have h6' : σ.loc 6 = 2 * (bigM n : ℤ) := by rw [h6]; push_cast; ring
  set res := ((S.ρ.l w : ℤ) - S.θ + 2 * bigM n) % (homeLen S w : ℤ) with hres
  have hr0 : 0 ≤ res := Int.emod_nonneg _ (by omega)
  have hr1 : res < homeLen S w := Int.emod_lt_of_pos _ (by omega)
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hW16 : (lim.space : ℤ) + 16 ≤ lim.word := by linarith

  have AD : ∀ (σ' : State) (j : ℕ), σ'.loc 0 = n → σ'.loc 7 = (w : ℕ) → j ≤ 11 →
      (adr 7 j).Safe lim σ' ∧ (adr 7 j).val σ' = ((vb n j + w : ℕ) : ℤ) ∧
        vb n j + w < lim.space ∧ (adr 7 j).cost = 7 :=
    fun σ' j a b c => adr_spec σ' 7 j n w a b c hwn hS hW16
  unfold roundV

  obtain ⟨as, av, an, ac⟩ := AD σ 3 h0 h7 (by norm_num)
  refine setVB (rankLen S w : ℤ) (by rw [load_val _ _ _ av, m3]) (load_safe _ _ _ as av an)
    (by simp <;> omega) ?_
  set σ1 := σ.setv 8 (rankLen S w : ℤ) with hσ1
  obtain ⟨as, av, an, ac⟩ := AD σ1 5 (by simp [σ1, h0]) (by simp [σ1, h7]) (by norm_num)
  refine setVB (homeLen S w : ℤ) (by rw [load_val _ _ _ av]; simpa [σ1] using m5)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ2 := σ1.setv 9 (homeLen S w : ℤ) with hσ2
  obtain ⟨as, av, an, ac⟩ := AD σ2 7 (by simp [σ2, σ1, h0]) (by simp [σ2, σ1, h7]) (by norm_num)
  refine setVB res (by rw [load_val _ _ _ av]; simpa [σ2, σ1] using m7)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ3 := σ2.setv 10 res with hσ3
  obtain ⟨as, av, an, ac⟩ := AD σ3 6 (by simp [σ3, σ2, σ1, h0]) (by simp [σ3, σ2, σ1, h7])
    (by norm_num)
  refine setVB (roundUnit S w : ℤ) (by rw [load_val _ _ _ av]; simpa [σ3, σ2, σ1] using m6)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ4 := σ3.setv 11 (roundUnit S w : ℤ) with hσ4
  obtain ⟨as, av, an, ac⟩ := AD σ4 0 (by simp [σ4, σ3, σ2, σ1, h0])
    (by simp [σ4, σ3, σ2, σ1, h7]) (by norm_num)
  have e5 : σ4.loc 5 = S.θ := by simp [σ4, σ3, σ2, σ1, h5]
  have mv : (M (adr 7 0)).val σ4 = S.ρ.l w := by
    rw [load_val _ _ _ av]; simpa [σ4, σ3, σ2, σ1] using m0
  refine setVB ((S.ρ.l w : ℤ) - S.θ) (by show (M (adr 7 0)).val σ4 - σ4.loc 5 = _; rw [mv, e5])
    ⟨load_safe _ _ _ as av an, trivial, by
      show |(M (adr 7 0)).val σ4 - σ4.loc 5| ≤ _
      rw [mv, e5, abs_le]; constructor <;> linarith⟩ (by simp <;> omega) ?_
  set σ5 := σ4.setv 12 ((S.ρ.l w : ℤ) - S.θ) with hσ5
  obtain ⟨as, av, an, ac⟩ := AD σ5 1 (by simp [σ5, σ4, σ3, σ2, σ1, h0])
    (by simp [σ5, σ4, σ3, σ2, σ1, h7]) (by norm_num)
  have e5' : σ5.loc 5 = S.θ := by simp [σ5, σ4, σ3, σ2, σ1, h5]
  have mv' : (M (adr 7 1)).val σ5 = S.ρ.r w := by
    rw [load_val _ _ _ av]; simpa [σ5, σ4, σ3, σ2, σ1] using m1
  refine setVB ((S.ρ.r w : ℤ) - S.θ) (by show (M (adr 7 1)).val σ5 - σ5.loc 5 = _; rw [mv', e5'])
    ⟨load_safe _ _ _ as av an, trivial, by
      show |(M (adr 7 1)).val σ5 - σ5.loc 5| ≤ _
      rw [mv', e5', abs_le]; constructor <;> linarith⟩ (by simp <;> omega) ?_
  set σ6 := σ5.setv 13 ((S.ρ.r w : ℤ) - S.θ) with hσ6

  refine Ends.seqB (T₁ := 30) (by simp <;> omega) ?_
  refine Ends.mono (rejS_spec σ6 n w K (rankLen S w) (homeLen S w) res
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h0]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h7]) hwn hS hW16
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h1]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1]) (by simp [σ6, σ5, σ4, σ3, σ2, σ1])
    ⟨by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩)
    le_rfl ?_
  rintro _ rfl
  set σ7 := σ6.setm (vb n 8 + w) (rejVal K (homeLen S w) res (rankLen S w)) with hσ7
  have L7 : ∀ x, σ7.loc x = σ6.loc x := fun x => rfl

  set X := (S.ρ.l w : ℤ) - S.θ + 2 * bigM n with hX
  have hX0 : 0 ≤ X := by linarith
  refine setVB X (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h6', X])
    ⟨trivial, trivial, by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h6', abs_le]; constructor <;> linarith⟩
    (by simp <;> omega) ?_
  set σ8 := σ7.setv 14 X with hσ8
  have hXq : 10 * (X / (roundUnit S w : ℤ)).toNat + 6 ≤ 100 * n + 30 := by
    have : X / (roundUnit S w : ℤ) ≤ X := Int.ediv_le_self _ hX0
    have : 0 ≤ X / (roundUnit S w : ℤ) := Int.ediv_nonneg hX0 (by omega)
    omega
  refine Ends.seqB (T₁ := 100 * n + 30) (by simp <;> omega) ?_
  refine Ends.mono (modLoop_spec 14 11 (by decide) X (roundUnit S w) hX0 (by omega)
    (by simp [σ8]) (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1]) (by linarith)) hXq ?_
  rintro _ rfl
  set u := X % (roundUnit S w : ℤ) with hu
  have hu0 : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have hu1 : u < roundUnit S w := Int.emod_lt_of_pos _ (by omega)
  set σ9 := σ8.setv 14 u with hσ9
  obtain ⟨as, av, an, ac⟩ := AD σ9 9 (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h0])
    (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h7]) (by norm_num)
  have e14 : σ9.loc 14 = u := by simp [σ9]
  have e12 : σ9.loc 12 = (S.ρ.l w : ℤ) - S.θ := by simp [σ9, σ8, σ7, σ6, σ5]
  have e11 : σ9.loc 11 = roundUnit S w := by simp [σ9, σ8, σ7, σ6, σ5, σ4]
  have hA := A_formula S w
  rw [← hX] at hA
  refine Ends.seqB (T₁ := 20) (by simp <;> omega) ?_
  refine Ends.mono (Q := fun σ' => σ' = σ9.setm (vb n 9 + w) (A S w)) ?_ le_rfl ?_
  · refine Ends.iteL ⟨trivial, by simp; linarith⟩ (by simp) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val, e14, Nat.cast_zero] at hc
      exact storeNL _ (A S w) av (by simp [e12, hA, ← hu, hc]) as trivial an (by simp) rfl
    · intro hc
      simp only [Cond.Holds, Expr.val, e14, Nat.cast_zero] at hc
      refine storeNL _ (A S w) av (by simp [e12, e11, e14, hA, ← hu, hc]; try ring)
        as ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩ an (by simp) rfl
      · simp [e12, e11, abs_le]; constructor <;> linarith
      · simp [e12, e11, e14, abs_le]; constructor <;> linarith
  rintro _ rfl
  set σ10 := σ9.setm (vb n 9 + w) (A S w) with hσ10

  set Y := (S.ρ.r w : ℤ) - S.θ + 2 * bigM n with hY
  have hY0 : 0 ≤ Y := by linarith
  refine setVB Y (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h6', Y])
    ⟨trivial, trivial, by
      simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h6', abs_le]; constructor <;> linarith⟩
    (by simp <;> omega) ?_
  set σ11 := σ10.setv 14 Y with hσ11
  have hYq : 10 * (Y / (roundUnit S w : ℤ)).toNat + 6 ≤ 100 * n + 30 := by
    have : Y / (roundUnit S w : ℤ) ≤ Y := Int.ediv_le_self _ hY0
    have : 0 ≤ Y / (roundUnit S w : ℤ) := Int.ediv_nonneg hY0 (by omega)
    omega
  refine Ends.seqB (T₁ := 100 * n + 30) (by simp <;> omega) ?_
  refine Ends.mono (modLoop_spec 14 11 (by decide) Y (roundUnit S w) hY0 (by omega)
    (by simp [σ11]) (by simp [σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1]) (by linarith)) hYq ?_
  rintro _ rfl
  set u' := Y % (roundUnit S w : ℤ) with hu'
  have hu0' : 0 ≤ u' := Int.emod_nonneg _ (by omega)
  have hu1' : u' < roundUnit S w := Int.emod_lt_of_pos _ (by omega)
  set σ12 := σ11.setv 14 u' with hσ12
  obtain ⟨as, av, an, ac⟩ := AD σ12 10 (by simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h0])
    (by simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h7]) (by norm_num)
  have f14 : σ12.loc 14 = u' := by simp [σ12]
  have f13 : σ12.loc 13 = (S.ρ.r w : ℤ) - S.θ := by simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6]
  have hB := B_formula S w
  rw [← hY] at hB
  refine storeNL _ (B S w) av (by simp [f13, f14, hB, ← hu']) as
    ⟨trivial, trivial, by simp [f13, f14, abs_le]; constructor <;> linarith⟩ an (by simp <;> omega) ?_
  have hrej : rejVal K (homeLen S w) res (rankLen S w) = bit (Rejected S w) := by
    rw [rej_formula S hb hθ w, rejVal, hK']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h0]
  · simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h1]
  · simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h5]
  · simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h6]
  · simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, h7]
  · simp [σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, hrej]

end RoundV

theorem clog_le_n (n : ℕ) : Nat.clog 2 (2 * n + 1) ≤ n + 1 := by
  apply Nat.clog_le_of_le_pow
  have : n < 2 ^ n := Nat.lt_two_pow_self
  rw [pow_succ]; omega

theorem ok_bounds {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    vb n 12 ≤ lim.space ∧ (lim.space : ℤ) + 64 * n + 64 ≤ lim.word ∧
      (vb n 27 : ℤ) + 8 * K + 16 ≤ lim.space ∧ (0 : ℤ) ≤ lim.space := by
  obtain ⟨hK, hword, hspace, -, hb, -, -, -⟩ := h
  have h1 : n + q + 2 ≤ (n + q + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h2 : ((n + q + 2 : ℕ) : ℤ) ≤ (((n + q + 2) ^ 4 : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at hword h2
  have h3 : ((tbl0 n K b : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspace
  unfold tbl0 upB at h3; push_cast at h3
  refine ⟨?_, ?_, ?_, by positivity⟩
  · unfold vb; unfold tbl0 upB at hspace; omega
  · have : (0:ℤ) ≤ q := by positivity
    have : (0:ℤ) ≤ b := by positivity
    nlinarith
  · unfold vb; push_cast
    have : (4:ℤ) ≤ b := by exact_mod_cast hb
    linarith

theorem upd3_apply (m : ℕ → ℤ) (a1 a2 a3 a : ℕ) (x y z : ℤ) :
    Function.update (Function.update (Function.update m a1 x) a2 y) a3 z a =
      if a = a3 then z else if a = a2 then y else if a = a1 then x else m a := by
  simp only [Function.update_apply]

theorem pred_emod (X D : ℤ) (hD : 0 < D) :
    (X - 1) % D = if X % D = 0 then D - 1 else X % D - 1 := by
  have e1 := Int.emod_add_mul_ediv X D
  have e2 := Int.emod_nonneg X (ne_of_gt hD)
  have e3 := Int.emod_lt_of_pos X hD
  split_ifs with h
  · exact ((Int.ediv_emod_unique (q := X / D - 1) hD).mpr ⟨by linarith, by omega, by omega⟩).2
  · exact ((Int.ediv_emod_unique (q := X / D) hD).mpr ⟨by linarith, by omega, by omega⟩).2

def shInitV : Stmt :=
  .set 14 (M (adr 13 5)) ;; .set 18 (M (adr 13 0) +' v 6) ;; modLoop 18 14 ;;
  .store (adr 13 7) (v 18)

def shSumV : Stmt :=
  .set 14 (M (adr 13 5)) ;; .set 15 (M (adr 13 7)) ;; .set 16 (M (adr 13 3)) ;;
  .set 17 (M (adr 13 2)) ;;
  .ite (k 2 *' v 14 <' v 1)
    (.ite (v 15 =' k 0) (.set 12 (v 12 +' v 17))
      (.ite (v 15 +' v 16 <' v 14) .skip (.set 12 (v 12 +' v 17))))
    .skip

def shUpdV : Stmt :=
  .set 15 (M (adr 13 7)) ;;
  .ite (v 15 =' k 0) (.store (adr 13 7) (M (adr 13 5) -' k 1)) (.store (adr 13 7) (v 15 -' k 1))

def Keep (x : ℕ) : Prop := x < 14 ∨ 18 < x

section ShiftV
variable {n : ℕ}

theorem shInitV_spec {lim : Limits} {P : Program} {d : ℕ}
    (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (σ : State) (w : Fin n) (l D : ℕ) (hl : l ≤ 2 * n) (hD : 1 ≤ D)
    (h0 : σ.loc 0 = n) (h6 : σ.loc 6 = ((2 * bigM n : ℕ) : ℤ)) (h13 : σ.loc 13 = (w : ℕ))
    (m0 : σ.mem (vb n 0 + w) = l) (m5 : σ.mem (vb n 5 + w) = D) :
    Ends lim P d shInitV σ (100 * n + 60) (fun σ' => (∀ x, Keep x → σ'.loc x = σ.loc x) ∧
      σ'.mem = Function.update σ.mem (vb n 7 + w) (((l : ℤ) + 2 * bigM n) % (D : ℤ))) := by
  have hwn : (w : ℕ) < n := w.2
  have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast bigM_le n
  have hM1 : (1 : ℤ) ≤ (bigM n : ℤ) := by exact_mod_cast bigM_pos n
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hW16 : (lim.space : ℤ) + 16 ≤ lim.word := by linarith
  have hl' : (l : ℤ) ≤ 2 * n := by exact_mod_cast hl
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have h6' : σ.loc 6 = 2 * (bigM n : ℤ) := by rw [h6]; push_cast; ring
  have AD : ∀ (σ' : State) (j : ℕ), σ'.loc 0 = n → σ'.loc 13 = (w : ℕ) → j ≤ 11 →
      (adr 13 j).Safe lim σ' ∧ (adr 13 j).val σ' = ((vb n j + w : ℕ) : ℤ) ∧
        vb n j + w < lim.space ∧ (adr 13 j).cost = 7 :=
    fun σ' j a b c => adr_spec σ' 13 j n w a b c hwn hS hW16
  unfold shInitV
  obtain ⟨as, av, an, -⟩ := AD σ 5 h0 h13 (by norm_num)
  refine setVB (D : ℤ) (by rw [load_val _ _ _ av, m5]) (load_safe _ _ _ as av an)
    (by simp <;> omega) ?_
  set σ1 := σ.setv 14 (D : ℤ) with hσ1
  obtain ⟨as, av, an, -⟩ := AD σ1 0 (by simp [σ1, h0]) (by simp [σ1, h13]) (by norm_num)
  have mv : (M (adr 13 0)).val σ1 = l := by rw [load_val _ _ _ av]; simpa [σ1] using m0
  set X := (l : ℤ) + 2 * bigM n with hX
  have hX0 : 0 ≤ X := by positivity
  have e6 : σ1.loc 6 = 2 * (bigM n : ℤ) := by simp [σ1, h6']
  refine setVB X (by show (M (adr 13 0)).val σ1 + σ1.loc 6 = _; rw [mv, e6])
    ⟨load_safe _ _ _ as av an, trivial, by
      show |(M (adr 13 0)).val σ1 + σ1.loc 6| ≤ _
      rw [mv, e6, abs_le]; constructor <;> linarith⟩ (by simp <;> omega) ?_
  set σ2 := σ1.setv 18 X with hσ2
  have hXq : 10 * (X / (D : ℤ)).toNat + 6 ≤ 100 * n + 30 := by
    have : X / (D : ℤ) ≤ X := Int.ediv_le_self _ hX0
    have : 0 ≤ X / (D : ℤ) := Int.ediv_nonneg hX0 (by omega)
    omega
  refine Ends.seqB (T₁ := 100 * n + 30) (by simp <;> omega) ?_
  refine Ends.mono (modLoop_spec 18 14 (by decide) X D hX0 (by omega)
    (by simp [σ2]) (by simp [σ2, σ1]) (by linarith)) hXq ?_
  rintro _ rfl
  set σ3 := σ2.setv 18 (X % D) with hσ3
  obtain ⟨as, av, an, -⟩ := AD σ3 7 (by simp [σ3, σ2, σ1, h0]) (by simp [σ3, σ2, σ1, h13])
    (by norm_num)
  have r0 := Int.emod_nonneg X (show (D:ℤ) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos X (show (0:ℤ) < D by omega)
  refine storeNL _ (X % D) av (by simp [σ3]) as trivial an (by simp <;> omega) ?_
  refine ⟨fun x hx => ?_, by simp [σ3, σ2, σ1]⟩
  unfold Keep at hx
  have a1 : x ≠ 18 := by omega
  have a2 : x ≠ 14 := by omega
  simp [σ3, σ2, σ1, a1, a2]

theorem shSumV_spec {lim : Limits} {P : Program} {d : ℕ}
    (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (K : ℕ) (hK : K = 8 * bigM n)
    (σ : State) (w : Fin n) (s0 : ℤ) (hs0 : 0 ≤ s0) (hsw : s0 + S.G.degree w ≤ lim.word)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h12 : σ.loc 12 = s0) (h13 : σ.loc 13 = (w : ℕ))
    (m2 : σ.mem (vb n 2 + w) = S.G.degree w) (m3 : σ.mem (vb n 3 + w) = rankLen S w)
    (m5 : σ.mem (vb n 5 + w) = homeLen S w)
    (m7 : σ.mem (vb n 7 + w) = ((S.ρ.l w : ℤ) - S.θ + 2 * bigM n) % (homeLen S w : ℤ)) :
    Ends lim P d shSumV σ 60 (fun σ' => (∀ x, Keep x → x ≠ 12 → σ'.loc x = σ.loc x) ∧
      σ'.loc 12 = s0 + (if Rejected S w then (S.G.degree w : ℤ) else 0) ∧ σ'.mem = σ.mem) := by
  have hwn : (w : ℕ) < n := w.2
  have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast bigM_le n
  have hM1 : (1 : ℤ) ≤ (bigM n : ℤ) := by exact_mod_cast bigM_pos n
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW16 : (lim.space : ℤ) + 16 ≤ lim.word := by linarith
  have hL2 : (rankLen S w : ℤ) < 2 * n := by exact_mod_cast rankLen_lt S w
  have hD1 : (1 : ℤ) ≤ homeLen S w := by exact_mod_cast homeLen_pos S w
  have hD2 : (homeLen S w : ℤ) ≤ 4 * bigM n := by exact_mod_cast homeLen_le S w
  have hK' : (K : ℤ) = 8 * bigM n := by rw [hK]; push_cast; ring
  set res := ((S.ρ.l w : ℤ) - S.θ + 2 * bigM n) % (homeLen S w : ℤ) with hres
  have hr0 : 0 ≤ res := Int.emod_nonneg _ (by omega)
  have hr1 : res < homeLen S w := Int.emod_lt_of_pos _ (by omega)
  have hdeg0 : (0 : ℤ) ≤ S.G.degree w := by positivity
  have AD : ∀ (σ' : State) (j : ℕ), σ'.loc 0 = n → σ'.loc 13 = (w : ℕ) → j ≤ 11 →
      (adr 13 j).Safe lim σ' ∧ (adr 13 j).val σ' = ((vb n j + w : ℕ) : ℤ) ∧
        vb n j + w < lim.space ∧ (adr 13 j).cost = 7 :=
    fun σ' j a b c => adr_spec σ' 13 j n w a b c hwn hS hW16
  have hrej := rejected_iff S hb hθ w
  unfold shSumV
  obtain ⟨as, av, an, -⟩ := AD σ 5 h0 h13 (by norm_num)
  refine setVB (homeLen S w : ℤ) (by rw [load_val _ _ _ av, m5]) (load_safe _ _ _ as av an)
    (by simp <;> omega) ?_
  set σ1 := σ.setv 14 (homeLen S w : ℤ) with hσ1
  obtain ⟨as, av, an, -⟩ := AD σ1 7 (by simp [σ1, h0]) (by simp [σ1, h13]) (by norm_num)
  refine setVB res (by rw [load_val _ _ _ av]; simpa [σ1] using m7) (load_safe _ _ _ as av an)
    (by simp <;> omega) ?_
  set σ2 := σ1.setv 15 res with hσ2
  obtain ⟨as, av, an, -⟩ := AD σ2 3 (by simp [σ2, σ1, h0]) (by simp [σ2, σ1, h13]) (by norm_num)
  refine setVB (rankLen S w : ℤ) (by rw [load_val _ _ _ av]; simpa [σ2, σ1] using m3)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ3 := σ2.setv 16 (rankLen S w : ℤ) with hσ3
  obtain ⟨as, av, an, -⟩ := AD σ3 2 (by simp [σ3, σ2, σ1, h0]) (by simp [σ3, σ2, σ1, h13])
    (by norm_num)
  refine setVB (S.G.degree w : ℤ) (by rw [load_val _ _ _ av]; simpa [σ3, σ2, σ1] using m2)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ4 := σ3.setv 17 (S.G.degree w : ℤ) with hσ4
  have f14 : σ4.loc 14 = homeLen S w := by simp [σ4, σ3, σ2, σ1]
  have f15 : σ4.loc 15 = res := by simp [σ4, σ3, σ2]
  have f16 : σ4.loc 16 = rankLen S w := by simp [σ4, σ3]
  have f17 : σ4.loc 17 = S.G.degree w := by simp [σ4]
  have f12 : σ4.loc 12 = s0 := by simp [σ4, σ3, σ2, σ1, h12]
  have f1 : σ4.loc 1 = K := by simp [σ4, σ3, σ2, σ1, h1]
  have keep4 : ∀ x, Keep x → σ4.loc x = σ.loc x := by
    intro x hx; unfold Keep at hx
    have a1 : x ≠ 14 := by omega
    have a2 : x ≠ 15 := by omega
    have a3 : x ≠ 16 := by omega
    have a4 : x ≠ 17 := by omega
    simp [σ4, σ3, σ2, σ1, a1, a2, a3, a4]
  have post_add : Rejected S w → ∀ T, 4 ≤ T → Ends lim P d (.set 12 (v 12 +' v 17)) σ4 T
      (fun σ' => (∀ x, Keep x → x ≠ 12 → σ'.loc x = σ.loc x) ∧
        σ'.loc 12 = s0 + (if Rejected S w then (S.G.degree w : ℤ) else 0) ∧ σ'.mem = σ.mem) := by
    intro hR T hT
    refine Ends.setL ⟨trivial, trivial, ?_⟩ (by simpa using hT) ?_
    · simp [f12, f17, abs_le]; constructor <;> linarith
    · refine ⟨fun x hx hx12 => ?_, by simp [f12, f17, hR], by simp [σ4, σ3, σ2, σ1]⟩
      simp [hx12, keep4 x hx]
  have post_skip : ¬ Rejected S w → ∀ T, Ends lim P d .skip σ4 T
      (fun σ' => (∀ x, Keep x → x ≠ 12 → σ'.loc x = σ.loc x) ∧
        σ'.loc 12 = s0 + (if Rejected S w then (S.G.degree w : ℤ) else 0) ∧ σ'.mem = σ.mem) := by
    intro hR T
    exact Ends.skip' ⟨fun x hx _ => keep4 x hx, by simp [f12, hR], by simp [σ4, σ3, σ2, σ1]⟩
  refine Ends.iteL ⟨⟨by simp; linarith, trivial, by
      simp [f14, abs_le]; linarith⟩, trivial⟩ (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, f14, f1, hK'] at hc
    have hD4 : homeLen S w < 4 * bigM n := by
      have : (homeLen S w : ℤ) < 4 * bigM n := by push_cast at hc; linarith
      exact_mod_cast this
    refine Ends.iteL ⟨trivial, by simp; linarith⟩ (by simp) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, f15, Nat.cast_zero] at hc2
      exact post_add (hrej.2 ⟨hD4, Or.inl hc2⟩) _ (by simp)
    · intro hc2
      simp only [Cond.Holds, Expr.val, f15, Nat.cast_zero] at hc2
      refine Ends.iteL ⟨⟨trivial, trivial, by simp [f15, f16, abs_le]; constructor <;> linarith⟩,
        trivial⟩ (by simp) ?_ ?_
      · intro hc3
        simp only [Cond.Holds, Expr.val, Op.eval, f15, f16, f14] at hc3
        refine post_skip ?_ _
        intro hR
        rcases (hrej.1 hR).2 with h | h
        · exact hc2 h
        · linarith
      · intro hc3
        simp only [Cond.Holds, Expr.val, Op.eval, f15, f16, f14, not_lt] at hc3
        exact post_add (hrej.2 ⟨hD4, Or.inr hc3⟩) _ (by simp)
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, f14, f1, hK', not_lt] at hc
    refine post_skip ?_ _
    intro hR
    have h1 := (hrej.1 hR).1
    have : ((homeLen S w : ℕ) : ℤ) < ((4 * bigM n : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at this hc
    linarith

theorem shUpdV_spec {lim : Limits} {P : Program} {d : ℕ}
    (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (σ : State) (w : Fin n) (X : ℤ) (D : ℕ) (hD : 1 ≤ D) (hD2 : D ≤ 4 * bigM n)
    (h0 : σ.loc 0 = n) (h13 : σ.loc 13 = (w : ℕ))
    (m5 : σ.mem (vb n 5 + w) = D) (m7 : σ.mem (vb n 7 + w) = X % (D : ℤ)) :
    Ends lim P d shUpdV σ 35 (fun σ' => (∀ x, Keep x → σ'.loc x = σ.loc x) ∧
      σ'.mem = Function.update σ.mem (vb n 7 + w) ((X - 1) % (D : ℤ))) := by
  have hwn : (w : ℕ) < n := w.2
  have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast bigM_le n
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW16 : (lim.space : ℤ) + 16 ≤ lim.word := by linarith
  have hD1 : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hD2' : (D : ℤ) ≤ 4 * bigM n := by exact_mod_cast hD2
  have r0 := Int.emod_nonneg X (show (D:ℤ) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos X (show (0:ℤ) < D by omega)
  have hp := pred_emod X D (by omega)
  have AD : ∀ (σ' : State) (j : ℕ), σ'.loc 0 = n → σ'.loc 13 = (w : ℕ) → j ≤ 11 →
      (adr 13 j).Safe lim σ' ∧ (adr 13 j).val σ' = ((vb n j + w : ℕ) : ℤ) ∧
        vb n j + w < lim.space ∧ (adr 13 j).cost = 7 :=
    fun σ' j a b c => adr_spec σ' 13 j n w a b c hwn hS hW16
  unfold shUpdV
  obtain ⟨as, av, an, -⟩ := AD σ 7 h0 h13 (by norm_num)
  refine setVB (X % D) (by rw [load_val _ _ _ av, m7]) (load_safe _ _ _ as av an)
    (by simp) ?_
  set σ1 := σ.setv 15 (X % D) with hσ1
  have f15 : σ1.loc 15 = X % D := by simp [σ1]
  have keep1 : ∀ x, Keep x → σ1.loc x = σ.loc x := by
    intro x hx; unfold Keep at hx
    have a1 : x ≠ 15 := by omega
    simp [σ1, a1]
  obtain ⟨as7, av7, an7, -⟩ := AD σ1 7 (by simp [σ1, h0]) (by simp [σ1, h13]) (by norm_num)
  obtain ⟨as5, av5, an5, -⟩ := AD σ1 5 (by simp [σ1, h0]) (by simp [σ1, h13]) (by norm_num)
  have mv5 : (M (adr 13 5)).val σ1 = D := by rw [load_val _ _ _ av5]; simpa [σ1] using m5
  refine Ends.iteL ⟨trivial, by simp; linarith⟩ (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, f15, Nat.cast_zero] at hc
    refine storeNL _ ((X - 1) % D) av7
      (by show (M (adr 13 5)).val σ1 - 1 = _; rw [mv5, hp, if_pos hc])
      as7 ⟨load_safe _ _ _ as5 av5 an5, by simp; linarith, by
        show |(M (adr 13 5)).val σ1 - 1| ≤ _; rw [mv5, abs_le]; constructor <;> linarith⟩
      an7 (by simp) ⟨keep1, by simp [σ1]⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, f15, Nat.cast_zero] at hc
    refine storeNL _ ((X - 1) % D) av7 (by simp [f15, hp, hc])
      as7 ⟨trivial, by simp; linarith, by simp [f15, abs_le]; constructor <;> linarith⟩
      an7 (by simp) ⟨keep1, by simp [σ1]⟩

end ShiftV

theorem sum_deg_le {n : ℕ} (ρ : RankRep n) : ∑ v, ρ.graph.degree v ≤ n * n := by
  calc ∑ v, ρ.graph.degree v ≤ ∑ _v : Fin n, n :=
        Finset.sum_le_sum (fun v _ => by
          have := SimpleGraph.degree_lt_card_verts (G := ρ.graph) v; simp at this; omega)
    _ = n * n := by simp

theorem kstar_le (n sd : ℕ) (h : sd ≤ n * n) : Nat.clog 2 (2 * sd + 1) ≤ 2 * n + 1 := by
  apply Nat.clog_le_of_le_pow
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : n * n < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' h1 h1
  have h3 : 2 ^ (2 * n + 1) = 2 * (2 ^ n * 2 ^ n) := by rw [pow_succ, two_mul, pow_add]; ring
  rw [h3]; omega

theorem kstar_pow (sd : ℕ) : 2 ^ Nat.clog 2 (2 * sd + 1) ≤ 4 * sd + 1 := by
  rcases Nat.eq_zero_or_pos sd with h | h
  · subst h; simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * sd + 1) (by omega)
    have h2 := Nat.clog_pos (b := 2) (by norm_num) (show 1 < 2 * sd + 1 by omega)
    have : 2 ^ Nat.clog 2 (2 * sd + 1) = 2 * 2 ^ (Nat.clog 2 (2 * sd + 1)).pred := by
      rw [← pow_succ']; congr 1; rw [Nat.pred_eq_sub_one]; omega
    omega

theorem kstar_ge (sd : ℕ) : 2 * sd + 1 ≤ 2 ^ Nat.clog 2 (2 * sd + 1) := Nat.le_pow_clog (by norm_num) _

theorem kstar_lt (sd i : ℕ) (hi : i < Nat.clog 2 (2 * sd + 1)) : 2 ^ i < 2 * sd + 1 :=
  (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi

theorem capped_iff (b sd s : ℕ) :
    2 ^ min b (Nat.clog 2 (2 * sd + 1)) * s ≤ 2 * sd ↔ 2 ^ b * s ≤ 2 * sd := by
  rcases le_total b (Nat.clog 2 (2 * sd + 1)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 := kstar_ge sd
    have h2 : 2 ^ Nat.clog 2 (2 * sd + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs; simp
    · constructor <;> intro h3 <;> nlinarith

def shPre : Stmt :=
  .set 6 (k 1) ;; twoMLoop 6 1 ;;
  .set 8 (k 0) ;; .set 9 (k 1) ;;
  .while (v 9 <' k 2 *' v 5 +' k 1) (.set 9 (v 9 *' k 2) ;; .set 8 (v 8 +' k 1)) ;;
  .ite (v 2 <' v 8) (.set 8 (v 2)) .skip ;;
  .set 7 (k 1) ;;
  forL 19 (k 0) (v 8) (.set 7 (v 7 *' k 2))

theorem shPre_spec {lim : Limits} {P : Program} {d : ℕ} (n K b p q sd : ℕ) (mem : ℕ → ℤ)
    (hK : K = 8 * bigM n) (hsd : sd ≤ n * n)
    (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word) (hW2 : 8 * (n : ℤ) * n + 8 ≤ lim.word) :
    Ends lim P d shPre ⟨frame (stdArgs n K b p q ++ [(sd : ℤ)]), mem⟩ (70 * n + 100)
      (fun σ' => σ'.loc 0 = n ∧ σ'.loc 1 = K ∧ σ'.loc 5 = sd ∧
        σ'.loc 6 = ((2 * bigM n : ℕ) : ℤ) ∧
        σ'.loc 7 = ((2 ^ min b (Nat.clog 2 (2 * sd + 1)) : ℕ) : ℤ) ∧ σ'.mem = mem) := by
  set ks := Nat.clog 2 (2 * sd + 1) with hks
  have hksn := kstar_le n sd hsd
  have hksp := kstar_pow sd
  have hksp' : (((2 ^ ks : ℕ)) : ℤ) ≤ 4 * sd + 1 := by exact_mod_cast hksp
  have hsd' : (sd : ℤ) ≤ n * n := by exact_mod_cast hsd
  have hMle := bigM_le n
  have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast hMle
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hcl := clog_le_n n
  set σ0 : State := ⟨frame (stdArgs n K b p q ++ [(sd : ℤ)]), mem⟩ with hσ0
  have i0 : σ0.loc 0 = n := by simp [σ0, frame, stdArgs]
  have i1 : σ0.loc 1 = K := by simp [σ0, frame, stdArgs]
  have i2 : σ0.loc 2 = b := by simp [σ0, frame, stdArgs]
  have i5 : σ0.loc 5 = sd := by simp [σ0, frame, stdArgs]
  unfold shPre
  refine setVB 1 (by simp) (by simp; linarith) (by simp) ?_
  refine Ends.seqB (T₁ := 10 * (n + 2) + 6) (by simp; omega) ?_
  refine Ends.mono (twoMLoop_spec 6 1 (by decide) n (by simp) (by simp [i1, hK])
    (by push_cast; linarith)) (by omega) ?_
  rintro _ rfl
  set σ1 := (σ0.setv 6 1).setv 6 ((2 * bigM n : ℕ) : ℤ) with hσ1
  refine setVB 0 (by simp) (by simp; linarith) (by simp; omega) ?_
  refine setVB 1 (by simp) (by simp; linarith) (by simp; omega) ?_
  set σ2 := (σ1.setv 8 0).setv 9 1 with hσ2
  have j5 : σ2.loc 5 = sd := by simp [σ2, σ1, i5]
  refine Ends.whileB (I := fun i σ => σ = (σ2.setv 9 ((2 ^ i : ℕ) : ℤ)).setv 8 i) ks 8 ?_
    (by simp; omega) ?_ ?_
  · simp only [pow_zero, Nat.cast_one, Nat.cast_zero]
    rw [setv_comm _ 9 8 _ _ (by decide)]
    simp [σ2, setv_setv, setv_self]
    rw [setv_comm _ 8 9 _ _ (by decide), setv_setv, setv_comm _ 9 8 _ _ (by decide), setv_setv]
  · rintro i σ hi rfl
    have e1 : ((2 ^ i : ℕ) : ℤ) < 2 * sd + 1 := by exact_mod_cast kstar_lt sd i hi
    have e2 : (i : ℤ) < 2 * n + 1 := by exact_mod_cast (show i < 2 * n + 1 by omega)
    push_cast at e1
    have e3 : (0:ℤ) < 2 ^ i := by positivity
    refine ⟨⟨trivial, ⟨⟨by simp; linarith, trivial, ?_⟩, by simp; linarith, ?_⟩⟩, ?_, ?_⟩
    · simp [j5, abs_le]; first | linarith | exact ⟨by linarith, by linarith⟩
    · simp [j5, abs_le]; first | linarith | exact ⟨by linarith, by linarith⟩
    · simp [j5]; linarith
    · refine Ends.setB ⟨trivial, by simp; linarith, ?_⟩ (by simp) ?_
      · simp [abs_le]; first | linarith | exact ⟨by linarith, by linarith⟩
      · refine Ends.setL ⟨trivial, by simp; linarith, ?_⟩ (by simp) ?_
        · simp [abs_le]; first | linarith | exact ⟨by linarith, by linarith⟩
        · simp only [Expr.val, Op.eval, State.setv_loc, Function.update_apply]
          simp only [show (8:ℕ) ≠ 9 from by decide, if_true, if_false,
            show (9:ℕ) ≠ 8 from by decide]
          rw [setv_comm _ 8 9 _ _ (by decide), setv_setv, setv_setv]
          apply setv2_eq <;> push_cast <;> ring
  · rintro σ rfl
    have e1 : 2 * sd + 1 ≤ 2 ^ ks := kstar_ge sd
    have e1' : (2 * sd + 1 : ℤ) ≤ ((2 ^ ks : ℕ) : ℤ) := by exact_mod_cast e1
    push_cast at e1' hksp'
    refine ⟨⟨trivial, ⟨⟨by simp; linarith, trivial, ?_⟩, by simp; linarith, ?_⟩⟩, ?_, ?_⟩
    · simp [j5, abs_le]; first | linarith | exact ⟨by linarith, by linarith⟩
    · simp [j5, abs_le]; first | linarith | exact ⟨by linarith, by linarith⟩
    · simp [j5]; linarith
    set σ3 := (σ2.setv 9 ((2 ^ ks : ℕ) : ℤ)).setv 8 ks with hσ3
    have k2 : σ3.loc 2 = b := by simp [σ3, σ2, σ1, i2]
    have k8 : σ3.loc 8 = ks := by simp [σ3]
    have hb0 : (0:ℤ) ≤ b := by positivity
    refine Ends.seqB (T₁ := 6) (by simp; omega) ?_
    refine Ends.mono (Q := fun σ' => σ' = σ3.setv 8 ((min b ks : ℕ) : ℤ)) ?_ le_rfl ?_
    · refine Ends.iteL ⟨trivial, trivial⟩ (by simp) ?_ ?_
      · intro hc
        simp only [Cond.Holds, Expr.val, k2, k8] at hc
        have hc' : b < ks := by exact_mod_cast hc
        refine Ends.setL trivial (by simp) ?_
        simp [k2, min_eq_left hc'.le]
      · intro hc
        simp only [Cond.Holds, Expr.val, k2, k8, not_lt] at hc
        have hc' : ks ≤ b := by exact_mod_cast hc
        refine Ends.skip' ?_
        rw [min_eq_right hc', ← k8, setv_self]
    rintro _ rfl
    set t := min b ks with ht
    have htk : t ≤ ks := min_le_right _ _
    have htp : 2 ^ t ≤ 2 ^ ks := Nat.pow_le_pow_right (by norm_num) htk
    have htp' : ((2 ^ t : ℕ) : ℤ) ≤ 4 * sd + 1 := by
      have : ((2 ^ t : ℕ) : ℤ) ≤ ((2 ^ ks : ℕ) : ℤ) := by exact_mod_cast htp
      push_cast at this ⊢; linarith
    refine setVB 1 (by simp) (by simp; linarith) (by simp; omega) ?_
    set σ4 := (σ3.setv 8 (t : ℤ)).setv 7 1 with hσ4
    have l8 : σ4.loc 8 = t := by simp [σ4]
    refine Ends.forL' (I := fun j σ => σ = (σ4.setv 7 ((2 ^ j : ℕ) : ℤ)).setv 19 j)
      0 t 4 (by simp; linarith) (by simp) (Nat.zero_le _) (by
        have : (t : ℤ) ≤ 2 * n + 1 := by exact_mod_cast (show t ≤ 2 * n + 1 by omega)
        linarith) ?_ ?_ ?_ (by simp [forOv]; omega) ?_
    · simp only [pow_zero, Nat.cast_one, Nat.cast_zero]
      congr 1
      have : σ4.loc 7 = 1 := by simp [σ4]
      rw [← this, setv_self]
    · rintro j σ - - rfl
      exact ⟨by simp, trivial, by simp [l8]⟩
    · rintro j σ - hj rfl
      have hjp : 2 ^ j ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hj.le
      have hjp' : ((2 ^ j : ℕ) : ℤ) * 2 ≤ 4 * sd + 1 := by
        have h2 : 2 ^ (j + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hj
        have : ((2 ^ (j + 1) : ℕ) : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) := by exact_mod_cast h2
        push_cast at this htp' ⊢; rw [pow_succ] at this; linarith
      have e3 : (0:ℤ) < ((2 ^ j : ℕ) : ℤ) := by positivity
      refine Ends.setL ⟨trivial, by simp; linarith, ?_⟩ (by simp) ?_
      · simp [abs_le]; push_cast at hjp' e3
        first | linarith | exact ⟨by linarith, by linarith⟩
      · refine ⟨by simp, ?_⟩
        simp only [Expr.val, Op.eval, State.setv_loc, Function.update_apply]
        simp only [show (7:ℕ) ≠ 19 from by decide, if_true, if_false]
        rw [setv_comm _ 19 7 _ _ (by decide), setv_setv, setv_setv]
        apply setv2_eq <;> push_cast <;> ring
    · rintro σ rfl
      refine ⟨by simp [σ4, σ3, σ2, σ1, i0], by simp [σ4, σ3, σ2, σ1, i1],
        by simp [σ4, σ3, σ2, σ1, i5], by simp [σ4, σ3, σ2, σ1], by simp, by simp [σ4, σ3, σ2, σ1, σ0]⟩

section ShiftLoops
variable {n : ℕ}

def resF (ρ : RankRep n) (b θ : ℕ) (w : Fin n) : ℤ :=
  ((ρ.l w : ℤ) - (θ : ℤ) + 2 * bigM n) % (homeLen (⟨ρ, b, 0⟩ : Setup n) w : ℤ)

def MemR (mem : ℕ → ℤ) (f : Fin n → ℤ) (m : ℕ → ℤ) : Prop :=
  (∀ w : Fin n, m (vb n 7 + w) = f w) ∧ (∀ a, a < vb n 7 ∨ vb n 7 + n ≤ a → m a = mem a)

noncomputable def psum (ρ : RankRep n) (b θ j : ℕ) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n => (w : ℕ) < j ∧ Rejected (⟨ρ, b, θ⟩ : Setup n) w),
    ρ.graph.degree w

theorem psum_zero (ρ : RankRep n) (b θ : ℕ) : psum ρ b θ 0 = 0 := by
  simp [psum]

theorem psum_succ (ρ : RankRep n) (b θ j : ℕ) (hj : j < n) :
    psum ρ b θ (j + 1) = psum ρ b θ j +
      (if Rejected (⟨ρ, b, θ⟩ : Setup n) ⟨j, hj⟩ then ρ.graph.degree ⟨j, hj⟩ else 0) := by
  unfold psum
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ w : Fin n, (if (w : ℕ) < j + 1 ∧ Rejected (⟨ρ, b, θ⟩ : Setup n) w then
      ρ.graph.degree w else 0) =
      (if (w : ℕ) < j ∧ Rejected (⟨ρ, b, θ⟩ : Setup n) w then ρ.graph.degree w else 0) +
      (if w = ⟨j, hj⟩ then (if Rejected (⟨ρ, b, θ⟩ : Setup n) w then ρ.graph.degree w else 0)
        else 0) := by
    intro w
    by_cases h1 : (w : ℕ) = j
    · have : w = ⟨j, hj⟩ := Fin.ext h1
      subst this; simp
    · have : w ≠ ⟨j, hj⟩ := fun h => h1 (by rw [h])
      simp only [this, if_false, add_zero]
      congr 1; apply propext; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
  rw [Finset.sum_congr rfl (fun w _ => this w), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem psum_le (ρ : RankRep n) (b θ j : ℕ) : psum ρ b θ j ≤ ∑ v, ρ.graph.degree v :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem psum_n (ρ : RankRep n) (b θ : ℕ) :
    psum ρ b θ n = ∑ v ∈ Z (⟨ρ, b, θ⟩ : Setup n), ρ.graph.degree v := by
  unfold psum Z
  congr 1; ext w; simp [w.2]

theorem good_iff (ρ : RankRep n) (b θ : ℕ) :
    GoodShift (⟨ρ, b, θ⟩ : Setup n) ↔
      2 ^ min b (Nat.clog 2 (2 * (∑ v, ρ.graph.degree v) + 1)) * psum ρ b θ n ≤
        2 * ∑ v, ρ.graph.degree v := by
  rw [capped_iff, psum_n, SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold GoodShift
  have : 2 * (2 * ρ.graph.edgeFinset.card) = 4 * ρ.graph.edgeFinset.card := by ring
  rw [this]

end ShiftLoops

section ShiftLoops2
variable {n : ℕ}

theorem vb_lt7 (n i w : ℕ) (hi : i < 7) (hw : w < n) : vb n i + w < vb n 7 := by
  unfold vb; nlinarith

theorem shInit_spec {lim : Limits} {P : Program} {d : ℕ}
    (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (ρ : RankRep n) (b : ℕ) (σ : State)
    (h0 : σ.loc 0 = n) (h6 : σ.loc 6 = ((2 * bigM n : ℕ) : ℤ))
    (a0 : ArrF σ.mem (vb n 0) (fun v => (ρ.l v : ℤ)))
    (a5 : ArrF σ.mem (vb n 5) (fun v => (homeLen (⟨ρ, b, 0⟩ : Setup n) v : ℤ))) :
    Ends lim P d (forL 13 (k 0) (v 0) shInitV) σ (100 * n * n + 70 * n + 10)
      (fun σ' => (∀ x, Keep x → x ≠ 13 → σ'.loc x = σ.loc x) ∧
        MemR σ.mem (resF ρ b 0) σ'.mem) := by
  have hn0 : (0 : ℤ) ≤ n := by positivity
  refine Ends.forL' (I := fun j σ' => (∀ x, Keep x → x ≠ 13 → σ'.loc x = σ.loc x) ∧
      σ'.loc 13 = j ∧ (∀ w : Fin n, (w : ℕ) < j → σ'.mem (vb n 7 + w) = resF ρ b 0 w) ∧
      (∀ a, a < vb n 7 ∨ vb n 7 + n ≤ a → σ'.mem a = σ.mem a))
    0 n (100 * n + 60) (by simp; linarith) (by simp) (Nat.zero_le _) (by linarith) ?_ ?_ ?_
    (by simp [forOv]; nlinarith) ?_
  · refine ⟨fun x _ hx => by simp [hx], by simp, fun w hw => absurd hw (by omega),
      fun a _ => by simp⟩
  · rintro j σ' - - ⟨hk, h13, -, -⟩
    exact ⟨h13, trivial, by simp [hk 0 (by unfold Keep; omega) (by decide), h0]⟩
  · rintro j σ' - hj ⟨hk, h13, hdone, hfr⟩
    have g0 : σ'.loc 0 = n := by rw [hk 0 (by unfold Keep; omega) (by decide), h0]
    have g6 : σ'.loc 6 = ((2 * bigM n : ℕ) : ℤ) := by
      rw [hk 6 (by unfold Keep; omega) (by decide), h6]
    refine Ends.mono (shInitV_spec hS hW σ' ⟨j, hj⟩ (ρ.l ⟨j, hj⟩) (homeLen (⟨ρ, b, 0⟩ : Setup n) ⟨j, hj⟩)
      (by have := r_le ρ ⟨j, hj⟩; have := ρ.lt ⟨j, hj⟩; omega) (homeLen_pos _ _) g0 g6 h13
      (by rw [hfr _ (Or.inl (vb_lt7 n 0 j (by norm_num) hj))]; exact a0 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (vb_lt7 n 5 j (by norm_num) hj))]; exact a5 ⟨j, hj⟩)) le_rfl ?_
    rintro σ'' ⟨hk', hm⟩
    refine ⟨by rw [hk' 13 (by unfold Keep; omega), h13], fun x hx hx13 => ?_, by simp, ?_, ?_⟩
    · simp [hx13, hk' x hx, hk x hx hx13]
    · intro w hw
      simp only [State.setv_mem, hm, Function.update_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw' | hw'
      · rw [if_neg (by omega)]; exact hdone w hw'
      · obtain rfl : w = ⟨j, hj⟩ := Fin.ext hw'
        simp [resF]
    · intro a ha
      simp only [State.setv_mem, hm, Function.update_apply]
      rw [if_neg (by omega)]; exact hfr a ha
  · rintro σ' ⟨hk, -, hdone, hfr⟩
    exact ⟨fun x hx hx13 => hk x hx hx13, fun w => hdone w w.2, hfr⟩

theorem shSum_spec {lim : Limits} {P : Program} {d : ℕ}
    (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (hW3 : (n : ℤ) * n + n ≤ lim.word)
    (ρ : RankRep n) (b i : ℕ) (hb : 4 ≤ b) (hi : i < 2 * bigM n) (K : ℕ) (hK : K = 8 * bigM n)
    (σ : State) (mem : ℕ → ℤ)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h12 : σ.loc 12 = 0)
    (hm : MemR mem (resF ρ b i) σ.mem)
    (a2 : ArrF mem (vb n 2) (fun v => (ρ.graph.degree v : ℤ)))
    (a3 : ArrF mem (vb n 3) (fun v => (rankLen (⟨ρ, b, 0⟩ : Setup n) v : ℤ)))
    (a5 : ArrF mem (vb n 5) (fun v => (homeLen (⟨ρ, b, 0⟩ : Setup n) v : ℤ))) :
    Ends lim P d (forL 13 (k 0) (v 0) shSumV) σ (68 * n + 10)
      (fun σ' => (∀ x, Keep x → x ≠ 12 → x ≠ 13 → σ'.loc x = σ.loc x) ∧
        σ'.loc 12 = (psum ρ b i n : ℤ) ∧ σ'.mem = σ.mem) := by
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsd := sum_deg_le ρ
  refine Ends.forL' (I := fun j σ' => (∀ x, Keep x → x ≠ 12 → x ≠ 13 → σ'.loc x = σ.loc x) ∧
      σ'.loc 13 = j ∧ σ'.loc 12 = (psum ρ b i j : ℤ) ∧ σ'.mem = σ.mem)
    0 n 60 (by simp; linarith) (by simp) (Nat.zero_le _) (by linarith) ?_ ?_ ?_
    (by simp [forOv]; omega) ?_
  · refine ⟨fun x _ _ hx => by simp [hx], by simp, by simp [h12, psum_zero], by simp⟩
  · rintro j σ' - - ⟨hk, h13, -, -⟩
    exact ⟨h13, trivial, by simp [hk 0 (by unfold Keep; omega) (by decide) (by decide), h0]⟩
  · rintro j σ' - hj ⟨hk, h13, h12', hmem⟩
    have g0 : σ'.loc 0 = n := by rw [hk 0 (by unfold Keep; omega) (by decide) (by decide), h0]
    have g1 : σ'.loc 1 = K := by rw [hk 1 (by unfold Keep; omega) (by decide) (by decide), h1]
    have hfr := hm.2
    have hdeg : ρ.graph.degree ⟨j, hj⟩ < n := by
      have := SimpleGraph.degree_lt_card_verts (G := ρ.graph) ⟨j, hj⟩; simpa using this
    have hps : psum ρ b i j ≤ n * n := (psum_le ρ b i j).trans hsd
    have hps' : ((psum ρ b i j : ℕ) : ℤ) + ρ.graph.degree ⟨j, hj⟩ ≤ n * n + n := by
      have : psum ρ b i j + ρ.graph.degree ⟨j, hj⟩ ≤ n * n + n := by omega
      exact_mod_cast this
    refine Ends.mono (shSumV_spec hS hW (⟨ρ, b, i⟩ : Setup n) hb hi K hK σ' ⟨j, hj⟩
      (psum ρ b i j) (by positivity) (by simp only [Setup.G]; linarith) g0 g1 h12' h13
      (by rw [hmem, hfr _ (Or.inl (vb_lt7 n 2 j (by norm_num) hj))]; exact a2 ⟨j, hj⟩)
      (by rw [hmem, hfr _ (Or.inl (vb_lt7 n 3 j (by norm_num) hj))]; exact a3 ⟨j, hj⟩)
      (by rw [hmem, hfr _ (Or.inl (vb_lt7 n 5 j (by norm_num) hj))]; exact a5 ⟨j, hj⟩)
      (by rw [hmem, hm.1 ⟨j, hj⟩]; rfl)) le_rfl ?_
    rintro σ'' ⟨hk', hs, hm'⟩
    refine ⟨by rw [hk' 13 (by unfold Keep; omega) (by decide), h13], fun x hx hx12 hx13 => ?_,
      by simp, ?_, by simp [hm', hmem]⟩
    · simp [hx13, hk' x hx hx12, hk x hx hx12 hx13]
    · simp only [State.setv_loc, Function.update_apply, show (12:ℕ) ≠ 13 from by decide,
        if_false, hs, psum_succ ρ b i j hj]
      split_ifs <;> simp [Setup.G]
  · rintro σ' ⟨hk, -, hs, hmem⟩
    exact ⟨hk, hs, hmem⟩

theorem shUpd_spec {lim : Limits} {P : Program} {d : ℕ}
    (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (ρ : RankRep n) (b i : ℕ) (σ : State) (mem : ℕ → ℤ)
    (h0 : σ.loc 0 = n) (hm : MemR mem (resF ρ b i) σ.mem)
    (a5 : ArrF mem (vb n 5) (fun v => (homeLen (⟨ρ, b, 0⟩ : Setup n) v : ℤ))) :
    Ends lim P d (forL 13 (k 0) (v 0) shUpdV) σ (43 * n + 10)
      (fun σ' => (∀ x, Keep x → x ≠ 13 → σ'.loc x = σ.loc x) ∧
        MemR mem (resF ρ b (i + 1)) σ'.mem) := by
  have hn0 : (0 : ℤ) ≤ n := by positivity
  refine Ends.forL' (I := fun j σ' => (∀ x, Keep x → x ≠ 13 → σ'.loc x = σ.loc x) ∧
      σ'.loc 13 = j ∧
      MemR mem (fun w => if (w : ℕ) < j then resF ρ b (i + 1) w else resF ρ b i w) σ'.mem)
    0 n 35 (by simp; linarith) (by simp) (Nat.zero_le _) (by linarith) ?_ ?_ ?_
    (by simp [forOv]; omega) ?_
  · refine ⟨fun x _ hx => by simp [hx], by simp, fun w => by simpa using hm.1 w,
      fun a ha => by simpa using hm.2 a ha⟩
  · rintro j σ' - - ⟨hk, h13, -⟩
    exact ⟨h13, trivial, by simp [hk 0 (by unfold Keep; omega) (by decide), h0]⟩
  · rintro j σ' - hj ⟨hk, h13, hres, hfr⟩
    have g0 : σ'.loc 0 = n := by rw [hk 0 (by unfold Keep; omega) (by decide), h0]
    refine Ends.mono (shUpdV_spec hS hW σ' ⟨j, hj⟩ ((ρ.l ⟨j, hj⟩ : ℤ) - (i : ℤ) + 2 * bigM n)
      (homeLen (⟨ρ, b, 0⟩ : Setup n) ⟨j, hj⟩) (homeLen_pos _ _) (homeLen_le _ _) g0 h13
      (by rw [hfr _ (Or.inl (vb_lt7 n 5 j (by norm_num) hj))]; exact a5 ⟨j, hj⟩)
      (by rw [hres ⟨j, hj⟩]; simp [resF])) le_rfl ?_
    rintro σ'' ⟨hk', hm'⟩
    refine ⟨by rw [hk' 13 (by unfold Keep; omega), h13], fun x hx hx13 => ?_, by simp, ?_, ?_⟩
    · simp [hx13, hk' x hx, hk x hx hx13]
    · intro w
      simp only [State.setv_mem, hm', Function.update_apply]
      by_cases hw : (w : ℕ) = j
      · obtain rfl : w = ⟨j, hj⟩ := Fin.ext hw
        simp [resF]; congr 1; push_cast; ring
      · rw [if_neg (by omega), hres w]
        by_cases hw' : (w : ℕ) < j
        · simp [hw', show (w : ℕ) < j + 1 by omega]
        · simp [hw', show ¬ (w : ℕ) < j + 1 by omega]
    · intro a ha
      simp only [State.setv_mem, hm', Function.update_apply]
      rw [if_neg (by omega)]; exact hfr a ha
  · rintro σ' ⟨hk, -, hres, hfr⟩
    exact ⟨hk, fun w => by simpa [w.2] using hres w, hfr⟩

end ShiftLoops2

theorem ok_word {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    16 * ((n : ℤ) + 2) ^ 4 ≤ lim.word := by
  have hword := h.hword
  push_cast at hword
  have h1 : ((n : ℤ) + 2) ^ 4 ≤ ((n : ℤ) + q + 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith [show (0:ℤ) ≤ q by positivity]) 4
  have : (0 : ℤ) ≤ lim.space := by positivity
  have : (0 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by positivity
  linarith

def shRound : Stmt :=
  .set 12 (k 0) ;; forL 13 (k 0) (v 0) shSumV ;;
  .ite (v 7 *' v 12 <' k 2 *' v 5 +' k 1) (.set 11 (k 0))
    (.set 10 (v 10 +' k 1) ;; forL 13 (k 0) (v 0) shUpdV)

def ShI {n : ℕ} (ρ : RankRep n) (b K sd pw tt : ℕ) (mem : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 5 = sd ∧ σ.loc 6 = ((2 * bigM n : ℕ) : ℤ) ∧
    σ.loc 7 = pw ∧
    (i ≤ tt → σ.loc 11 = 1 ∧ σ.loc 10 = i ∧ MemR mem (resF ρ b i) σ.mem) ∧
    (i = tt + 1 → σ.loc 11 = 0 ∧ σ.loc 10 = tt ∧ MemR mem (resF ρ b tt) σ.mem)

set_option maxHeartbeats 1000000 in
theorem shRound_spec {n : ℕ} {lim : Limits} {P : Program} {d : ℕ}
    (hS : vb n 12 ≤ lim.space) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (hW4 : 16 * ((n : ℤ) + 2) ^ 4 ≤ lim.word)
    (ρ : RankRep n) (b : ℕ) (hb : 4 ≤ b) (K : ℕ) (hK : K = 8 * bigM n) (mem : ℕ → ℤ)
    (a2 : ArrF mem (vb n 2) (fun v => (ρ.graph.degree v : ℤ)))
    (a3 : ArrF mem (vb n 3) (fun v => (rankLen (⟨ρ, b, 0⟩ : Setup n) v : ℤ)))
    (a5 : ArrF mem (vb n 5) (fun v => (homeLen (⟨ρ, b, 0⟩ : Setup n) v : ℤ)))
    (i : ℕ) (hi : i ≤ thetaOf ρ b) (σ : State)
    (hI : ShI ρ b K (∑ v, ρ.graph.degree v)
      (2 ^ min b (Nat.clog 2 (2 * (∑ v, ρ.graph.degree v) + 1))) (thetaOf ρ b) mem i σ) :
    Ends lim P d shRound σ (120 * n + 40)
      (ShI ρ b K (∑ v, ρ.graph.degree v)
        (2 ^ min b (Nat.clog 2 (2 * (∑ v, ρ.graph.degree v) + 1))) (thetaOf ρ b) mem (i + 1)) := by
  set sd := ∑ v, ρ.graph.degree v with hsd
  set pw := 2 ^ min b (Nat.clog 2 (2 * sd + 1)) with hpw
  set tt := thetaOf ρ b with htt
  obtain ⟨h0, h1, h5, h6, h7, hA, -⟩ := hI
  obtain ⟨h11, h10, hm⟩ := hA hi
  obtain ⟨ht1, ht2⟩ := theta_props ρ b hb
  have hex : ∃ θ, θ < 2 * bigM n ∧ GoodShift (⟨ρ, b, θ⟩ : Setup n) := ⟨tt, ht1, ht2⟩
  have htt' : tt = Nat.find hex := by rw [htt, thetaOf, dif_pos hex]
  have hmin : ∀ j < tt, ¬ GoodShift (⟨ρ, b, j⟩ : Setup n) := by
    intro j hj hg
    rw [htt'] at hj
    exact Nat.find_min hex hj ⟨by omega, hg⟩
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsdn : sd ≤ n * n := sum_deg_le ρ
  have hsdn' : (sd : ℤ) ≤ n * n := by exact_mod_cast hsdn
  have hpw4 : pw ≤ 4 * sd + 1 :=
    (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)).trans (kstar_pow sd)
  have hpw4' : (pw : ℤ) ≤ 4 * sd + 1 := by exact_mod_cast hpw4
  have hpw0 : (0 : ℤ) ≤ pw := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW3 : (n : ℤ) * n + n ≤ lim.word := by nlinarith
  unfold shRound
  refine setVB 0 (by simp) (by simp; linarith) (by simp) ?_
  set σA := σ.setv 12 0 with hσA
  refine Ends.seqB (T₁ := 68 * n + 10) (by simp; omega) ?_
  refine Ends.mono (shSum_spec hS hW hW3 ρ b i hb (by omega) K hK σA mem
    (by simp [σA, h0]) (by simp [σA, h1]) (by simp [σA]) (by simpa [σA] using hm) a2 a3 a5)
    le_rfl ?_
  rintro σB ⟨hkB, hsB, hmB⟩
  have kB : ∀ x, Keep x → x ≠ 12 → x ≠ 13 → σB.loc x = σ.loc x := by
    intro x hx h12 h13; rw [hkB x hx h12 h13]; simp [σA, h12]
  have b0 := kB 0 (by unfold Keep; omega) (by decide) (by decide)
  have b1 := kB 1 (by unfold Keep; omega) (by decide) (by decide)
  have b5 := kB 5 (by unfold Keep; omega) (by decide) (by decide)
  have b6 := kB 6 (by unfold Keep; omega) (by decide) (by decide)
  have b7 := kB 7 (by unfold Keep; omega) (by decide) (by decide)
  have b10 := kB 10 (by unfold Keep; omega) (by decide) (by decide)
  have b11 := kB 11 (by unfold Keep; omega) (by decide) (by decide)
  have hmB' : MemR mem (resF ρ b i) σB.mem := by rw [hmB]; simpa [σA] using hm
  have hps : psum ρ b i n ≤ sd := psum_le ρ b i n
  have hps' : (psum ρ b i n : ℤ) ≤ sd := by exact_mod_cast hps
  have hps0 : (0 : ℤ) ≤ psum ρ b i n := by positivity
  have hprod : (pw : ℤ) * psum ρ b i n ≤ (4 * sd + 1) * sd := by nlinarith
  have hgood := good_iff ρ b i
  rw [← hsd, ← hpw] at hgood
  have hsd0 : (0 : ℤ) ≤ sd := by positivity
  have hb1 : (4 * (sd : ℤ) + 1) * sd ≤ (4 * (n * n) + 1) * (n * n) :=
    mul_le_mul (by linarith) hsdn' hsd0 (by positivity)
  have hb2 : (4 * ((n : ℤ) * n) + 1) * (n * n) + 4 * (n * n) + 4 ≤ 16 * ((n : ℤ) + 2) ^ 4 := by
    have e : 16 * ((n : ℤ) + 2) ^ 4 - ((4 * ((n : ℤ) * n) + 1) * (n * n) + 4 * (n * n) + 4) =
        12 * (n : ℤ) ^ 4 + 128 * n ^ 3 + 379 * n ^ 2 + 512 * n + 252 := by ring
    have : (0 : ℤ) ≤ 12 * (n : ℤ) ^ 4 + 128 * n ^ 3 + 379 * n ^ 2 + 512 * n + 252 := by positivity
    linarith
  have hprod0 : (0 : ℤ) ≤ (pw : ℤ) * psum ρ b i n := by positivity
  have hb3 : (0 : ℤ) ≤ (4 * ((n : ℤ) * n) + 1) * (n * n) := by positivity
  refine Ends.iteL ⟨⟨trivial, trivial, ?_⟩, ⟨⟨by simp; linarith, trivial, ?_⟩, by simp; linarith, ?_⟩⟩
    (by simp <;> omega) ?_ ?_
  · simp only [Expr.val, Op.eval, b7, h7, hsB, abs_le]; exact ⟨by linarith, by linarith⟩
  · simp only [Expr.val, Op.eval, b5, h5, abs_le]; push_cast; exact ⟨by linarith, by linarith⟩
  · simp only [Expr.val, Op.eval, b5, h5, abs_le]; push_cast; exact ⟨by linarith, by linarith⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, b7, h7, hsB, b5, h5, Nat.cast_ofNat, Nat.cast_one] at hc
    have hg : GoodShift (⟨ρ, b, i⟩ : Setup n) := by
      rw [hgood]; have : ((pw * psum ρ b i n : ℕ) : ℤ) < 2 * sd + 1 := by push_cast; linarith
      have := (show pw * psum ρ b i n < 2 * sd + 1 by exact_mod_cast this); omega
    have hit : i = tt := by
      by_contra hne; exact hmin i (by omega) hg
    refine Ends.setL (by simp; linarith) (by simp <;> omega) ?_
    refine ⟨by simp [b0, h0], by simp [b1, h1], by simp [b5, h5], by simp [b6, h6], by simp [b7, h7],
      fun h => absurd h (by omega), fun _ => ⟨by simp, by simp [b10, h10, hit], ?_⟩⟩
    simpa [← hit] using hmB'
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, b7, h7, hsB, b5, h5, not_lt, Nat.cast_ofNat, Nat.cast_one] at hc
    have hg : ¬ GoodShift (⟨ρ, b, i⟩ : Setup n) := by
      rw [hgood]; intro h
      have : ((pw * psum ρ b i n : ℕ) : ℤ) ≤ 2 * sd := by exact_mod_cast h
      push_cast at this; linarith
    have hit : i < tt := by
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact h
      · exact absurd (h ▸ ht2) hg
    refine setVB ((i : ℤ) + 1) (by simp [b10, h10]) ⟨trivial, by simp; linarith, by
      simp only [Expr.val, Op.eval, b10, h10, abs_le]; push_cast
      have := theta_props ρ b hb
      have : (tt : ℤ) < 2 * bigM n := by exact_mod_cast ht1
      have : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast bigM_le n
      have : (i : ℤ) < tt := by exact_mod_cast hit
      exact ⟨by linarith, by linarith⟩⟩
      (by simp <;> omega) ?_
    set σC := σB.setv 10 ((i : ℤ) + 1) with hσC
    refine Ends.mono (shUpd_spec hS hW ρ b i σC mem (by simp [σC, b0, h0]) (by simpa [σC] using hmB')
      a5) (by simp <;> omega) ?_
    rintro σD ⟨hkD, hmD⟩
    have kD : ∀ x, Keep x → x ≠ 13 → x ≠ 10 → x ≠ 12 → σD.loc x = σ.loc x := by
      intro x hx h13 h10' h12; rw [hkD x hx h13]; simp [σC, h10', kB x hx h12 h13]
    refine ⟨by rw [kD 0 (by unfold Keep; omega) (by decide) (by decide) (by decide), h0],
      by rw [kD 1 (by unfold Keep; omega) (by decide) (by decide) (by decide), h1],
      by rw [kD 5 (by unfold Keep; omega) (by decide) (by decide) (by decide), h5],
      by rw [kD 6 (by unfold Keep; omega) (by decide) (by decide) (by decide), h6],
      by rw [kD 7 (by unfold Keep; omega) (by decide) (by decide) (by decide), h7],
      fun _ => ⟨by rw [kD 11 (by unfold Keep; omega) (by decide) (by decide) (by decide), h11],
        by rw [hkD 10 (by unfold Keep; omega) (by decide)]; simp [σC], hmD⟩,
      fun h => absurd h (by omega)⟩

section AnchorMath
variable {n : ℕ}

def LL4 (n : ℕ) : ℕ := Nat.clog 2 (2 * n + 1) + 2

theorem four_M (n : ℕ) : 4 * bigM n = 2 ^ LL4 n := by
  rw [bigM_eq, LL4, pow_add]; ring

theorem log_four_M (n : ℕ) : Nat.log 2 (4 * bigM n) = LL4 n := by
  rw [four_M, Nat.log_pow (by norm_num)]

theorem LL4_le (n : ℕ) : LL4 n ≤ n + 3 := by unfold LL4; have := clog_le_n n; omega

theorem homeLen_pow (S : Setup n) (v : Fin n) :
    ∃ dd, homeLen S v = 2 ^ dd ∧ dd ≤ LL4 n := by
  unfold homeLen scale
  rw [four_M, ← pow_add]
  refine ⟨min (LL4 n) (Nat.log 2 (rankLen S v) + S.b), ?_, min_le_left _ _⟩
  rcases le_total (LL4 n) (Nat.log 2 (rankLen S v) + S.b) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by norm_num) h)]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right (by norm_num) h)]

theorem home_eq (S : Setup n) (v : Fin n) :
    home S v = 4 * bigM n / homeLen S v +
      ((sl S v + 2 * (bigM n : ℤ)) / (homeLen S v : ℤ)).toNat := by
  obtain ⟨dd, hd, hdl⟩ := homeLen_pow S v
  unfold home
  rw [log_four_M, hd, Nat.log_pow (by norm_num), four_M, Nat.pow_div hdl (by norm_num)]

theorem home_cell (S : Setup n) (hθ : S.θ < 2 * bigM n) (v : Fin n) :
    1 ≤ home S v ∧ home S v < 8 * bigM n := by
  obtain ⟨dd, hd, hdl⟩ := homeLen_pow S v
  rw [home_eq]
  set E := 4 * bigM n / homeLen S v with hE
  have hE' : E = 2 ^ (LL4 n - dd) := by rw [hE, four_M, hd, Nat.pow_div hdl (by norm_num)]
  have hDE : homeLen S v * E = 4 * bigM n := by
    rw [hE', hd, four_M, ← pow_add]; congr 1; omega
  have hE1 : 1 ≤ E := by rw [hE']; exact Nat.one_le_two_pow
  have hEle : E ≤ 4 * bigM n := by
    rw [← hDE]; have := homeLen_pos S v; nlinarith
  set X := sl S v + 2 * (bigM n : ℤ) with hX
  have hl1 := l_ge S.ρ v
  have hl2 : S.ρ.l v ≤ 2 * n := by have := r_le S.ρ v; have := S.ρ.lt v; omega
  have hMge := bigM_ge n
  have hX0 : 0 ≤ X := by
    simp only [X, sl]; have : (S.θ : ℤ) < 2 * bigM n := by exact_mod_cast hθ
    linarith [show (1:ℤ) ≤ S.ρ.l v by exact_mod_cast hl1]
  have hX1 : X < 4 * bigM n := by
    simp only [X, sl]
    have : (S.ρ.l v : ℤ) ≤ 2 * n := by exact_mod_cast hl2
    have : (2 * n + 1 : ℤ) ≤ bigM n := by exact_mod_cast hMge
    linarith [show (0:ℤ) ≤ S.θ by positivity]
  have hD : (0 : ℤ) < homeLen S v := by exact_mod_cast homeLen_pos S v
  have hq0 : 0 ≤ X / homeLen S v := Int.ediv_nonneg hX0 hD.le
  have hq1 : X / homeLen S v < E := by
    rw [Int.ediv_lt_iff_lt_mul hD]
    have : ((homeLen S v * E : ℕ) : ℤ) = 4 * bigM n := by rw [hDE]; push_cast; ring
    push_cast at this; linarith
  have : (X / homeLen S v).toNat < E := by omega
  constructor <;> omega

noncomputable def stepC (n : ℕ) (a b : ℤ) (C : ℕ) : ℕ :=
  if 2 ≤ cellLen n C ∧ CellContains n (2 * C) a b then 2 * C
  else if 2 ≤ cellLen n C ∧ CellContains n (2 * C + 1) a b then 2 * C + 1 else C

theorem descend_iter (a b : ℤ) : ∀ (f C : ℕ), descend n a b f C = (stepC n a b)^[f] C := by
  intro f
  induction f with
  | zero => intro C; rfl
  | succ f ih =>
    intro C
    rw [Function.iterate_succ_apply]
    simp only [descend]
    by_cases h1 : 2 ≤ cellLen n C ∧ CellContains n (2 * C) a b
    · rw [if_pos h1, ih]; unfold stepC; rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : 2 ≤ cellLen n C ∧ CellContains n (2 * C + 1) a b
      · rw [if_pos h2, ih]; unfold stepC; rw [if_neg h1, if_pos h2]
      · rw [if_neg h2]
        have : stepC n a b C = C := by unfold stepC; rw [if_neg h1, if_neg h2]
        rw [this, Function.iterate_fixed this]

theorem len_ge2_lt (C : ℕ) (h : 2 ≤ cellLen n C) : C < 4 * bigM n := by
  by_contra hc
  push_neg at hc
  unfold cellLen cellDepth at h
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) C
  rw [Nat.succ_eq_add_one, pow_succ] at h1
  have h2 : 4 * bigM n / 2 ^ Nat.log 2 C < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  omega

theorem stepC_cell (a b : ℤ) (C : ℕ) (h1 : 1 ≤ C) (h2 : C < 8 * bigM n) :
    1 ≤ stepC n a b C ∧ stepC n a b C < 8 * bigM n := by
  unfold stepC
  split_ifs with c1 c2
  · have := len_ge2_lt C c1.1; omega
  · have := len_ge2_lt C c2.1; omega
  · omega

theorem iter_cell (a b : ℤ) (C : ℕ) (h1 : 1 ≤ C) (h2 : C < 8 * bigM n) :
    ∀ j, 1 ≤ (stepC n a b)^[j] C ∧ (stepC n a b)^[j] C < 8 * bigM n := by
  intro j
  induction j with
  | zero => exact ⟨h1, h2⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact stepC_cell a b _ ih.1 ih.2

theorem cell_bounds (C : ℕ) (hC : 1 ≤ C) :
    -2 * (bigM n : ℤ) ≤ cellLo n C ∧ cellLo n C ≤ 2 * (bigM n : ℤ) ∧ cellLen n C ≤ 4 * bigM n := by
  unfold cellLo cellLen cellDepth
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) C
  have h2 := Nat.pow_log_le_self 2 (show C ≠ 0 by omega)
  set d := Nat.log 2 C
  rw [Nat.succ_eq_add_one, pow_succ] at h1
  set y := 4 * bigM n / 2 ^ d with hy
  set x := C - 2 ^ d with hx
  have h3 : x * y ≤ 4 * bigM n :=
    (Nat.mul_le_mul_right _ (show x ≤ 2 ^ d by omega)).trans (Nat.mul_div_le _ _)
  have h3' : ((x * y : ℕ) : ℤ) ≤ ((4 * bigM n : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast at h3'
  refine ⟨?_, ?_, Nat.div_le_self _ _⟩
  · have : (0:ℤ) ≤ (x : ℤ) * (y : ℤ) := by positivity
    linarith
  · linarith

end AnchorMath

def cadr (j : ℕ) (e : Expr) : Expr := k 3 +' k 29 *' v 0 +' k j *' v 1 +' e

@[simp] theorem cadr_cost (j : ℕ) (e : Expr) : (cadr j e).cost = e.cost + 10 := by
  simp [cadr]; omega

theorem cadr_spec {lim : Limits} (σ : State) (j n K C : ℕ) (e : Expr) (h0 : σ.loc 0 = n)
    (h1 : σ.loc 1 = K) (he : e.val σ = C) (hes : e.Safe lim σ) (hC : C < K) (hj : j ≤ 1)
    (hS : cb n K 2 ≤ lim.space) (hW : (lim.space : ℤ) + 32 ≤ lim.word) :
    (cadr j e).Safe lim σ ∧ (cadr j e).val σ = ((cb n K j + C : ℕ) : ℤ) ∧
      cb n K j + C < lim.space ∧ (cadr j e).cost = e.cost + 10 := by
  have hb : cb n K j + C < cb n K 2 := by unfold cb; nlinarith
  have hb' : ((cb n K 2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hS
  have hj' : ((j : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hj
  have hC' : ((C : ℕ) : ℤ) < K := by exact_mod_cast hC
  unfold cb at hb'; push_cast at hb'
  refine ⟨?_, ?_, by omega, by simp⟩
  · have : (0:ℤ) ≤ n := by positivity
    have : (0:ℤ) ≤ K := by positivity
    have : (0:ℤ) ≤ j := by positivity
    have : (0:ℤ) ≤ C := by positivity
    simp only [cadr, Expr.Safe, Expr.val, Op.eval, h0, h1, he, Nat.cast_ofNat]
    refine ⟨⟨⟨?_, ⟨?_, trivial, ?_⟩, ?_⟩, ⟨?_, trivial, ?_⟩, ?_⟩, hes, ?_⟩
    all_goals first
      | linarith
      | (rw [abs_le]; constructor <;> nlinarith)
  · simp [cadr, h0, h1, he, cb]; try ring

def chk1 : Stmt :=
  .set 22 (v 21 +' k 1) ;;
  .set 20 (M (cadr 0 (v 22))) ;; .set 19 (M (cadr 1 (v 22))) ;;
  .ite (v 20 <' v 17) (.ite (v 18 <' v 20 +' v 19) (.set 15 (v 22)) .skip) .skip

def anStep : Stmt :=
  .set 19 (M (cadr 1 (v 15))) ;;
  .ite (k 1 <' v 19)
    (.set 21 (v 15 +' v 15) ;;
     .set 20 (M (cadr 0 (v 21))) ;; .set 19 (M (cadr 1 (v 21))) ;;
     .ite (v 20 <' v 17) (.ite (v 18 <' v 20 +' v 19) (.set 15 (v 21)) chk1) chk1)
    .skip

def AK (x : ℕ) : Prop := x ≠ 15 ∧ x ≠ 19 ∧ x ≠ 20 ∧ x ≠ 21 ∧ x ≠ 22

section Descent
variable {n : ℕ}

theorem chk1_spec {lim : Limits} {P : Program} {d : ℕ} (K : ℕ) (hK : K = 8 * bigM n)
    (hS : cb n K 2 ≤ lim.space) (hW : (lim.space : ℤ) + 32 ≤ lim.word)
    (hW2 : 16 * (bigM n : ℤ) ≤ lim.word)
    (σ : State) (a b : ℤ) (C : ℕ) (hC1 : 1 ≤ C) (hC2 : C < K)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h15 : σ.loc 15 = C) (h17 : σ.loc 17 = a)
    (h18 : σ.loc 18 = b) (h21 : σ.loc 21 = ((2 * C : ℕ) : ℤ))
    (hlen : 2 ≤ cellLen n C) (hno : ¬ CellContains n (2 * C) a b)
    (m0 : ArrC σ.mem (cb n K 0) K (fun C => cellLo n C))
    (m1 : ArrC σ.mem (cb n K 1) K (fun C => (cellLen n C : ℤ))) :
    Ends lim P d chk1 σ 50 (fun σ' => (∀ x, AK x → σ'.loc x = σ.loc x) ∧
      σ'.loc 15 = stepC n a b C ∧ σ'.mem = σ.mem) := by
  have hC4 := len_ge2_lt C hlen
  have hc2 : 2 * C + 1 < K := by omega
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  obtain ⟨lo1, lo2, -⟩ := cell_bounds (n := n) (2 * C + 1) (by omega)
  have len3 := (cell_bounds (n := n) (2 * C + 1) (by omega)).2.2
  have len3' : (cellLen n (2 * C + 1) : ℤ) ≤ 4 * bigM n := by exact_mod_cast len3
  have hM0 : (0 : ℤ) ≤ bigM n := by positivity
  unfold chk1
  refine setVB (((2 * C + 1 : ℕ) : ℤ)) (by simp [h21]) ⟨trivial, by simp; linarith, by
    simp [h21, abs_le]; push_cast
    have : ((2 * C + 1 : ℕ) : ℤ) < K := by exact_mod_cast hc2
    have : ((K : ℕ) : ℤ) ≤ lim.space := by
      have : K ≤ cb n K 2 := by unfold cb; omega
      exact_mod_cast this.trans hS
    push_cast at this; constructor <;> linarith⟩ (by simp) ?_
  set σ1 := σ.setv 22 ((2 * C + 1 : ℕ) : ℤ) with hσ1
  obtain ⟨as, av, an, ac⟩ := cadr_spec σ1 0 n K (2 * C + 1) (v 22) (by simp [σ1, h0])
    (by simp [σ1, h1]) (by simp [σ1]) trivial hc2 (by norm_num) hS hW
  refine setVB (cellLo n (2 * C + 1)) (by rw [load_val _ _ _ av]; simpa [σ1] using m0 _ (by omega) hc2)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ2 := σ1.setv 20 (cellLo n (2 * C + 1)) with hσ2
  obtain ⟨as, av, an, ac⟩ := cadr_spec σ2 1 n K (2 * C + 1) (v 22) (by simp [σ2, σ1, h0])
    (by simp [σ2, σ1, h1]) (by simp [σ2, σ1]) trivial hc2 (by norm_num) hS hW
  refine setVB (cellLen n (2 * C + 1) : ℤ) (by rw [load_val _ _ _ av]; simpa [σ2, σ1] using m1 _ (by omega) hc2)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ3 := σ2.setv 19 (cellLen n (2 * C + 1) : ℤ) with hσ3
  have f20 : σ3.loc 20 = cellLo n (2 * C + 1) := by simp [σ3, σ2]
  have f19 : σ3.loc 19 = cellLen n (2 * C + 1) := by simp [σ3]
  have f17 : σ3.loc 17 = a := by simp [σ3, σ2, σ1, h17]
  have f18 : σ3.loc 18 = b := by simp [σ3, σ2, σ1, h18]
  have f22 : σ3.loc 22 = ((2 * C + 1 : ℕ) : ℤ) := by simp [σ3, σ2, σ1]
  have keep3 : ∀ x, AK x → σ3.loc x = σ.loc x := by
    rintro x ⟨a1, a2, a3, a4, a5⟩; simp [σ3, σ2, σ1, a2, a3, a5]
  have mem3 : σ3.mem = σ.mem := by simp [σ3, σ2, σ1]
  have stay : ¬ CellContains n (2 * C + 1) a b → stepC n a b C = C := by
    intro h; unfold stepC; rw [if_neg (fun h' => hno h'.2), if_neg (fun h' => h h'.2)]
  have post_skip : ¬ CellContains n (2 * C + 1) a b → ∀ T, Ends lim P d .skip σ3 T
      (fun σ' => (∀ x, AK x → σ'.loc x = σ.loc x) ∧ σ'.loc 15 = stepC n a b C ∧ σ'.mem = σ.mem) :=
    fun h T => Ends.skip' ⟨keep3, by rw [stay h]; simp [σ3, σ2, σ1, h15], mem3⟩
  refine Ends.iteL ⟨trivial, trivial⟩ (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, f20, f17] at hc
    refine Ends.iteL ⟨trivial, ⟨trivial, trivial, by simp [f20, f19, abs_le]; constructor <;> linarith⟩⟩
      (by simp) ?_ ?_
    · intro hc2'
      simp only [Cond.Holds, Expr.val, Op.eval, f20, f19, f18] at hc2'
      refine Ends.setL trivial (by simp) ⟨fun x hx => ?_, ?_, by simp [mem3]⟩
      · simp [hx.1, keep3 x hx]
      · have : stepC n a b C = 2 * C + 1 := by
          unfold stepC; rw [if_neg (fun h' => hno h'.2), if_pos ⟨hlen, hc, hc2'⟩]
        simp [this, f22]
    · intro hc2'
      simp only [Cond.Holds, Expr.val, Op.eval, f20, f19, f18] at hc2'
      exact post_skip (fun h => hc2' h.2) _
  · intro hc
    simp only [Cond.Holds, Expr.val, f20, f17] at hc
    exact post_skip (fun h => hc h.1) _

theorem anStep_spec {lim : Limits} {P : Program} {d : ℕ} (K : ℕ) (hK : K = 8 * bigM n)
    (hS : cb n K 2 ≤ lim.space) (hW : (lim.space : ℤ) + 32 ≤ lim.word)
    (hW2 : 16 * (bigM n : ℤ) ≤ lim.word)
    (σ : State) (a b : ℤ) (C : ℕ) (hC1 : 1 ≤ C) (hC2 : C < K)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h15 : σ.loc 15 = C) (h17 : σ.loc 17 = a)
    (h18 : σ.loc 18 = b)
    (m0 : ArrC σ.mem (cb n K 0) K (fun C => cellLo n C))
    (m1 : ArrC σ.mem (cb n K 1) K (fun C => (cellLen n C : ℤ))) :
    Ends lim P d anStep σ 110 (fun σ' => (∀ x, AK x → σ'.loc x = σ.loc x) ∧
      σ'.loc 15 = stepC n a b C ∧ σ'.mem = σ.mem) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hM0 : (0 : ℤ) ≤ bigM n := by positivity
  have hKs : ((K : ℕ) : ℤ) ≤ lim.space := by
    have : K ≤ cb n K 2 := by unfold cb; omega
    exact_mod_cast this.trans hS
  unfold anStep
  obtain ⟨as, av, an, -⟩ := cadr_spec σ 1 n K C (v 15) h0 h1 (by simp [h15]) trivial hC2
    (by norm_num) hS hW
  refine setVB (cellLen n C : ℤ) (by rw [load_val _ _ _ av]; exact m1 C hC1 hC2)
    (load_safe _ _ _ as av an) (by simp) ?_
  set σ1 := σ.setv 19 (cellLen n C : ℤ) with hσ1
  have keep1 : ∀ x, AK x → σ1.loc x = σ.loc x := by
    rintro x ⟨a1, a2, a3, a4, a5⟩; simp [σ1, a2]
  refine Ends.iteL ⟨by simp; linarith, trivial⟩ (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, σ1, State.setv_loc, Function.update_self, Nat.cast_one] at hc
    have hlen : 2 ≤ cellLen n C := by exact_mod_cast hc
    have hC4 := len_ge2_lt C hlen
    have hc2 : 2 * C < K := by omega
    obtain ⟨lo1, lo2, -⟩ := cell_bounds (n := n) (2 * C) (by omega)
    have len3 := (cell_bounds (n := n) (2 * C) (by omega)).2.2
    have len3' : (cellLen n (2 * C) : ℤ) ≤ 4 * bigM n := by exact_mod_cast len3
    refine setVB (((2 * C : ℕ) : ℤ)) (by simp [σ1, h15]; ring) ⟨trivial, trivial, by
      simp [σ1, h15, abs_le]
      have : ((2 * C : ℕ) : ℤ) < K := by exact_mod_cast hc2
      push_cast at this; constructor <;> linarith⟩ (by simp <;> omega) ?_
    set σ2 := σ1.setv 21 ((2 * C : ℕ) : ℤ) with hσ2
    obtain ⟨as, av, an, -⟩ := cadr_spec σ2 0 n K (2 * C) (v 21) (by simp [σ2, σ1, h0])
      (by simp [σ2, σ1, h1]) (by simp [σ2]) trivial hc2 (by norm_num) hS hW
    refine setVB (cellLo n (2 * C)) (by rw [load_val _ _ _ av]; simpa [σ2, σ1] using m0 _ (by omega) hc2)
      (load_safe _ _ _ as av an) (by simp <;> omega) ?_
    set σ3 := σ2.setv 20 (cellLo n (2 * C)) with hσ3
    obtain ⟨as, av, an, -⟩ := cadr_spec σ3 1 n K (2 * C) (v 21) (by simp [σ3, σ2, σ1, h0])
      (by simp [σ3, σ2, σ1, h1]) (by simp [σ3, σ2]) trivial hc2 (by norm_num) hS hW
    refine setVB (cellLen n (2 * C) : ℤ) (by rw [load_val _ _ _ av]; simpa [σ3, σ2, σ1] using m1 _ (by omega) hc2)
      (load_safe _ _ _ as av an) (by simp <;> omega) ?_
    set σ4 := σ3.setv 19 (cellLen n (2 * C) : ℤ) with hσ4
    have f20 : σ4.loc 20 = cellLo n (2 * C) := by simp [σ4, σ3]
    have f19 : σ4.loc 19 = cellLen n (2 * C) := by simp [σ4]
    have f17 : σ4.loc 17 = a := by simp [σ4, σ3, σ2, σ1, h17]
    have f18 : σ4.loc 18 = b := by simp [σ4, σ3, σ2, σ1, h18]
    have f21 : σ4.loc 21 = ((2 * C : ℕ) : ℤ) := by simp [σ4, σ3, σ2]
    have keep4 : ∀ x, AK x → σ4.loc x = σ.loc x := by
      rintro x ⟨a1, a2, a3, a4, a5⟩; simp [σ4, σ3, σ2, σ1, a2, a3, a4]
    have mem4 : σ4.mem = σ.mem := by simp [σ4, σ3, σ2, σ1]
    have g0 : σ4.loc 0 = n := by rw [keep4 0 (by unfold AK; omega), h0]
    have g1 : σ4.loc 1 = K := by rw [keep4 1 (by unfold AK; omega), h1]
    have g15 : σ4.loc 15 = C := by simp [σ4, σ3, σ2, σ1, h15]
    have viaChk : ¬ CellContains n (2 * C) a b → ∀ T, 50 ≤ T → Ends lim P d chk1 σ4 T
        (fun σ' => (∀ x, AK x → σ'.loc x = σ.loc x) ∧ σ'.loc 15 = stepC n a b C ∧
          σ'.mem = σ.mem) := by
      intro hno T hT
      refine Ends.mono (chk1_spec K hK hS hW hW2 σ4 a b C hC1 hC2 g0 g1 g15 f17 f18 f21 hlen hno
        (by rw [mem4]; exact m0) (by rw [mem4]; exact m1)) hT ?_
      rintro σ' ⟨k', s', m'⟩
      exact ⟨fun x hx => by rw [k' x hx, keep4 x hx], s', by rw [m', mem4]⟩
    refine Ends.iteL ⟨trivial, trivial⟩ (by simp) ?_ ?_
    · intro hc'
      simp only [Cond.Holds, Expr.val, f20, f17] at hc'
      refine Ends.iteL ⟨trivial, ⟨trivial, trivial, by simp [f20, f19, abs_le]; constructor <;> linarith⟩⟩
        (by simp) ?_ ?_
      · intro hc2'
        simp only [Cond.Holds, Expr.val, Op.eval, f20, f19, f18] at hc2'
        refine Ends.setL trivial (by simp) ⟨fun x hx => ?_, ?_, by simp [mem4]⟩
        · simp [hx.1, keep4 x hx]
        · have : stepC n a b C = 2 * C := by
            unfold stepC; rw [if_pos ⟨hlen, hc', hc2'⟩]
          simp [this, f21]
      · intro hc2'
        simp only [Cond.Holds, Expr.val, Op.eval, f20, f19, f18] at hc2'
        exact viaChk (fun h => hc2' h.2) _ (by simp <;> omega)
    · intro hc'
      simp only [Cond.Holds, Expr.val, f20, f17] at hc'
      exact viaChk (fun h => hc' h.1) _ (by simp <;> omega)
  · intro hc
    simp only [Cond.Holds, Expr.val, σ1, State.setv_loc, Function.update_self, Nat.cast_one,
      not_lt] at hc
    have hlen : ¬ 2 ≤ cellLen n C := by
      intro h; have : (2:ℤ) ≤ cellLen n C := by exact_mod_cast h
      linarith
    refine Ends.skip' ⟨keep1, ?_, by simp [σ1]⟩
    have : stepC n a b C = C := by
      unfold stepC; rw [if_neg (fun h => hlen h.1), if_neg (fun h => hlen h.1)]
    simp [this, σ1, h15]

theorem anLoop_spec {lim : Limits} {P : Program} {d : ℕ} (K : ℕ) (hK : K = 8 * bigM n)
    (hS : cb n K 2 ≤ lim.space) (hW : (lim.space : ℤ) + 32 ≤ lim.word)
    (hW2 : 16 * (bigM n : ℤ) ≤ lim.word)
    (σ : State) (a b : ℤ) (C : ℕ) (f : ℕ) (hC1 : 1 ≤ C) (hC2 : C < K) (hf : (f : ℤ) + 2 ≤ lim.word)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h8 : σ.loc 8 = f) (h15 : σ.loc 15 = C)
    (h17 : σ.loc 17 = a) (h18 : σ.loc 18 = b)
    (m0 : ArrC σ.mem (cb n K 0) K (fun C => cellLo n C))
    (m1 : ArrC σ.mem (cb n K 1) K (fun C => (cellLen n C : ℤ))) :
    Ends lim P d (forL 16 (k 0) (v 8 +' k 1) anStep) σ (120 * f + 130)
      (fun σ' => (∀ x, AK x → x ≠ 16 → σ'.loc x = σ.loc x) ∧
        σ'.loc 15 = (stepC n a b)^[f + 1] C ∧ σ'.mem = σ.mem) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  refine Ends.forL' (I := fun j σ' => (∀ x, AK x → x ≠ 16 → σ'.loc x = σ.loc x) ∧
      σ'.loc 16 = j ∧ σ'.loc 15 = (stepC n a b)^[j] C ∧ σ'.mem = σ.mem)
    0 (f + 1) 110 (by simp; linarith) (by simp) (Nat.zero_le _) (by push_cast; linarith) ?_ ?_ ?_
    (by simp [forOv]; omega) ?_
  · refine ⟨fun x _ hx => by simp [hx], by simp, by simp [h15], by simp⟩
  · rintro j σ' - - ⟨hk, h16, -, -⟩
    have g8 : σ'.loc 8 = f := by rw [hk 8 (by unfold AK; omega) (by decide), h8]
    exact ⟨h16, ⟨trivial, by simp; linarith, by simp [g8, abs_le]; constructor <;> linarith⟩,
      by simp [g8]⟩
  · rintro j σ' - hj ⟨hk, h16, h15', hm⟩
    have g0 : σ'.loc 0 = n := by rw [hk 0 (by unfold AK; omega) (by decide), h0]
    have g1 : σ'.loc 1 = K := by rw [hk 1 (by unfold AK; omega) (by decide), h1]
    have g17 : σ'.loc 17 = a := by rw [hk 17 (by unfold AK; omega) (by decide), h17]
    have g18 : σ'.loc 18 = b := by rw [hk 18 (by unfold AK; omega) (by decide), h18]
    obtain ⟨c1, c2⟩ := iter_cell (n := n) a b C hC1 (by omega) j
    refine Ends.mono (anStep_spec K hK hS hW hW2 σ' a b _ c1 (by omega) g0 g1 h15' g17 g18
      (by rw [hm]; exact m0) (by rw [hm]; exact m1)) le_rfl ?_
    rintro σ'' ⟨k', s', m'⟩
    refine ⟨by rw [k' 16 (by unfold AK; omega), h16], fun x hx hx16 => ?_, by simp, ?_, by simp [m', hm]⟩
    · simp [hx16, k' x hx, hk x hx hx16]
    · simp [s', Function.iterate_succ_apply']
  · rintro σ' ⟨hk, -, h15', hm⟩
    exact ⟨hk, h15', hm⟩

end Descent

def anRet : Stmt :=
  .set 10 (M (adr 9 5)) ;;
  .set 13 (v 7) ;; .set 12 (k 0) ;; divLoop 13 10 12 ;;
  .set 13 (M (adr 9 0) -' v 5 +' v 6) ;; .set 14 (k 0) ;; divLoop 13 10 14 ;;
  .set 15 (v 12 +' v 14) ;;
  .set 17 (M (adr 9 9)) ;; .set 18 (M (adr 9 10)) ;;
  forL 16 (k 0) (v 8 +' k 1) anStep ;;
  .store (adr 9 11) (v 15)

section AnRet
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem anRet_spec {lim : Limits} {P : Program} {d : ℕ} (S : Setup n)
    (hθ : S.θ < 2 * bigM n) (K : ℕ) (hK : K = 8 * bigM n)
    (hS : vb n 12 ≤ lim.space) (hS2 : cb n K 2 ≤ lim.space)
    (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (σ : State) (w : Fin n) (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h5 : σ.loc 5 = S.θ)
    (h6 : σ.loc 6 = ((2 * bigM n : ℕ) : ℤ)) (h7 : σ.loc 7 = ((4 * bigM n : ℕ) : ℤ))
    (h8 : σ.loc 8 = LL4 n) (h9 : σ.loc 9 = (w : ℕ))
    (m0 : σ.mem (vb n 0 + w) = S.ρ.l w) (m5 : σ.mem (vb n 5 + w) = homeLen S w)
    (m9 : σ.mem (vb n 9 + w) = A S w) (m10 : σ.mem (vb n 10 + w) = B S w)
    (c0 : ArrC σ.mem (cb n K 0) K (fun C => cellLo n C))
    (c1 : ArrC σ.mem (cb n K 1) K (fun C => (cellLen n C : ℤ))) :
    Ends lim P d anRet σ (600 * n + 700) (fun σ' => (∀ x, x ≤ 9 → σ'.loc x = σ.loc x) ∧
      σ'.mem = Function.update σ.mem (vb n 11 + w) (anchor S w)) := by
  have hwn : (w : ℕ) < n := w.2
  have hMle := bigM_le n
  have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast hMle
  have hM1 : (1 : ℤ) ≤ (bigM n : ℤ) := by exact_mod_cast bigM_pos n
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW16 : (lim.space : ℤ) + 16 ≤ lim.word := by linarith
  have hW32 : (lim.space : ℤ) + 32 ≤ lim.word := by linarith
  have hW2 : 16 * (bigM n : ℤ) ≤ lim.word := by linarith
  have hD1 : (1 : ℤ) ≤ homeLen S w := by exact_mod_cast homeLen_pos S w
  have hD2 : (homeLen S w : ℤ) ≤ 4 * bigM n := by exact_mod_cast homeLen_le S w
  have hl1 : (1 : ℤ) ≤ S.ρ.l w := by exact_mod_cast l_ge S.ρ w
  have hl2 : (S.ρ.l w : ℤ) ≤ 2 * n := by
    have := r_le S.ρ w; have := S.ρ.lt w
    exact_mod_cast (show S.ρ.l w ≤ 2 * n by omega)
  have hθz : (S.θ : ℤ) < 2 * bigM n := by exact_mod_cast hθ
  have hθ0 : (0 : ℤ) ≤ S.θ := by positivity
  have hLL := LL4_le n
  have AD : ∀ (σ' : State) (j : ℕ), σ'.loc 0 = n → σ'.loc 9 = (w : ℕ) → j ≤ 11 →
      (adr 9 j).Safe lim σ' ∧ (adr 9 j).val σ' = ((vb n j + w : ℕ) : ℤ) ∧
        vb n j + w < lim.space ∧ (adr 9 j).cost = 7 :=
    fun σ' j a b c => adr_spec σ' 9 j n w a b c hwn hS hW16
  unfold anRet
  obtain ⟨as, av, an, -⟩ := AD σ 5 h0 h9 (by norm_num)
  refine setVB (homeLen S w : ℤ) (by rw [load_val _ _ _ av, m5]) (load_safe _ _ _ as av an)
    (by simp <;> omega) ?_
  set σ1 := σ.setv 10 (homeLen S w : ℤ) with hσ1
  set X : ℤ := ((4 * bigM n : ℕ) : ℤ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hX4 : X = 4 * bigM n := by simp [X]
  refine setVB X (by simp [σ1, h7]) trivial (by simp <;> omega) ?_
  refine setVB 0 (by simp) (by simp; linarith) (by simp <;> omega) ?_
  set σ2 := (σ1.setv 13 X).setv 12 0 with hσ2
  have hXq : 14 * (X / (homeLen S w : ℤ)).toNat + 6 ≤ 230 * n + 70 := by
    have : X / (homeLen S w : ℤ) ≤ X := Int.ediv_le_self _ hX0
    have : 0 ≤ X / (homeLen S w : ℤ) := Int.ediv_nonneg hX0 (by omega)
    omega
  refine Ends.seqB (T₁ := 230 * n + 70) (by simp <;> omega) ?_
  refine Ends.mono (divLoop_spec 13 10 12 (by decide) (by decide) (by decide) X (homeLen S w) hX0
    (by omega) (by simp [σ2]) (by simp [σ2, σ1]) (by simp [σ2]) (by linarith)) hXq ?_
  rintro _ rfl
  set σ3 := (σ2.setv 13 (X % homeLen S w)).setv 12 (X / homeLen S w) with hσ3
  obtain ⟨as, av, an, -⟩ := AD σ3 0 (by simp [σ3, σ2, σ1, h0]) (by simp [σ3, σ2, σ1, h9])
    (by norm_num)
  have mv : (M (adr 9 0)).val σ3 = S.ρ.l w := by
    rw [load_val _ _ _ av]; simpa [σ3, σ2, σ1] using m0
  have e5 : σ3.loc 5 = S.θ := by simp [σ3, σ2, σ1, h5]
  have e6 : σ3.loc 6 = 2 * (bigM n : ℤ) := by simp [σ3, σ2, σ1, h6]
  set Y : ℤ := (S.ρ.l w : ℤ) - S.θ + 2 * bigM n with hY
  have hY0 : 0 ≤ Y := by linarith
  refine setVB Y (by show (M (adr 9 0)).val σ3 - σ3.loc 5 + σ3.loc 6 = _; rw [mv, e5, e6])
    ⟨⟨load_safe _ _ _ as av an, trivial, by
      show |(M (adr 9 0)).val σ3 - σ3.loc 5| ≤ _
      rw [mv, e5, abs_le]; constructor <;> linarith⟩, trivial, by
      show |(M (adr 9 0)).val σ3 - σ3.loc 5 + σ3.loc 6| ≤ _
      rw [mv, e5, e6, abs_le]; constructor <;> linarith⟩ (by simp <;> omega) ?_
  refine setVB 0 (by simp) (by simp; linarith) (by simp <;> omega) ?_
  set σ4 := (σ3.setv 13 Y).setv 14 0 with hσ4
  have hYq : 14 * (Y / (homeLen S w : ℤ)).toNat + 6 ≤ 230 * n + 70 := by
    have : Y / (homeLen S w : ℤ) ≤ Y := Int.ediv_le_self _ hY0
    have : 0 ≤ Y / (homeLen S w : ℤ) := Int.ediv_nonneg hY0 (by omega)
    omega
  refine Ends.seqB (T₁ := 230 * n + 70) (by simp <;> omega) ?_
  refine Ends.mono (divLoop_spec 13 10 14 (by decide) (by decide) (by decide) Y (homeLen S w) hY0
    (by omega) (by simp [σ4]) (by simp [σ4, σ3, σ2, σ1]) (by simp [σ4]) (by linarith)) hYq ?_
  rintro _ rfl
  set σ5 := (σ4.setv 13 (Y % homeLen S w)).setv 14 (Y / homeLen S w) with hσ5

  have hhome := home_eq S w
  have hcell := home_cell S hθ w
  have hq0 : 0 ≤ Y / (homeLen S w : ℤ) := Int.ediv_nonneg hY0 (by omega)
  have hHz : ((home S w : ℕ) : ℤ) = X / homeLen S w + Y / homeLen S w := by
    rw [hhome]; push_cast
    rw [Int.toNat_of_nonneg (by simpa [sl, Y] using hq0)]
    simp [X, sl, Y, Int.natCast_div]
  have hH8 : ((home S w : ℕ) : ℤ) < 8 * bigM n := by exact_mod_cast hcell.2
  have e1214 : σ5.loc 12 + σ5.loc 14 = ((home S w : ℕ) : ℤ) := by simp [σ5, σ4, σ3, hHz]
  refine setVB ((home S w : ℕ) : ℤ) (by simpa using e1214) ⟨trivial, trivial, by
    show |σ5.loc 12 + σ5.loc 14| ≤ _
    rw [e1214, abs_le]; constructor <;> linarith [show (0:ℤ) ≤ ((home S w : ℕ) : ℤ) by positivity]⟩
    (by simp <;> omega) ?_
  set σ6 := σ5.setv 15 ((home S w : ℕ) : ℤ) with hσ6
  obtain ⟨as, av, an, -⟩ := AD σ6 9 (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h0])
    (by simp [σ6, σ5, σ4, σ3, σ2, σ1, h9]) (by norm_num)
  refine setVB (A S w) (by rw [load_val _ _ _ av]; simpa [σ6, σ5, σ4, σ3, σ2, σ1] using m9)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ7 := σ6.setv 17 (A S w) with hσ7
  obtain ⟨as, av, an, -⟩ := AD σ7 10 (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h0])
    (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h9]) (by norm_num)
  refine setVB (B S w) (by rw [load_val _ _ _ av]; simpa [σ7, σ6, σ5, σ4, σ3, σ2, σ1] using m10)
    (load_safe _ _ _ as av an) (by simp <;> omega) ?_
  set σ8 := σ7.setv 18 (B S w) with hσ8
  have L8 : ∀ x, x ≤ 9 → σ8.loc x = σ.loc x := by
    intro x hx
    simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, show x ≠ 18 by omega, show x ≠ 17 by omega,
      show x ≠ 15 by omega, show x ≠ 14 by omega, show x ≠ 13 by omega, show x ≠ 12 by omega,
      show x ≠ 10 by omega]
  have M8 : σ8.mem = σ.mem := by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1]
  refine Ends.seqB (T₁ := 120 * LL4 n + 130) (by simp <;> omega) ?_
  refine Ends.mono (anLoop_spec K hK hS2 hW32 hW2 σ8 (A S w) (B S w) (home S w) (LL4 n)
    hcell.1 (by omega) (by have : (LL4 n : ℤ) ≤ n + 3 := by exact_mod_cast hLL
                           linarith)
    (by rw [L8 0 (by norm_num), h0]) (by rw [L8 1 (by norm_num), h1]) (by rw [L8 8 (by norm_num), h8])
    (by simp [σ8, σ7, σ6]) (by simp [σ8, σ7]) (by simp [σ8])
    (by rw [M8]; exact c0) (by rw [M8]; exact c1)) le_rfl ?_
  rintro σ9 ⟨k9, s9, m9'⟩
  have L9 : ∀ x, x ≤ 9 → σ9.loc x = σ.loc x := by
    intro x hx; rw [k9 x (by unfold AK; omega) (by omega), L8 x hx]
  obtain ⟨as, av, an, -⟩ := AD σ9 11 (by rw [L9 0 (by norm_num), h0])
    (by rw [L9 9 (by norm_num), h9]) (by norm_num)
  have hanc : anchor S w = (stepC n (A S w) (B S w))^[LL4 n + 1] (home S w) := by
    unfold anchor; rw [log_four_M, descend_iter]
  refine storeNL _ (anchor S w) av (by simp [s9, hanc]) as trivial an (by simp <;> omega) ?_
  exact ⟨L9, by simp [m9', M8]⟩

end AnRet

def anV : Stmt :=
  .set 11 (M (adr 9 8)) ;;
  .ite (v 11 =' k 1) (.store (adr 9 11) (k 0)) anRet

theorem anV_spec {n : ℕ} {lim : Limits} {P : Program} {d : ℕ} (S : Setup n)
    (hθ : S.θ < 2 * bigM n) (K : ℕ) (hK : K = 8 * bigM n)
    (hS : vb n 12 ≤ lim.space) (hS2 : cb n K 2 ≤ lim.space)
    (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word)
    (σ : State) (w : Fin n) (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h5 : σ.loc 5 = S.θ)
    (h6 : σ.loc 6 = ((2 * bigM n : ℕ) : ℤ)) (h7 : σ.loc 7 = ((4 * bigM n : ℕ) : ℤ))
    (h8 : σ.loc 8 = LL4 n) (h9 : σ.loc 9 = (w : ℕ))
    (m0 : σ.mem (vb n 0 + w) = S.ρ.l w) (m5 : σ.mem (vb n 5 + w) = homeLen S w)
    (m8 : σ.mem (vb n 8 + w) = bit (Rejected S w))
    (m9 : σ.mem (vb n 9 + w) = A S w) (m10 : σ.mem (vb n 10 + w) = B S w)
    (c0 : ArrC σ.mem (cb n K 0) K (fun C => cellLo n C))
    (c1 : ArrC σ.mem (cb n K 1) K (fun C => (cellLen n C : ℤ))) :
    Ends lim P d anV σ (600 * n + 720) (fun σ' => (∀ x, x ≤ 9 → σ'.loc x = σ.loc x) ∧
      σ'.mem = Function.update σ.mem (vb n 11 + w)
        (if Rejected S w then 0 else (anchor S w : ℤ))) := by
  have hwn : (w : ℕ) < n := w.2
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW16 : (lim.space : ℤ) + 16 ≤ lim.word := by linarith
  unfold anV
  obtain ⟨as, av, an, -⟩ := adr_spec σ 9 8 n w h0 h9 (by norm_num) hwn hS hW16
  refine setVB (bit (Rejected S w)) (by rw [load_val _ _ _ av, m8]) (load_safe _ _ _ as av an)
    (by simp <;> omega) ?_
  set σ1 := σ.setv 11 (bit (Rejected S w)) with hσ1
  have L1 : ∀ x, x ≤ 9 → σ1.loc x = σ.loc x := by
    intro x hx; simp [σ1, show x ≠ 11 by omega]
  refine Ends.iteL ⟨trivial, by simp; linarith⟩ (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, σ1, State.setv_loc, Function.update_self, Nat.cast_one] at hc
    have hR : Rejected S w := by by_contra h; simp [bit, h] at hc
    obtain ⟨as, av, an, -⟩ := adr_spec σ1 9 11 n w (by simp [σ1, h0]) (by simp [σ1, h9])
      (by norm_num) hwn hS hW16
    refine storeNL _ 0 av (by simp) as (by simp; linarith) an (by simp <;> omega) ?_
    exact ⟨L1, by simp [σ1, hR]⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, σ1, State.setv_loc, Function.update_self, Nat.cast_one] at hc
    have hR : ¬ Rejected S w := by intro h; simp [bit, h] at hc
    refine Ends.mono (anRet_spec S hθ K hK hS hS2 hW σ1 w (by rw [L1 0 (by norm_num), h0])
      (by rw [L1 1 (by norm_num), h1]) (by rw [L1 5 (by norm_num), h5])
      (by rw [L1 6 (by norm_num), h6]) (by rw [L1 7 (by norm_num), h7])
      (by rw [L1 8 (by norm_num), h8]) (by rw [L1 9 (by norm_num), h9])
      (by simpa [σ1] using m0) (by simpa [σ1] using m5) (by simpa [σ1] using m9)
      (by simpa [σ1] using m10) (by simpa [σ1] using c0) (by simpa [σ1] using c1))
      (by simp <;> omega) ?_
    rintro σ' ⟨k', m'⟩
    exact ⟨fun x hx => by rw [k' x hx, L1 x hx], by simp [m', σ1, hR]⟩

def anPre : Stmt :=
  .set 6 (k 1) ;; twoMLoop 6 1 ;; .set 7 (k 2 *' v 6) ;;
  .set 8 (k 0) ;; .set 13 (k 1) ;;
  .while (v 13 <' v 7) (.set 13 (v 13 *' k 2) ;; .set 8 (v 8 +' k 1))

theorem anPre_spec {lim : Limits} {P : Program} {d : ℕ} (n K b p q θ : ℕ) (mem : ℕ → ℤ)
    (hK : K = 8 * bigM n) (hW : (lim.space : ℤ) + 64 * n + 64 ≤ lim.word) :
    Ends lim P d anPre ⟨frame (stdArgs n K b p q ++ [(θ : ℤ)]), mem⟩ (30 * n + 100)
      (fun σ' => σ'.loc 0 = n ∧ σ'.loc 1 = K ∧ σ'.loc 5 = θ ∧
        σ'.loc 6 = ((2 * bigM n : ℕ) : ℤ) ∧ σ'.loc 7 = ((4 * bigM n : ℕ) : ℤ) ∧
        σ'.loc 8 = LL4 n ∧ σ'.mem = mem) := by
  have hMle := bigM_le n
  have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast hMle
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hcl := clog_le_n n
  have hLL := LL4_le n
  have h4M := four_M n
  set σ0 : State := ⟨frame (stdArgs n K b p q ++ [(θ : ℤ)]), mem⟩ with hσ0
  have i0 : σ0.loc 0 = n := by simp [σ0, frame, stdArgs]
  have i1 : σ0.loc 1 = K := by simp [σ0, frame, stdArgs]
  have i5 : σ0.loc 5 = θ := by simp [σ0, frame, stdArgs]
  unfold anPre
  refine setVB 1 (by simp) (by simp; linarith) (by simp) ?_
  refine Ends.seqB (T₁ := 10 * (n + 2) + 6) (by simp; omega) ?_
  refine Ends.mono (twoMLoop_spec 6 1 (by decide) n (by simp) (by simp [i1, hK])
    (by push_cast; linarith)) (by omega) ?_
  rintro _ rfl
  set σ1 := (σ0.setv 6 1).setv 6 ((2 * bigM n : ℕ) : ℤ) with hσ1
  refine setVB ((4 * bigM n : ℕ) : ℤ) (by simp [σ1]; ring) ⟨by simp; linarith, trivial, by
    simp [σ1, abs_le]; first | linarith | (constructor <;> linarith)⟩ (by simp; omega) ?_
  refine setVB 0 (by simp) (by simp; linarith) (by simp; omega) ?_
  refine setVB 1 (by simp) (by simp; linarith) (by simp; omega) ?_
  set σ2 := ((σ1.setv 7 ((4 * bigM n : ℕ) : ℤ)).setv 8 0).setv 13 1 with hσ2
  have j7 : σ2.loc 7 = ((4 * bigM n : ℕ) : ℤ) := by simp [σ2]
  refine Ends.whileL (I := fun i σ => σ = (σ2.setv 13 ((2 ^ i : ℕ) : ℤ)).setv 8 i) (LL4 n) 8 ?_
    (by simp; omega) ?_ ?_
  · simp only [pow_zero, Nat.cast_one, Nat.cast_zero]
    simp only [σ2]
    rw [setv_setv, setv_comm _ 13 8 _ _ (by decide), setv_setv]
  · rintro i σ hi rfl
    have e1 : 2 ^ i < 4 * bigM n := by rw [h4M]; exact Nat.pow_lt_pow_right (by norm_num) hi
    have e1' : ((2 ^ i : ℕ) : ℤ) < ((4 * bigM n : ℕ) : ℤ) := by exact_mod_cast e1
    push_cast at e1'
    have e2 : (i : ℤ) < n + 3 := by exact_mod_cast (show i < n + 3 by omega)
    refine ⟨⟨trivial, trivial⟩, by simp [j7]; exact_mod_cast e1, ?_⟩
    refine Ends.setB ⟨trivial, by simp; linarith, ?_⟩ (by simp) ?_
    · simp [abs_le]; first | nlinarith [pow_pos (two_pos (α := ℤ)) i] |
        (constructor <;> nlinarith [pow_pos (two_pos (α := ℤ)) i])
    · refine Ends.setL ⟨trivial, by simp; linarith, ?_⟩ (by simp) ?_
      · simp [abs_le]; constructor <;> linarith
      · simp only [Expr.val, Op.eval, State.setv_loc, Function.update_apply]
        simp only [show (8:ℕ) ≠ 13 from by decide, if_true, if_false,
          show (13:ℕ) ≠ 8 from by decide]
        rw [setv_comm _ 8 13 _ _ (by decide), setv_setv, setv_setv]
        apply setv2_eq <;> push_cast <;> ring
  · rintro σ rfl
    refine ⟨⟨trivial, trivial⟩, ?_, ?_⟩
    · simp [j7, h4M]
    · refine ⟨by simp [σ2, σ1, i0], by simp [σ2, σ1, i1], by simp [σ2, σ1, i5],
        by simp [σ2, σ1], by simp [σ2], by simp, by simp [σ2, σ1, σ0]⟩

end F2

open F2

def bodyRound : Stmt :=
  .set 6 (k 1) ;; twoMLoop 6 1 ;; forL 7 (k 0) (v 0) roundV

theorem specRound (P : Program) (hP : P[iRound]? = some bodyRound) : SpecRound P := by
  refine ⟨bodyRound, hP, ?_⟩
  intro lim d n K b p q S mem hOk hSb hθ a0 a1 a3 a4 a5 a6 a7
  obtain ⟨hS12, hW, -, hsp0⟩ := ok_bounds hOk
  have hK := hOk.hK
  have hb : 4 ≤ S.b := hSb ▸ hOk.hb
  have hMle := bigM_le n
  have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast hMle
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hcl := clog_le_n n
  unfold bodyRound
  have hcost : 2 + (n * (8 + (200 * n + 300)) + 4) + 2 + (10 * (n + 2) + 6) ≤ 1000 * (n + 1) ^ 2 := by
    nlinarith
  refine setVB 1 (by simp) (by simp; linarith) (by simp; omega) ?_
  refine Ends.seqB (T₁ := 10 * (n + 2) + 6) (by simp; omega) ?_
  refine Ends.mono (twoMLoop_spec 6 1 (by decide) n (by simp) (by simp [State.setv, frame, stdArgs, hK])
    (by push_cast; linarith)) (by omega) ?_
  rintro _ rfl
  refine Ends.forL' (I := fun j σ => σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 5 = S.θ ∧
      σ.loc 6 = ((2 * bigM n : ℕ) : ℤ) ∧ σ.loc 7 = j ∧
      (∀ w : Fin n, (w : ℕ) < j → σ.mem (vb n 8 + w) = bit (Rejected S w) ∧
        σ.mem (vb n 9 + w) = A S w ∧ σ.mem (vb n 10 + w) = B S w) ∧
      (∀ a, a < vb n 8 ∨ vb n 8 + 3 * n ≤ a → σ.mem a = mem a))
    0 n (200 * n + 300) (by simp; linarith) (by simp) (Nat.zero_le _) (by linarith) ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp [State.setv, frame, stdArgs], by simp [State.setv, frame, stdArgs],
      by simp [State.setv, frame, stdArgs], by simp [State.setv, frame, stdArgs],
      by simp [State.setv], fun w hw => absurd hw (by omega), fun a _ => by simp [State.setv]⟩
  · rintro j σ - hj ⟨h0, -, -, -, h7, -, -⟩
    exact ⟨h7, trivial, by simp [h0]⟩
  · rintro j σ - hj ⟨h0, h1, h5, h6, h7, hdone, hfr⟩
    have hlt : ∀ i, i ≤ 7 → vb n i + j < vb n 8 := fun i hi => by unfold vb; nlinarith
    refine Ends.mono (roundV_spec S hb hθ K hK hS12 hW σ ⟨j, hj⟩ h0 h1 h5 h6 h7
      (by rw [hfr _ (Or.inl (hlt 0 (by norm_num)))]; exact a0 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 1 (by norm_num)))]; exact a1 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 3 (by norm_num)))]; exact a3 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 5 (by norm_num)))]; exact a5 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 6 (by norm_num)))]; exact a6 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 7 (by norm_num)))]; exact a7 ⟨j, hj⟩)) le_rfl ?_
    rintro σ' ⟨g0, g1, g5, g6, g7, gm⟩
    refine ⟨g7, by simp [g0], by simp [g1], by simp [g5], by simp [g6], by simp, ?_, ?_⟩
    · intro w hw
      simp only [State.setv_mem, gm, upd3_apply]
      have e9 : vb n 9 = vb n 8 + n := vb_succ n 8
      have e10 : vb n 10 = vb n 8 + n + n := by rw [vb_succ n 9, e9]
      rw [e9, e10]
      have hwn := w.2
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw' | hw'
      · obtain ⟨d1, d2, d3⟩ := hdone w hw'
        simp only [e9, e10] at d2 d3
        refine ⟨?_, ?_, ?_⟩
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), d1]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), d2]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), d3]
      · obtain rfl : w = ⟨j, hj⟩ := Fin.ext hw'
        refine ⟨?_, ?_, ?_⟩
        · rw [if_neg (by simp; omega), if_neg (by simp; omega), if_pos rfl]
        · rw [if_neg (by simp; omega), if_pos rfl]
        · rw [if_pos rfl]
    · intro a ha
      simp only [State.setv_mem, gm, upd3_apply]
      have e9 : vb n 9 = vb n 8 + n := vb_succ n 8
      have e10 : vb n 10 = vb n 8 + n + n := by rw [vb_succ n 9, e9]
      rw [e9, e10, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hfr a ha
  · simp [forOv]; omega
  · rintro σ ⟨-, -, -, -, -, hdone, hfr⟩
    refine ⟨fun w => (hdone w w.2).1, fun w => (hdone w w.2).2.1, fun w => (hdone w w.2).2.2, ?_⟩
    intro a ha
    simp at ha
    exact hfr a ha

def bodyShift : Stmt :=
  shPre ;; forL 13 (k 0) (v 0) shInitV ;; .set 10 (k 0) ;; .set 11 (k 1) ;;
  .while (v 11 =' k 1) shRound ;; .set 0 (v 10)

theorem specShift (P : Program) (hP : P[iShift]? = some bodyShift) : SpecShift P := by
  refine ⟨bodyShift, hP, ?_⟩
  intro lim d n K b p q ρ mem hOk a0 a1 a2 a3 a4 a5 a6
  obtain ⟨hS12, hW, -, hsp0⟩ := ok_bounds hOk
  have hW4 := ok_word hOk
  have hK := hOk.hK
  have hb := hOk.hb
  set sd := ∑ v, ρ.graph.degree v with hsd
  set pw := 2 ^ min b (Nat.clog 2 (2 * sd + 1)) with hpw
  set tt := thetaOf ρ b with htt
  obtain ⟨ht1, ht2⟩ := theta_props ρ b hb
  have hsdn : sd ≤ n * n := sum_deg_le ρ
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hMle := bigM_le n
  have htt8 : tt + 1 ≤ 8 * n + 2 := by omega
  have hW2 : 8 * (n : ℤ) * n + 8 ≤ lim.word := by nlinarith
  have hcost : 70 * n + 100 + (100 * n * n + 70 * n + 10) + 4 +
      ((tt + 1) * (4 + (120 * n + 40)) + 4) + 2 ≤ 3000 * (n + 1) ^ 2 := by
    have : (tt + 1) * (4 + (120 * n + 40)) ≤ (8 * n + 2) * (120 * n + 44) :=
      Nat.mul_le_mul htt8 (by omega)
    nlinarith
  unfold bodyShift
  refine Ends.seqB (T₁ := 70 * n + 100) (by omega) ?_
  refine Ends.mono (shPre_spec n K b p q sd mem hK hsdn hW hW2) le_rfl ?_
  rintro σ1 ⟨g0, g1, g5, g6, g7, gm⟩
  refine Ends.seqB (T₁ := 100 * n * n + 70 * n + 10) (by omega) ?_
  refine Ends.mono (shInit_spec hS12 hW ρ b σ1 g0 g6 (by rw [gm]; exact a0) (by rw [gm]; exact a5))
    le_rfl ?_
  rintro σ2 ⟨hk2, hm2⟩
  rw [gm] at hm2
  have k2 : ∀ x, Keep x → x ≠ 13 → σ2.loc x = σ1.loc x := hk2
  refine setVB 0 (by simp) (by simp; linarith) (by simp; omega) ?_
  refine setVB 1 (by simp) (by simp; linarith) (by simp; omega) ?_
  set σ3 := (σ2.setv 10 0).setv 11 1 with hσ3
  have kk : ∀ x, x < 10 → σ3.loc x = σ1.loc x := by
    intro x hx
    simp [σ3, show x ≠ 10 by omega, show x ≠ 11 by omega,
      k2 x (by unfold Keep; omega) (by omega)]
  refine Ends.whileB (I := ShI ρ b K sd pw tt mem) (tt + 1) (120 * n + 40) ?_ (by simp; omega) ?_ ?_
  · refine ⟨by rw [kk 0 (by norm_num), g0], by rw [kk 1 (by norm_num), g1],
      by rw [kk 5 (by norm_num), g5], by rw [kk 6 (by norm_num), g6], by rw [kk 7 (by norm_num), g7],
      fun _ => ⟨by simp [σ3], by simp [σ3], by simpa [σ3] using hm2⟩, fun h => absurd h (by omega)⟩
  · intro i σ hi hI
    have hI' := hI
    obtain ⟨-, -, -, -, -, hA, -⟩ := hI'
    obtain ⟨h11, -, -⟩ := hA (by omega)
    refine ⟨⟨trivial, by simp; linarith⟩, by simp [h11], ?_⟩
    exact shRound_spec hS12 hW hW4 ρ b hb K hK mem a2 a3 a5 i (by omega) σ hI
  · intro σ hI
    obtain ⟨-, -, -, -, -, -, hB⟩ := hI
    obtain ⟨h11, h10, hm⟩ := hB rfl
    refine ⟨⟨trivial, by simp; linarith⟩, by simp [h11], ?_⟩
    refine Ends.setL trivial (by simp; omega) ?_
    refine ⟨by simp [h10], fun w => by simpa [resF] using hm.1 w, ?_⟩
    intro a ha
    simp at ha
    exact hm.2 a ha

def bodyAnchor : Stmt := anPre ;; forL 9 (k 0) (v 0) anV

theorem specAnchor (P : Program) (hP : P[iAnchor]? = some bodyAnchor) : SpecAnchor P := by
  refine ⟨bodyAnchor, hP, ?_⟩
  intro lim d n K b p q S mem hOk hSb hθ a0 a1 a3 a4 a5 a6 a8 a9 a10 c0 c1 c2 c3
  obtain ⟨hS12, hW, hS27, hsp0⟩ := ok_bounds hOk
  have hK := hOk.hK
  have hS2 : cb n K 2 ≤ lim.space := by
    have h := hOk.hspace; unfold tbl0 upB at h; unfold cb; omega
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hcost : 30 * n + 100 + (2 + (n * (8 + (600 * n + 720)) + 4)) ≤ 1000 * (n + 1) ^ 2 := by
    nlinarith
  unfold bodyAnchor
  refine Ends.seqB (T₁ := 30 * n + 100) (by omega) ?_
  refine Ends.mono (anPre_spec n K b p q S.θ mem hK hW) le_rfl ?_
  rintro σ1 ⟨g0, g1, g5, g6, g7, g8, gm⟩
  have hout : ∀ (j C : ℕ), j ≤ 1 → C < K → vb n 11 + n ≤ cb n K j + C := by
    intro j C _ _; unfold vb cb; omega
  refine Ends.forL' (I := fun j σ => (∀ x, x ≤ 8 → σ.loc x = σ1.loc x) ∧ σ.loc 9 = j ∧
      (∀ w : Fin n, (w : ℕ) < j →
        σ.mem (vb n 11 + w) = if Rejected S w then 0 else (anchor S w : ℤ)) ∧
      (∀ a, a < vb n 11 ∨ vb n 11 + n ≤ a → σ.mem a = mem a))
    0 n (600 * n + 720) (by simp; linarith) (by simp) (Nat.zero_le _) (by linarith) ?_ ?_ ?_
    (by simp [forOv]; omega) ?_
  · refine ⟨fun x hx => by simp [show x ≠ 9 by omega], by simp, fun w hw => absurd hw (by omega),
      fun a _ => by simp [gm]⟩
  · rintro j σ - - ⟨hk, h9, -, -⟩
    exact ⟨h9, trivial, by simp [hk 0 (by norm_num), g0]⟩
  · rintro j σ - hj ⟨hk, h9, hdone, hfr⟩
    have hlt : ∀ i, i ≤ 10 → vb n i + j < vb n 11 := fun i hi => by unfold vb; nlinarith
    refine Ends.mono (anV_spec S hθ K hK hS12 hS2 hW σ ⟨j, hj⟩
      (by rw [hk 0 (by norm_num), g0]) (by rw [hk 1 (by norm_num), g1])
      (by rw [hk 5 (by norm_num), g5]) (by rw [hk 6 (by norm_num), g6])
      (by rw [hk 7 (by norm_num), g7]) (by rw [hk 8 (by norm_num), g8]) h9
      (by rw [hfr _ (Or.inl (hlt 0 (by norm_num)))]; exact a0 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 5 (by norm_num)))]; exact a5 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 8 (by norm_num)))]; exact a8 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 9 (by norm_num)))]; exact a9 ⟨j, hj⟩)
      (by rw [hfr _ (Or.inl (hlt 10 (by norm_num)))]; exact a10 ⟨j, hj⟩)
      (fun C hC1 hC2 => by rw [hfr _ (Or.inr (hout 0 C (by norm_num) hC2))]; exact c0 C hC1 hC2)
      (fun C hC1 hC2 => by rw [hfr _ (Or.inr (hout 1 C (by norm_num) hC2))]; exact c1 C hC1 hC2))
      le_rfl ?_
    rintro σ' ⟨k', m'⟩
    refine ⟨by rw [k' 9 (by norm_num), h9], fun x hx => ?_, by simp, ?_, ?_⟩
    · simp [show x ≠ 9 by omega, k' x (by omega), hk x hx]
    · intro w hw
      simp only [State.setv_mem, m', Function.update_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw' | hw'
      · rw [if_neg (by omega)]; exact hdone w hw'
      · obtain rfl : w = ⟨j, hj⟩ := Fin.ext hw'
        simp
    · intro a ha
      simp only [State.setv_mem, m', Function.update_apply]
      rw [if_neg (by omega)]; exact hfr a ha
  · rintro σ ⟨-, -, hdone, hfr⟩
    refine ⟨fun w => hdone w w.2, ?_⟩
    intro a ha
    simp at ha
    exact hfr a ha

end IntervalMaxCutEPTAS.Impl
end


