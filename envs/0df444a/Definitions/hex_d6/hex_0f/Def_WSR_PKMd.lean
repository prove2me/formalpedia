-- Prove2me | Definitions.hex_d6.hex_0f.Def_WSR_PKMd
-- name    : WSR_PKMd
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:57:48.381605+00:00
-- url     : https://prove2.me/theorems/d60f0a4c-36fc-516e-9694-0c6274f3e2a9
-- title:
--   Two-master roommates program verification unit WSR_PKMd
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_a7.hex_6e.Def_WSR_PKMc
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem eOpt_none_iff {m : ℕ} (e : ℕ) (he : e ≤ m) : (eOpt e : Option (Fin m)) = none ↔ e = 0 := by
  unfold eOpt; split_ifs with h
  · simp; omega
  · simp; omega
theorem eOpt_succ {m : ℕ} (v : Fin m) : (eOpt (v.val + 1) : Option (Fin m)) = some v := by
  rw [eOpt_eq_some _ (by omega)]; push_cast; ring
section
variable {m : ℕ} (K : Kernel (Fin m) ℤ) (R N : ℕ)
def fireN (t e k jj : ℕ) : Prop :=
  TierOK K t (eOpt e) none jj ∧ 0 ≤ S0 K t + 2 * ((k + jj : ℕ) : ℤ) ∧ (t : ℤ) + 1 < R
def fireJ (t e k jj : ℕ) (u v : Fin m) : Prop :=
  K.kind u = .active ∧ K.r u = t ∧ eOpt e ≠ some u ∧ TierOK K t (eOpt e) (some u) jj ∧
    JumpOK K t (eOpt e) (k + jj) u v
def cellJ (k jj : ℕ) (v : Fin m) : ℕ :=
  kcell N (K.r v).toNat (v.val + 1) (k + jj + (if K.kind v = .active then 1 else 0))
def NW (t e k J a : ℕ) : Prop := ∃ jj, jj < J ∧ fireN K R t e k jj ∧ a = kcell N (t + 1) 0 (k + jj)
def Pfx (u0 jj0 v0 u jj v : ℕ) : Prop := u < u0 ∨ (u = u0 ∧ (jj < jj0 ∨ (jj = jj0 ∧ v < v0)))
def JW (t e k u0 jj0 v0 a : ℕ) : Prop :=
  ∃ (u v : Fin m) (jj : ℕ), Pfx u0 jj0 v0 u jj v ∧ jj ≤ KK K - k ∧ fireJ K t e k jj u v ∧
    a = cellJ K N k jj v
theorem pushW_iff (hW : KWf N K R) (t e k a : ℕ) (hk : k ≤ KK K) (he : e ≤ m) :
    (NW K R N t e k (KK K - k + 1) a ∨ JW K N t e k m 0 0 a) ↔
      ∃ t' e' k', t' < N + 4 ∧ e' ≤ m ∧ k' ≤ KK K ∧ a = kcell N t' e' k' ∧
        KArc K R ⟨(t : ℤ), eOpt e, k⟩ ⟨(t' : ℤ), eOpt e', k'⟩ := by
  obtain ⟨hmK, hRN, hr, hc⟩ := hW
  constructor
  · rintro (⟨jj, hjj, ⟨h1, h2, h3⟩, rfl⟩ | ⟨u, v, jj, -, hjj, ⟨h1, h2, h3, h4, h5⟩, rfl⟩)
    · refine ⟨t + 1, 0, k + jj, by omega, by omega, by omega, rfl, Or.inl ⟨?_, ?_, jj, rfl, h1, by show k + jj ≤ KK K; omega, h2, h3⟩⟩
      · show eOpt 0 = none; rw [eOpt_none_iff 0 (by omega)]
      · push_cast; rfl
    · have hrv := hr v
      have hok := h5.2.2.2.2.2.2.2.2.1
      refine ⟨(K.r v).toNat, v.val + 1, k + jj + (if K.kind v = .active then 1 else 0), by omega,
        by omega, hok, rfl, Or.inr ⟨jj, u, v, h1, h2, h3, h4, h5, ?_⟩⟩
      rw [eOpt_succ]; congr 1; omega
  · rintro ⟨t', e', k', ht', he', hk', rfl, h⟩
    rcases h with ⟨h1, h2, jj, h3, h4, h5, h6, h7⟩ | ⟨jj, u, v, h1, h2, h3, h4, h5, h6⟩
    · simp only at h1 h2 h3
      rw [eOpt_none_iff e' he'] at h1
      subst h1
      refine Or.inl ⟨jj, by omega, ⟨h4, h6, h7⟩, ?_⟩
      have : t' = t + 1 := by omega
      subst this; rw [h3]
    · simp only [KSt.mk.injEq] at h6
      obtain ⟨e1, e2, e3⟩ := h6
      rw [eOpt_eq_some e' he'] at e2
      have hok := h5.2.2.2.2.2.2.2.2.1
      refine Or.inr ⟨u, v, jj, Or.inl u.isLt, by omega, ⟨h1, h2, h3, h4, h5⟩, ?_⟩
      unfold cellJ
      have : t' = (K.r v).toNat := by omega
      rw [this, e3, show e' = v.val + 1 by omega]
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
def PMem {m : ℕ} (K : Kernel (Fin m) ℤ) (N t : ℕ) (mem : ℕ → ℤ) : Prop :=
  KArrIs mem N (KKIND2 N) K ∧ (∀ v (hv : v < m), mem (gcell N t v) = Gval K N t ⟨v, hv⟩) ∧
    mem (KSS N + t + 1) = S0 K t ∧
    ∀ a, KRS N ≤ a → a < KRS N + (N + 4) * KWW N → mem a = 0 ∨ mem a = 1
theorem kcell_range (N t e k : ℕ) (ht : t < N + 4) (he : e < KW N) (hk : k < KW N) :
    KRS N ≤ kcell N t e k ∧ kcell N t e k < KRS N + (N + 4) * KWW N := by
  unfold kcell
  have h1 : e * KW N + k < KWW N := by
    unfold KWW
    calc e * KW N + k < e * KW N + KW N := by omega
      _ = (e + 1) * KW N := by ring
      _ ≤ KW N * KW N := Nat.mul_le_mul_right _ (by omega)
  have h2 : t * KWW N + e * KW N + k < (N + 4) * KWW N := by
    calc t * KWW N + e * KW N + k < t * KWW N + KWW N := by omega
      _ = (t + 1) * KWW N := by ring
      _ ≤ (N + 4) * KWW N := Nat.mul_le_mul_right _ (by omega)
  omega
theorem PMem_upd {m : ℕ} {K : Kernel (Fin m) ℤ} {N t : ℕ} {mem mem' : ℕ → ℤ} (S : ℕ → Prop)
    (h : PMem K N t mem) (hm : m ≤ KM N) (hS : ∀ a, S a → KRS N ≤ a ∧ a < KRS N + (N + 4) * KWW N)
    (hu : ∀ a, mem' a = if S a then 1 else mem a) (htN : t ≤ N + 3) : PMem K N t mem' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have low : ∀ a, a < KRS N → mem' a = mem a := by
    intro a ha; rw [hu a, if_neg (fun hs => by have := (hS a hs).1; omega)]
  have hKRS := (space_big N).2.2.2.1
  have hKW := KW_eq N
  refine ⟨karr_low h1 hm (fun a ha => low a (by rw [hKRS]; rw [KMS_eq] at ha; omega)), ?_, ?_, ?_⟩
  · intro v hv
    have := (gcell_range N t v htN (by have : m ≤ 3 * N + 3 := hm; omega)).2
    rw [low _ this, h2]
  · rw [low _ (by unfold KSS; rw [hKRS, KMS_eq]; omega), h3]
  · intro a ha1 ha2
    rw [hu a]; split_ifs
    · right; rfl
    · exact h4 a ha1 ha2
theorem or_flag (M f : ℤ) (p : Prop) [Decidable p] (hf : f = if p then 1 else 0) :
    M + f - M * f = if p then 1 else M := by
  subst hf; split_ifs <;> ring
theorem fire_prop (P a b tok mk c d g J : Prop)
    (hJ : J ↔ (¬ a ∧ ¬ b ∧ (tok → mk) ∧ c ∧ d ∧ g)) :
    ((((((P ∧ ¬a) ∧ ¬b) ∧ ¬(tok ∧ ¬mk)) ∧ c) ∧ d) ∧ g) ↔ P ∧ J := by
  rw [hJ]; tauto
theorem fire_prop2 (A B C T a b tok mk c d g : Prop) :
    ((((((((A ∧ B ∧ C) ∧ T) ∧ ¬a) ∧ ¬b) ∧ ¬(tok ∧ ¬mk)) ∧ c) ∧ d) ∧ g) ↔
      A ∧ B ∧ C ∧ T ∧ (¬a ∧ ¬b ∧ (tok → mk) ∧ c ∧ d ∧ g) := by
  tauto
theorem pu_prop (A B C l x y : Prop) : (((A ∧ B ∧ C) ∧ l) ∧ x) ∧ y ↔ (A ∧ B ∧ C) ∧ (l ∧ x ∧ y) := by
  tauto
def LJJ : List ℕ := [12, 13, 14, 16, 17, 18, 22, 23, 24, 25, 26, 27]
def cJJ (N : ℕ) : ℕ := 200 + (4 * N + 8) * 300
theorem exFin_succ {m : ℕ} (p : Fin m → Prop) (j : ℕ) (hj : j < m) :
    (∃ v : Fin m, v.val < j + 1 ∧ p v) ↔ (∃ v : Fin m, v.val < j ∧ p v) ∨ p ⟨j, hj⟩ := by
  constructor
  · rintro ⟨v, h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
    · exact Or.inl ⟨v, h1, h2⟩
    · right; have : v = ⟨j, hj⟩ := Fin.ext h1
      subst this; exact h2
  · rintro (⟨v, h1, h2⟩ | h)
    · exact ⟨v, by omega, h2⟩
    · exact ⟨⟨j, hj⟩, by simp, h⟩
theorem upd_or (S : ℕ → Prop) [DecidablePred S] (F : Prop) [Decidable F] (m0 cur : ℕ → ℤ) (c : ℕ)
    (hcur : ∀ a, cur a = if S a then 1 else m0 a) (a : ℕ) :
    Function.update cur c (if F then 1 else cur c) a = if (S a ∨ (F ∧ a = c)) then 1 else m0 a := by
  rw [Function.update_apply]
  by_cases hac : a = c
  · subst hac; rw [if_pos rfl, hcur]
    by_cases hF : F <;> by_cases hS : S a <;> simp [hF, hS]
  · rw [if_neg hac, hcur]
    by_cases hS : S a <;> simp [hS, hac]
section
variable {lim : Limits} {P : Program} {d : ℕ}
def LJV : List ℕ := [12, 13, 14, 17, 18, 24, 25, 26, 27]
set_option maxHeartbeats 1000000 in
theorem jvB_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ' : State) (t e k jj u j : ℕ) (hum : u < m) (hj : j < m)
    (hb : KBase σ' N) (ht : σ'.loc 3 = t) (he : σ'.loc 4 = e)
    (hKK : σ'.loc 6 = KK K) (h16 : σ'.loc 16 = j) (hu : σ'.loc 19 = u)
    (h21 : σ'.loc 21 = if K.marked ⟨u, hum⟩ = true then 1 else 0)
    (h22 : σ'.loc 22 = if ((K.kind ⟨u, hum⟩ = Kind.active ∧ K.r ⟨u, hum⟩ = (t : ℤ) ∧
      ¬eOpt e = some ⟨u, hum⟩) ∧ TierOK K t (eOpt e) (some ⟨u, hum⟩) jj) then 1 else 0)
    (h23 : σ'.loc 23 = (k : ℤ) + jj)
    (hP' : PMem K N t σ'.mem) (htR : t < R) (hem : e ≤ m) (hkK : k ≤ KK K) (hjK : jj ≤ KK K - k) :
    wp lim jvB (fun σ'' => σ''.loc 16 = j ∧ Agree σ' σ'' LJV ∧
      σ''.mem = Function.update σ'.mem (cellJ K N k jj ⟨j, hj⟩)
        (if fireJ K t e k jj ⟨u, hum⟩ ⟨j, hj⟩ then 1 else σ'.mem (cellJ K N k jj ⟨j, hj⟩))) σ' := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb'
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hKKm := KK_le K
  have hk2 : 2 * (k + jj) < 4 * N + 20 := by omega
  let Pu : Prop := (K.kind ⟨u, hum⟩ = Kind.active ∧ K.r ⟨u, hum⟩ = (t : ℤ) ∧ ¬eOpt e = some ⟨u, hum⟩) ∧
    TierOK K t (eOpt e) (some ⟨u, hum⟩) jj
  obtain ⟨hK', hG', hS0', h01⟩ := hP'
  have hrj := hr ⟨j, hj⟩
  have hact : (if K.kind ⟨j, hj⟩ = .active then (1 : ℤ) else 0) =
      ((if K.kind ⟨j, hj⟩ = .active then 1 else 0 : ℕ) : ℤ) := by split_ifs <;> simp
  have hcell : ((KRS N : ℕ) : ℤ) + K.r ⟨j, hj⟩ * ((KWW N : ℕ) : ℤ) + (((j : ℕ) : ℤ) + 1) * ((KW N : ℕ) : ℤ) +
      (((k : ℕ) : ℤ) + ((jj : ℕ) : ℤ)) + (if K.kind ⟨j, hj⟩ = .active then 1 else 0) =
      ((cellJ K N k jj ⟨j, hj⟩ : ℕ) : ℤ) := by
    unfold cellJ kcell; rw [hact]; push_cast; rw [Int.toNat_of_nonneg hrj.1]; ring
  have hact1 : (if K.kind ⟨j, hj⟩ = .active then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> simp
  have hcr := kcell_range N (K.r ⟨j, hj⟩).toNat (j + 1)
    (k + jj + (if K.kind ⟨j, hj⟩ = .active then 1 else 0)) (by omega)
    (by rw [KW_eq]; omega) (by
      have := hact1; rw [KW_eq]
      generalize (if K.kind ⟨j, hj⟩ = .active then 1 else 0 : ℕ) = x at this ⊢; omega)
  have h01c := h01 _ hcr.1 hcr.2
  simp only [jvB, wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq, bfl_lt,
    State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
    h16, h22, h23,
    hb30, hb32, hb33, hb35, hb36, hb37, hb38, ht, he, hu, hKK, h21,
    Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
  have ekj := karr_kind hK' j hj; have erj := karr_r hK' j hj
  have ecu := karr_c hK' u hum
  have hcu := hc ⟨u, hum⟩
  have c17 := lt_capCode _ hcu (K.r ⟨j, hj⟩ - 1) (by unfold TOPV; omega)
  have eg : (((KGS N : ℕ) : ℤ) + ((t : ℕ) : ℤ) * ((KW N : ℕ) : ℤ) + ((j : ℕ) : ℤ)).toNat =
      gcell N t j := by
    rw [show ((KGS N : ℕ) : ℤ) + ((t : ℕ) : ℤ) * ((KW N : ℕ) : ℤ) + ((j : ℕ) : ℤ) =
      ((gcell N t j : ℕ) : ℤ) by unfold gcell; push_cast; ring]
    exact Int.toNat_natCast _
  have q12 : (((j : ℕ) : ℤ) = ((u : ℕ) : ℤ)) ↔ (⟨j, hj⟩ : Fin m) = ⟨u, hum⟩ := by
    rw [Fin.mk.injEq]; exact Nat.cast_inj
  have q13 : (((e : ℕ) : ℤ) = ((j : ℕ) : ℤ) + 1) ↔ eOpt e = some ⟨j, hj⟩ :=
    (eOpt_eq_some e hem ⟨j, hj⟩).symm
  simp only [toNat_add_cast, ekj, erj, ecu, eg, hG' j hj, c17, wt_sub_one_lt, q12, q13,
    kindCode_eq0, kindCode_eq1, b01_mul, one_sub_b01, abs_b01_le _ _ hw1, true_and, and_true]
  have qf : ((((((Pu ∧ ¬(⟨j, hj⟩ : Fin m) = ⟨u, hum⟩) ∧ ¬eOpt e = some ⟨j, hj⟩) ∧
      ¬(K.kind ⟨j, hj⟩ = .token ∧ ¬K.marked ⟨u, hum⟩ = true)) ∧
      ((K.r ⟨j, hj⟩ : WithTop ℤ) ≤ K.c ⟨u, hum⟩)) ∧
      ((k : ℤ) + jj + (if K.kind ⟨j, hj⟩ = .active then 1 else 0) < (KK K : ℤ) + 1)) ∧
      Gval K N t ⟨j, hj⟩ < 2 * ((k : ℤ) + jj) + 1) ↔ fireJ K t e k jj ⟨u, hum⟩ ⟨j, hj⟩ := by
    unfold fireJ; rw [JumpOK_iff K N t (eOpt e) (k + jj) _ _ hk2]
    have a1 : ((k : ℤ) + jj + (if K.kind ⟨j, hj⟩ = .active then 1 else 0) < (KK K : ℤ) + 1) ↔
        k + jj + (if K.kind ⟨j, hj⟩ = .active then 1 else 0) ≤ KK K := by
      split_ifs <;> push_cast <;> omega
    have a2 : Gval K N t ⟨j, hj⟩ < 2 * ((k : ℤ) + jj) + 1 ↔
        Gval K N t ⟨j, hj⟩ ≤ 2 * (((k + jj : ℕ)) : ℤ) := by push_cast; omega
    rw [a1, a2]
    exact fire_prop2 _ _ _ _ _ _ _ _ _ _ _
  simp only [qf, hcell, Int.toNat_natCast]
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hsp' : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have hsp2 := (space_big N).2.1
  have hKRS := (space_big N).2.2.2.1
  have hKW := KW_eq N
  have hKGS : KGS N = 55 * N + 45 := by unfold KGS; rw [KMS_eq, KW_eq]; ring
  have hWW : KWW N = KW N * KW N := rfl
  have FR1 : (0 : ℤ) ≤ K.r ⟨j, hj⟩ * ((KWW N : ℕ) : ℤ) := mul_nonneg hrj.1 (by positivity)
  have FR2 : K.r ⟨j, hj⟩ * ((KWW N : ℕ) : ℤ) ≤ (((N + 4) * KWW N : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have FJ1 : (0 : ℤ) ≤ (((j : ℕ) : ℤ) + 1) * ((KW N : ℕ) : ℤ) := by positivity
  have FJ2 : (((j : ℕ) : ℤ) + 1) * ((KW N : ℕ) : ℤ) ≤ ((KWW N : ℕ) : ℤ) := by
    rw [hWW]; push_cast; exact mul_le_mul_of_nonneg_right (by rw [hKW]; push_cast; omega) (by positivity)
  have FT1 : (0 : ℤ) ≤ ((t : ℕ) : ℤ) * ((KW N : ℕ) : ℤ) := by positivity
  have FT2 : ((t : ℕ) : ℤ) * ((KW N : ℕ) : ℤ) ≤ (((N + 4) * KW N : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have FS : (((KRS N + (N + 4) * KWW N : ℕ)) : ℤ) ≤ SPACE N := by exact_mod_cast hsp2
  have FK : ((KRS N : ℕ) : ℤ) = 55 * N + 45 + (((N + 4) * KW N : ℕ) : ℤ) := by rw [hKRS]; push_cast; ring
  have FC1 := hcr.1; have FC2 := hcr.2
  have FC1' : ((KRS N : ℕ) : ℤ) ≤ ((cellJ K N k jj ⟨j, hj⟩ : ℕ) : ℤ) := by unfold cellJ; exact_mod_cast FC1
  have FC2' : ((cellJ K N k jj ⟨j, hj⟩ : ℕ) : ℤ) < ((KRS N + (N + 4) * KWW N : ℕ) : ℤ) := by
    unfold cellJ; exact_mod_cast FC2
  have F01 : σ'.mem (cellJ K N k jj ⟨j, hj⟩) = 0 ∨ σ'.mem (cellJ K N k jj ⟨j, hj⟩) = 1 := by
    unfold cellJ; exact h01c
  have hKKz : (2 * (KK K : ℤ)) ≤ m := by exact_mod_cast hKKm
  push_cast at FS
  have FKG : ((KGS N : ℕ) : ℤ) = 55 * N + 45 := by rw [hKGS]; push_cast; ring
  and_intros
  all_goals first
    | exact True.intro
    | (simp only [Limits.Addr]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> split_ifs <;> omega)
    | omega
    | (rw [abs_le]; constructor <;> linarith only [FR1, FR2, FJ1, FJ2, FS, FK, FC1', FC2', hw, hN0, hSz, hrj.1, hrj.2])
    | (simp only [Limits.Addr]; constructor <;> linarith only [FT1, FT2, FS, FK, FKG, hsp', hN0, hSz, FC1', FC2'])
    | (rw [abs_le]; constructor <;> linarith only [FT1, FT2, FS, FK, FKG, hw, hN0, hSz])
    | (rw [abs_le]; constructor <;> rcases F01 with h | h <;> rw [h] <;> split_ifs <;> linarith)
    | skip
  · have FG := gcell_range N t j (by omega) (by omega)
    unfold gcell at FG
    have : ((KGS N + t * KW N + j : ℕ) : ℤ) < KRS N := by exact_mod_cast FG.2
    push_cast at this
    have X : (0 : ℤ) ≤ ((N : ℤ) + 4) * (KWW N : ℤ) := by positivity
    linarith only [this, FS, hsp', X]
  · simp only [State.setm_loc, State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    exact h16
  · intro i hi
    simp only [LJV, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hi
    simp only [State.setm_loc, State.setv_loc, Function.update_apply, i1, i2, i3, i4, i5, i6, i7, i8, i9,
      ↓reduceIte]
  · simp only [State.setm_mem, State.setv_mem]
    congr 1
    exact or_flag _ _ _ (if_congr qf rfl rfl)
theorem cellJ_range {N m R : ℕ} {K : Kernel (Fin m) ℤ} (hW : KWf N K R) (k jj j : ℕ) (hj : j < m)
    (hkK : k + jj ≤ KK K) :
    KRS N ≤ cellJ K N k jj ⟨j, hj⟩ ∧ cellJ K N k jj ⟨j, hj⟩ < KRS N + (N + 4) * KWW N := by
  obtain ⟨hmK, hRN, hr, -⟩ := hW
  have hmN : m ≤ 3 * N + 3 := hmK
  have hKKm := KK_le K
  have hrj := hr ⟨j, hj⟩
  have hact1 : (if K.kind ⟨j, hj⟩ = .active then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> simp
  unfold cellJ
  exact kcell_range N (K.r ⟨j, hj⟩).toNat (j + 1)
    (k + jj + (if K.kind ⟨j, hj⟩ = .active then 1 else 0)) (by omega)
    (by rw [KW_eq]; omega) (by
      have := hact1; rw [KW_eq]
      generalize (if K.kind ⟨j, hj⟩ = .active then 1 else 0 : ℕ) = x at this ⊢; omega)
theorem jjB_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (t e k jj u : ℕ) (hum : u < m)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (ht : σ.loc 3 = t) (he : σ.loc 4 = e) (hk : σ.loc 5 = k)
    (hKK : σ.loc 6 = KK K) (hjj : σ.loc 15 = jj) (hu : σ.loc 19 = u)
    (h20 : σ.loc 20 = if (K.kind ⟨u, hum⟩ = .active ∧ K.r ⟨u, hum⟩ = t ∧ ¬ eOpt e = some ⟨u, hum⟩)
      then 1 else 0)
    (h8 : σ.loc 8 = if tcLow K t e (u + 1) m then 1 else 0) (h9 : σ.loc 9 = tcU K t e (u + 1) m)
    (h10 : σ.loc 10 = tcG K t e (u + 1) m)
    (h21 : σ.loc 21 = if K.marked ⟨u, hum⟩ = true then 1 else 0)
    (hP : PMem K N t σ.mem) (htR : t < R) (hem : e ≤ m) (hkK : k ≤ KK K) (hjK : jj ≤ KK K - k) :
    Ends lim P d jjB σ (cJJ N) (fun σ' => (∀ a, σ'.mem a = if (∃ v : Fin m,
      fireJ K t e k jj ⟨u, hum⟩ v ∧ a = cellJ K N k jj v) then 1 else σ.mem a) ∧ Agree σ σ' LJJ) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb'
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hKKm := KK_le K
  have hTU : tcU K t e (u + 1) m ≤ m := cntP_le _ _
  have hTG : tcG K t e (u + 1) m ≤ m := cntP_le _ _
  unfold jjB
  refine wp_chain [flagS 12 (Light.v 9 <' Light.k 2 *' Light.v 15 +' Light.k 1),
    flagS 13 (Light.k 2 *' Light.v 15 <' Light.v 10 +' Light.k 1),
    .set 22 (Light.v 20 *' Light.v 8 *' Light.v 12 *' Light.v 13), .set 23 (Light.v 5 +' Light.v 15)]
    _ σ _ _ (by unfold cJJ; simp only [slist, scost, scost_flagS, Expr.cost, Cond.cost]; omega) ?_
  simp only [slist, wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq,
    bfl_lt, State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
    h8, h9, h10, h20, hjj, hk, Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
  simp only [b01_mul, abs_b01_le _ _ hw1, true_and, and_true]
  and_intros
  all_goals first
    | exact True.intro
    | (rw [abs_le]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> split_ifs <;> omega)
    | omega
    | skip
  have hk2 : 2 * (k + jj) < 4 * N + 20 := by omega
  have hPu : ((((K.kind ⟨u, hum⟩ = Kind.active ∧ K.r ⟨u, hum⟩ = (t : ℤ) ∧ ¬eOpt e = some ⟨u, hum⟩) ∧
      tcLow K t e (u + 1) m) ∧ ((tcU K t e (u + 1) m : ℕ) : ℤ) < 2 * (jj : ℤ) + 1) ∧
      2 * (jj : ℤ) < ((tcG K t e (u + 1) m : ℕ) : ℤ) + 1) ↔
      ((K.kind ⟨u, hum⟩ = Kind.active ∧ K.r ⟨u, hum⟩ = (t : ℤ) ∧ ¬eOpt e = some ⟨u, hum⟩) ∧
        TierOK K t (eOpt e) (some ⟨u, hum⟩) jj) := by
    rw [← eOpt_succ ⟨u, hum⟩, tierOK_iff]
    simp only [Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨a, b, by omega, by omega⟩
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨a, b⟩, by omega⟩, by omega⟩
  rw [b01_congr _ _ hPu]
  let Pu : Prop := (K.kind ⟨u, hum⟩ = Kind.active ∧ K.r ⟨u, hum⟩ = (t : ℤ) ∧ ¬eOpt e = some ⟨u, hum⟩) ∧
    TierOK K t (eOpt e) (some ⟨u, hum⟩) jj
  let I : ℕ → State → Prop := fun j σ' =>
    (∀ a, σ'.mem a = if (∃ v : Fin m, v.val < j ∧ fireJ K t e k jj ⟨u, hum⟩ v ∧
      a = cellJ K N k jj v) then 1 else σ.mem a) ∧ Agree σ σ' LJJ ∧ σ'.loc 16 = j ∧
      σ'.loc 22 = (if Pu then 1 else 0) ∧ σ'.loc 23 = (k : ℤ) + jj ∧ PMem K N t σ'.mem
  refine forWL' (I := I) 0 m (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    (by push_cast; linarith) ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨fun a => by simp, ?_, by simp, by simp [Pu], by simp, by simpa using hP⟩
    intro i hi
    simp only [LJJ, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [State.setv_loc, hi]
  · rintro j σ' - - ⟨-, hag, h16, -⟩
    refine ⟨h16, trivial, ?_⟩
    simp only [Expr.val]; rw [hag 1 (by simp [LJJ]), hm1]
  · rintro j σ' - hj ⟨hmem', hag, h16, h22, h23, hP'⟩
    have hb' : KBase σ' N := KBase.agree hb hag (by simp [LJJ] <;> omega)
    have g3 := hag 3 (by simp [LJJ]); have g4 := hag 4 (by simp [LJJ])
    have g6 := hag 6 (by simp [LJJ]); have g19 := hag 19 (by simp [LJJ])
    have g21 := hag 21 (by simp [LJJ])
    have hcr := cellJ_range hW k jj j hj (by omega)
    refine wp_mono jvB ?_ (jvB_spec hok hW σ' t e k jj u j hum hj hb' (by rw [g3, ht]) (by rw [g4, he])
      (by rw [g6, hKK]) h16 (by rw [g19, hu]) (by rw [g21, h21]) h22 h23 hP' htR hem hkK hjK)
    rintro σ'' ⟨h16', hag', hm''⟩
    refine ⟨h16', fun a => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [State.setv_mem, hm'']
      rw [upd_or _ _ σ.mem σ'.mem _ hmem' a]
      congr 1; apply propext
      rw [exFin_succ (fun v => fireJ K t e k jj ⟨u, hum⟩ v ∧ a = cellJ K N k jj v) j hj]
    · intro i hi
      have hi' : i ∉ LJV := by
        simp only [LJJ, LJV, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi ⊢; omega
      simp only [State.setv_loc, Function.update_apply]
      rw [if_neg (by simp only [LJJ, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; omega),
        hag' i hi', hag i hi]
    · simp
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [hag' 22 (by simp [LJV]), h22]
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [hag' 23 (by simp [LJV]), h23]
    · simp only [State.setv_mem, hm'']
      refine PMem_upd (fun a => fireJ K t e k jj ⟨u, hum⟩ ⟨j, hj⟩ ∧ a = cellJ K N k jj ⟨j, hj⟩) hP' hmK
        (fun a ha => by rw [ha.2]; exact hcr) (fun a => ?_) (by omega)
      rw [Function.update_apply]
      by_cases hac : a = cellJ K N k jj ⟨j, hj⟩
      · subst hac; by_cases hF : fireJ K t e k jj ⟨u, hum⟩ ⟨j, hj⟩ <;> simp [hF]
      · simp [hac]
  · unfold cJJ; simp only [Expr.cost, forOv, scost, jvB, scost_flagS, Cond.cost, slist]
    norm_num
    generalize 4 * N + 8 = L
    omega
  · rintro σ' ⟨h1, h2, -⟩
    refine ⟨fun a => ?_, h2⟩
    rw [h1 a]; congr 1; apply propext; constructor
    · rintro ⟨v, -, h⟩; exact ⟨v, h⟩
    · rintro ⟨v, h⟩; exact ⟨v, v.isLt, h⟩
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem ite_comp (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] (m0 m1 m2 : ℕ → ℤ)
    (h1 : ∀ a, m1 a = if B a then 1 else m0 a) (h2 : ∀ a, m2 a = if A a then 1 else m1 a) (a : ℕ) :
    m2 a = if (B a ∨ A a) then 1 else m0 a := by
  rw [h2, h1]; by_cases hA : A a <;> by_cases hB : B a <;> simp [hA, hB]
theorem exJJ_succ {m : ℕ} (p : Fin m → ℕ → Prop) (j : ℕ) :
    (∃ (v : Fin m) (jj : ℕ), jj < j + 1 ∧ p v jj) ↔
      (∃ (v : Fin m) (jj : ℕ), jj < j ∧ p v jj) ∨ ∃ v, p v j := by
  constructor
  · rintro ⟨v, jj, h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
    · exact Or.inl ⟨v, jj, h1, h2⟩
    · exact Or.inr ⟨v, h2⟩
  · rintro (⟨v, jj, h1, h2⟩ | ⟨v, h2⟩)
    · exact ⟨v, jj, by omega, h2⟩
    · exact ⟨v, j, by omega, h2⟩
def LJU : List ℕ := [7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27,
  40, 41, 42, 43, 44, 45, 46]
def cJU (N : ℕ) : ℕ := 600 + (4 * N + 8) * 400 + (4 * N + 8) * (30 + cJJ N)
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem juLoop_spec {N m R h0 : ℕ} (hok : OkL lim N d h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ σ3 : State) (t e k u : ℕ) (hum : u < m) (hb3 : KBase σ3 N)
    (s1 : σ3.loc 1 = m) (s3 : σ3.loc 3 = t) (s4 : σ3.loc 4 = e) (s5 : σ3.loc 5 = k)
    (s6 : σ3.loc 6 = KK K) (s19 : σ3.loc 19 = u)
    (s20 : σ3.loc 20 = if (K.kind ⟨u, hum⟩ = Kind.active ∧ K.r ⟨u, hum⟩ = t ∧
      ¬eOpt e = some ⟨u, hum⟩) then 1 else 0)
    (s8 : σ3.loc 8 = if tcLow K t e (u + 1) m then 1 else 0) (s9 : σ3.loc 9 = tcU K t e (u + 1) m)
    (s10 : σ3.loc 10 = tcG K t e (u + 1) m)
    (s21 : σ3.loc 21 = if K.marked ⟨u, hum⟩ = true then 1 else 0)
    (hm3 : σ3.mem = σ.mem) (hP : PMem K N t σ.mem) (htR : t < R) (hem : e ≤ m) (hkK : k ≤ KK K)
    (T : ℕ) (hT : 1 + 6 + 4 + (4 * N + 8) * (forOv (Light.v 6 -' Light.v 5 +' Light.k 1) + cJJ N) ≤ T) :
    Ends lim P d (forL 15 (Light.k 0) (Light.v 6 -' Light.v 5 +' Light.k 1) jjB) σ3 T (fun σ' =>
      (∀ a, σ'.mem a = if (∃ (v : Fin m) (jj : ℕ), jj < KK K - k + 1 ∧ fireJ K t e k jj ⟨u, hum⟩ v ∧
        a = cellJ K N k jj v) then 1 else σ.mem a) ∧ Agree σ3 σ' (15 :: LJJ)) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hKKm := KK_le K
  let I : ℕ → State → Prop := fun jj σ' => σ'.loc 15 = jj ∧ Agree σ3 σ' (15 :: LJJ) ∧
    (∀ a, σ'.mem a = if (∃ (v : Fin m) (jj' : ℕ), jj' < jj ∧ fireJ K t e k jj' ⟨u, hum⟩ v ∧
      a = cellJ K N k jj' v) then 1 else σ.mem a) ∧ PMem K N t σ'.mem
  have hsub : ∀ σ' : State, Agree σ3 σ' (15 :: LJJ) → ∀ i, i ∉ (15 :: LJJ) → σ'.loc i = σ3.loc i :=
    fun σ' h => h
  have hnw : ((KK K - k + 1 : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h1 : ((KK K - k + 1 : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast (by omega : KK K - k + 1 ≤ m + 1)
    have h2 : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    linarith
  refine forGL' (I := I) 0 (KK K - k + 1) (cJJ N) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, Agree.setv _ (by simp) (Agree.refl _ _), fun a => by simp [hm3], ?_⟩
    simpa [hm3] using hP
  · rintro j σ' - - ⟨h15, hag, -⟩
    refine ⟨h15, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval]
      rw [hag 6 (by simp [LJJ]), hag 5 (by simp [LJJ]), s6, s5]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    · simp only [Expr.val, Op.eval, Nat.cast_one]
      rw [hag 6 (by simp [LJJ]), hag 5 (by simp [LJJ]), s6, s5]; push_cast; omega
  · rintro jj σ' - hjj ⟨h15, hag, hmem', hP'⟩
    have gl : ∀ i, i ∉ (15 :: LJJ) → σ'.loc i = σ3.loc i := hag
    have hb' : KBase σ' N := KBase.agree hb3 hag (by simp [LJJ] <;> omega)
    refine Ends.mono (jjB_spec hok hW σ' t e k jj u hum hb'
      (by rw [gl 1 (by simp [LJJ]), s1]) (by rw [gl 3 (by simp [LJJ]), s3])
      (by rw [gl 4 (by simp [LJJ]), s4]) (by rw [gl 5 (by simp [LJJ]), s5])
      (by rw [gl 6 (by simp [LJJ]), s6]) h15 (by rw [gl 19 (by simp [LJJ]), s19])
      (by rw [gl 20 (by simp [LJJ]), s20]) (by rw [gl 8 (by simp [LJJ]), s8])
      (by rw [gl 9 (by simp [LJJ]), s9]) (by rw [gl 10 (by simp [LJJ]), s10])
      (by rw [gl 21 (by simp [LJJ]), s21]) hP' htR hem hkK (by omega)) le_rfl ?_
    rintro σ'' ⟨hm'', hag''⟩
    refine ⟨by rw [hag'' 15 (by simp [LJJ]), h15], ?_⟩
    simp only [I]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact Agree.setv _ (by simp) (Agree.trans hag hag'' (fun i hi => List.mem_cons_of_mem _ hi))
    · intro a
      simp only [State.setv_mem]
      rw [ite_comp _ _ σ.mem σ'.mem σ''.mem hmem' (fun a => (hm'' a).trans (if_congr Iff.rfl rfl rfl)) a]
      congr 1; apply propext
      rw [exJJ_succ (fun v jj' => fireJ K t e k jj' ⟨u, hum⟩ v ∧ a = cellJ K N k jj' v) jj]
    · simp only [State.setv_mem]
      refine PMem_upd (fun a => ∃ v : Fin m, fireJ K t e k jj ⟨u, hum⟩ v ∧ a = cellJ K N k jj v) hP' hmK
        (fun a ⟨v, _, hv⟩ => by rw [hv]; exact cellJ_range hW k jj v.val v.isLt (by omega))
        (fun a => by rw [hm'' a]; split_ifs <;> rfl) (by omega)
  · simp only [Expr.cost] at hT ⊢; omega
  · rintro σ' ⟨-, hag, hmem', -⟩
    exact ⟨hmem', hag⟩
theorem juTail_spec {N m R h0 : ℕ} (hok : OkL lim N d h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ σ1 : State) (t e k u : ℕ) (hum : u < m)
    (hb : KBase σ1 N) (hm1 : σ1.loc 1 = m) (ht : σ1.loc 3 = t) (he : σ1.loc 4 = e)
    (hk : σ1.loc 5 = k) (hKK : σ1.loc 6 = KK K) (hu : σ1.loc 19 = u) (h7 : σ1.loc 7 = u + 1)
    (h20 : σ1.loc 20 = if (K.kind ⟨u, hum⟩ = Kind.active ∧ K.r ⟨u, hum⟩ = t ∧
      ¬eOpt e = some ⟨u, hum⟩) then 1 else 0)
    (hmm : σ1.mem = σ.mem) (hP : PMem K N t σ.mem) (htR : t < R) (hem : e ≤ m) (hkK : k ≤ KK K)
    (T : ℕ) (hT : cTC m + 20 + (11 + (4 * N + 8) * (forOv (Light.v 6 -' Light.v 5 +' Light.k 1) + cJJ N))
      ≤ T) :
    Ends lim P d (tcB ;; flagS 21 (M (Light.v 31 +' Light.v 19) =' Light.k 1) ;;
        forL 15 (Light.k 0) (Light.v 6 -' Light.v 5 +' Light.k 1) jjB) σ1 T (fun σ' =>
      (∀ a, σ'.mem a = if (∃ (v : Fin m) (jj : ℕ), jj < KK K - k + 1 ∧ fireJ K t e k jj ⟨u, hum⟩ v ∧
        a = cellJ K N k jj v) then 1 else σ.mem a) ∧ Agree σ1 σ' LJU) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb'
  have hl2 := KMARK_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hK := hP.1
  have emk := karr_mark hK u hum
  refine Ends.seqB (T₁ := cTC m) (by omega) (Ends.mono (tcB_spec hok (hmm ▸ hK) hW σ1 t e (u + 1) hb hm1
    rfl ht he (by rw [h7]; push_cast; rfl) (by omega) hem (by omega)) le_rfl ?_)
  rintro σ2 ⟨hm2, hag2, h8, h9, h10⟩
  have g : ∀ i, i ∉ LTC → σ2.loc i = σ1.loc i := hag2
  have f31 : σ2.loc 31 = KMARK N := by rw [g 31 (by decide), hb31]
  have f19 : σ2.loc 19 = u := by rw [g 19 (by decide), hu]
  have hmk : σ2.mem (KMARK N + u) = if K.marked ⟨u, hum⟩ = true then 1 else 0 := by
    rw [hm2, hmm]; exact emk
  refine flagB hw1 ?_ (by simp only [scost_flagS, Expr.cost, Cond.cost]; omega) ?_
  · simp only [Cond.Safe, Expr.Safe, Expr.val, f31, f19, Op.eval, toNat_add_cast, Limits.Addr]
    and_intros
    all_goals first
      | exact True.intro
      | (rw [abs_le]; constructor <;> omega)
      | omega
  have hbf : bfl (M (Light.v 31 +' Light.v 19) =' Light.k 1) σ2 =
      if K.marked ⟨u, hum⟩ = true then 1 else 0 := by
    simp only [bfl_eq, Expr.val, f31, f19, Op.eval, toNat_add_cast, hmk, Nat.cast_one]
    exact b01_congr _ _ (b01_eq_one _)
  rw [hbf]
  have g3 : ∀ i, i ≠ 21 → i ∉ LTC →
      (σ2.setv 21 (if K.marked ⟨u, hum⟩ = true then 1 else 0)).loc i = σ1.loc i := by
    intro i a7 a6
    simp only [State.setv_loc, Function.update_apply, a7, ↓reduceIte]; exact g i a6
  have hag3 : Agree σ1 (σ2.setv 21 (if K.marked ⟨u, hum⟩ = true then 1 else 0)) LJU := by
    intro i hi
    refine g3 i (fun h => hi (by subst h; decide)) (fun h => hi ?_)
    simp only [LTC, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  have hb3 := KBase.agree hb hag3 (by
    intro i hi; simp only [LJU, List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
  refine Ends.mono (juLoop_spec hok hW σ _ t e k u hum hb3
    (by rw [g3 1 (by decide) (by decide), hm1]) (by rw [g3 3 (by decide) (by decide), ht])
    (by rw [g3 4 (by decide) (by decide), he]) (by rw [g3 5 (by decide) (by decide), hk])
    (by rw [g3 6 (by decide) (by decide), hKK]) (by rw [g3 19 (by decide) (by decide), hu])
    (by rw [g3 20 (by decide) (by decide), h20])
    (by simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact h8)
    (by simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact h9)
    (by simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact h10)
    (by simp only [State.setv_loc, Function.update_apply, ↓reduceIte])
    (by simp only [State.setv_mem, hm2, hmm]) hP htR hem hkK _ le_rfl) (by
      simp only [scost_flagS, Expr.cost, Cond.cost]; omega) ?_
  rintro σ' ⟨hmem', hag⟩
  refine ⟨hmem', Agree.trans hag3 hag ?_⟩
  intro i hi; simp only [LJJ, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
theorem juB_spec {N m R h0 : ℕ} (hok : OkL lim N d h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (t e k u : ℕ) (hum : u < m)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (ht : σ.loc 3 = t) (he : σ.loc 4 = e) (hk : σ.loc 5 = k)
    (hKK : σ.loc 6 = KK K) (hu : σ.loc 19 = u)
    (hP : PMem K N t σ.mem) (htR : t < R) (hem : e ≤ m) (hkK : k ≤ KK K) :
    Ends lim P d juB σ (cJU N) (fun σ' => (∀ a, σ'.mem a = if (∃ (v : Fin m) (jj : ℕ),
      jj < KK K - k + 1 ∧ fireJ K t e k jj ⟨u, hum⟩ v ∧ a = cellJ K N k jj v) then 1 else σ.mem a) ∧
      Agree σ σ' LJU) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb'
  have hl1 := KKIND2_eq N; have hl3 := KR_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hK := hP.1
  have ekd := karr_kind hK u hum
  have erd := karr_r hK u hum
  have q14 : (((e : ℕ) : ℤ) = ((u : ℕ) : ℤ) + 1) ↔ eOpt e = some ⟨u, hum⟩ :=
    (eOpt_eq_some e hem ⟨u, hum⟩).symm
  have hcT : cTC m ≤ 20 + (4 * N + 8) * 400 := by unfold cTC; nlinarith
  unfold juB
  refine wp_chain [flagS 12 (M (Light.v 30 +' Light.v 19) =' Light.k 0),
    flagS 13 (M (Light.v 32 +' Light.v 19) =' Light.v 3),
    flagS 14 (Light.v 4 =' Light.v 19 +' Light.k 1),
    .set 20 (Light.v 12 *' Light.v 13 *' (Light.k 1 -' Light.v 14)),
    .set 7 (Light.v 19 +' Light.k 1)]
    _ σ _ _ (by unfold cJU; simp only [slist, scost, scost_flagS, Expr.cost, Cond.cost]; omega) ?_
  have hag1 : ∀ (a12 a13 a14 a20 a7 : ℤ), Agree σ (((((σ.setv 12 a12).setv 13 a13).setv 14 a14).setv 20
      a20).setv 7 a7) [7, 12, 13, 14, 20] := by
    intro a12 a13 a14 a20 a7 i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨i1, i2, i3, i4, i5⟩ := hi
    simp only [State.setv_loc, Function.update_apply, i1, i2, i3, i4, i5, ↓reduceIte]
  simp only [slist, wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq,
    State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
    hb30, hb32, hu, ht, he, Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
  simp only [toNat_add_cast, ekd, erd, q14, kindCode_eq0, b01_mul, one_sub_b01, abs_b01_le _ _ hw1,
    true_and, and_true]
  and_intros
  all_goals first
    | exact True.intro
    | (simp only [Limits.Addr]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> split_ifs <;> omega)
    | omega
    | skip
  have hA := hag1 (if K.kind ⟨u, hum⟩ = Kind.active then 1 else 0) (if K.r ⟨u, hum⟩ = ↑t then 1 else 0)
    (if eOpt e = some ⟨u, hum⟩ then 1 else 0)
    (if (K.kind ⟨u, hum⟩ = Kind.active ∧ K.r ⟨u, hum⟩ = ↑t) ∧ ¬eOpt e = some ⟨u, hum⟩ then 1 else 0)
    ((u : ℤ) + 1)
  refine Ends.mono (juTail_spec hok hW σ _ t e k u hum (KBase.agree hb hA (by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega))
    (by rw [hA 1 (by decide), hm1]) (by rw [hA 3 (by decide), ht]) (by rw [hA 4 (by decide), he])
    (by rw [hA 5 (by decide), hk]) (by rw [hA 6 (by decide), hKK]) (by rw [hA 19 (by decide), hu])
    (by simp only [State.setv_loc, Function.update_apply, ↓reduceIte])
    (by simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        exact b01_congr _ _ and_assoc)
    (by simp only [State.setv_mem]) hP htR hem hkK _ le_rfl) ?_ ?_
  · simp only [slist, scost, scost_flagS, Expr.cost, Cond.cost, forOv]; unfold cJU
    have : cTC m ≤ 20 + (4 * N + 8) * 400 := hcT
    generalize cTC m = A at this ⊢; generalize cJJ N = B; generalize 4 * N + 8 = L at this ⊢
    ring_nf; omega
  · rintro σ' ⟨hmem', hag⟩
    refine ⟨hmem', Agree.trans (Agree.mono hA ?_) hag (fun i hi => hi)⟩
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h|h|h|h|h <;> subst h <;> decide
end
end WSR.KMP


