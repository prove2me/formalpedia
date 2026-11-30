-- Prove2me | Definitions.hex_84.hex_8c.Def_WSR_PKMe
-- name    : WSR_PKMe
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T01:11:27.05354+00:00
-- url     : https://prove2.me/theorems/848c76f1-c3d2-5496-9061-6c6ad9d6c604
-- title:
--   Two-master roommates program verification unit WSR_PKMe
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_d6.hex_0f.Def_WSR_PKMd
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
def LNXB : List ℕ := [12, 13, 14, 16, 17, 18]
theorem nxCell (N t k jj : ℕ) :
    ((KRS N : ℕ) : ℤ) + (((t : ℕ) : ℤ) + 1) * ((KWW N : ℕ) : ℤ) + ((k : ℕ) : ℤ) + ((jj : ℕ) : ℤ) =
      ((kcell N (t + 1) 0 (k + jj) : ℕ) : ℤ) := by
  unfold kcell; push_cast; ring
section
variable {lim : Limits} {P : Program} {d : ℕ}
set_option maxHeartbeats 1000000 in
theorem nxBody_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ' : State) (t e k jj : ℕ)
    (hb : KBase σ' N) (h2 : σ'.loc 2 = R) (ht : σ'.loc 3 = t) (hk : σ'.loc 5 = k)
    (h8 : σ'.loc 8 = if tcLow K t e 0 m then 1 else 0) (h9 : σ'.loc 9 = tcU K t e 0 m)
    (h10 : σ'.loc 10 = tcG K t e 0 m) (h15 : σ'.loc 15 = jj)
    (hP' : PMem K N t σ'.mem) (htR : t < R) (hkK : k ≤ KK K) (hjK : jj ≤ KK K - k) :
    wp lim (flagS 12 (Light.v 9 <' Light.k 2 *' Light.v 15 +' Light.k 1) ;;
      flagS 13 (Light.k 2 *' Light.v 15 <' Light.v 10 +' Light.k 1) ;;
      flagS 14 (Light.k 0 -' Light.k 2 *' (Light.v 5 +' Light.v 15) -' Light.k 1 <'
        M (Light.v 34 +' Light.v 3 +' Light.k 1)) ;;
      flagS 16 (Light.v 3 +' Light.k 1 <' Light.v 2) ;;
      .set 17 (Light.v 8 *' Light.v 12 *' Light.v 13 *' Light.v 14 *' Light.v 16) ;;
      .set 18 (Light.v 37 +' (Light.v 3 +' Light.k 1) *' Light.v 38 +' Light.v 5 +' Light.v 15) ;;
      .store (Light.v 18) (M (Light.v 18) +' Light.v 17 -' M (Light.v 18) *' Light.v 17))
      (fun σ'' => σ''.loc 15 = jj ∧ Agree σ' σ'' LNXB ∧
        σ''.mem = Function.update σ'.mem (kcell N (t + 1) 0 (k + jj))
          (if fireN K R t e k jj then 1 else σ'.mem (kcell N (t + 1) 0 (k + jj)))) σ' := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb'
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hKKm := KK_le K
  have hTU : tcU K t e 0 m ≤ m := cntP_le _ _
  have hTG : tcG K t e 0 m ≤ m := cntP_le _ _
  obtain ⟨hK', hG', hS0', h01⟩ := hP'
  have hSb := S0_bound K (t : ℤ)
  have hl5 : KSS N = 52 * N + 40 := KMS_eq N
  have ea : (((KSS N : ℕ) : ℤ) + ((t : ℕ) : ℤ) + 1).toNat = KSS N + t + 1 := by omega
  have hcr := kcell_range N (t + 1) 0 (k + jj) (by omega) (by rw [KW_eq]; omega)
    (by rw [KW_eq]; omega)
  have h01c := h01 _ hcr.1 hcr.2
  simp only [wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq, bfl_lt,
    State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
    h2, ht, hk, h8, h9, h10, h15, hb34, hb37, hb38, Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
  simp only [ea, hS0', nxCell, Int.toNat_natCast, b01_mul, abs_b01_le _ _ hw1, true_and, and_true]
  have e0 : (eOpt 0 : Option (Fin m)) = none := (eOpt_none_iff 0 (Nat.zero_le m)).2 rfl
  have qf : ((((tcLow K t e 0 m ∧ ((tcU K t e 0 m : ℕ) : ℤ) < 2 * (jj : ℤ) + 1) ∧
      2 * (jj : ℤ) < ((tcG K t e 0 m : ℕ) : ℤ) + 1) ∧ 0 - 2 * ((k : ℤ) + jj) - 1 < S0 K t) ∧
      (t : ℤ) + 1 < R) ↔ fireN K R t e k jj := by
    unfold fireN; rw [← e0, tierOK_iff]; push_cast
    constructor
    · rintro ⟨⟨⟨⟨a, b⟩, c⟩, f⟩, g⟩; exact ⟨⟨a, by omega, by omega⟩, by omega, g⟩
    · rintro ⟨⟨a, b, c⟩, f, g⟩; exact ⟨⟨⟨⟨a, by omega⟩, by omega⟩, by omega⟩, g⟩
  simp only [qf]
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hsp' : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have hsp2 := (space_big N).2.1
  have hKRS := (space_big N).2.2.2.1
  have FS : (((KRS N + (N + 4) * KWW N : ℕ)) : ℤ) ≤ SPACE N := by exact_mod_cast hsp2
  push_cast at FS
  have FT1 : (0 : ℤ) ≤ ((t : ℤ) + 1) * ((KWW N : ℕ) : ℤ) := by positivity
  have FT2 : ((t : ℤ) + 1) * ((KWW N : ℕ) : ℤ) ≤ ((N : ℤ) + 4) * ((KWW N : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have FK0 : (0 : ℤ) ≤ ((KRS N : ℕ) : ℤ) := by positivity
  have FC1' : ((KRS N : ℕ) : ℤ) ≤ ((kcell N (t + 1) 0 (k + jj) : ℕ) : ℤ) := by exact_mod_cast hcr.1
  have FC2' : ((kcell N (t + 1) 0 (k + jj) : ℕ) : ℤ) < ((KRS N : ℕ) : ℤ) + ((N : ℤ) + 4) * ((KWW N : ℕ) : ℤ) := by
    have := hcr.2; zify at this; push_cast at this; exact this
  have F01 : σ'.mem (kcell N (t + 1) 0 (k + jj)) = 0 ∨ σ'.mem (kcell N (t + 1) 0 (k + jj)) = 1 := h01c
  have hKKz : (2 * (KK K : ℤ)) ≤ m := by exact_mod_cast hKKm
  have hmz : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
  have hKSS : ((KSS N : ℕ) : ℤ) = 52 * N + 40 := by rw [hl5]; push_cast; ring
  and_intros
  all_goals first
    | exact True.intro
    | (simp only [Limits.Addr]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> split_ifs <;> omega)
    | omega
    | (rw [abs_le]; constructor <;> linarith only [FT1, FT2, FS, FK0, hw, hN0, hSz])
    | (simp only [Limits.Addr]; constructor <;> linarith only [FS, hsp', FC1', FC2', FK0])
    | (rw [abs_le]; constructor <;> linarith only [FS, hw, hN0, hSz, FC1', FC2', FK0])
    | (rw [abs_le]; constructor <;> rcases F01 with h | h <;> rw [h] <;> split_ifs <;> linarith)
    | skip
  · simp only [State.setm_loc, State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    exact h15
  · intro i hi
    simp only [LNXB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hi
    simp only [State.setm_loc, State.setv_loc, Function.update_apply, i1, i2, i3, i4, i5, i6, ↓reduceIte]
  · simp only [State.setm_mem, State.setv_mem]
    congr 1
    exact or_flag _ _ _ rfl
theorem NW_succ {m : ℕ} (K : Kernel (Fin m) ℤ) (R N t e k jj a : ℕ) :
    NW K R N t e k (jj + 1) a ↔ NW K R N t e k jj a ∨ (fireN K R t e k jj ∧ a = kcell N (t + 1) 0 (k + jj)) := by
  unfold NW
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
    · exact Or.inl ⟨j, h1, h2, h3⟩
    · exact Or.inr ⟨h2, h3⟩
  · rintro (⟨j, h1, h2, h3⟩ | ⟨h2, h3⟩)
    · exact ⟨j, by omega, h2, h3⟩
    · exact ⟨jj, by omega, h2, h3⟩
def LNX : List ℕ := [15, 12, 13, 14, 16, 17, 18]
def cNX (N : ℕ) : ℕ := 100 + (4 * N + 8) * 200
theorem nxB_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (t e k : ℕ)
    (hb : KBase σ N) (h2 : σ.loc 2 = R) (ht : σ.loc 3 = t) (hk : σ.loc 5 = k) (hKK : σ.loc 6 = KK K)
    (h8 : σ.loc 8 = if tcLow K t e 0 m then 1 else 0) (h9 : σ.loc 9 = tcU K t e 0 m)
    (h10 : σ.loc 10 = tcG K t e 0 m)
    (hP : PMem K N t σ.mem) (htR : t < R) (hkK : k ≤ KK K) :
    Ends lim P d nxB σ (cNX N) (fun σ' =>
      (∀ a, σ'.mem a = if NW K R N t e k (KK K - k + 1) a then 1 else σ.mem a) ∧ Agree σ σ' LNX ∧
      PMem K N t σ'.mem) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hKKm := KK_le K
  have hnw : ((KK K - k + 1 : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h1 : ((KK K - k + 1 : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast (by omega : KK K - k + 1 ≤ m + 1)
    have h2 : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    linarith
  let I : ℕ → State → Prop := fun jj σ' => σ'.loc 15 = jj ∧ Agree σ σ' LNX ∧
    (∀ a, σ'.mem a = if NW K R N t e k jj a then 1 else σ.mem a) ∧ PMem K N t σ'.mem
  unfold nxB
  refine forWL' (I := I) 0 (KK K - k + 1) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, Agree.setv _ (by decide) (Agree.refl _ _), fun a => ?_, by simpa using hP⟩
    simp only [State.setv_mem]
    rw [if_neg]; rintro ⟨j, hj, -⟩; omega
  · rintro j σ' - - ⟨h15, hag, -⟩
    refine ⟨h15, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval]
      rw [hag 6 (by decide), hag 5 (by decide), hKK, hk]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    · simp only [Expr.val, Op.eval, Nat.cast_one]
      rw [hag 6 (by decide), hag 5 (by decide), hKK, hk]; push_cast; omega
  · rintro jj σ' - hjj ⟨h15, hag, hmem', hP'⟩
    have hb' : KBase σ' N := KBase.agree hb hag (by
      intro i hi; simp only [LNX, List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
    have hcr := kcell_range N (t + 1) 0 (k + jj) (by omega) (by rw [KW_eq]; omega)
      (by rw [KW_eq]; omega)
    refine wp_mono _ ?_ (nxBody_spec hok hW σ' t e k jj hb' (by rw [hag 2 (by decide), h2])
      (by rw [hag 3 (by decide), ht]) (by rw [hag 5 (by decide), hk]) (by rw [hag 8 (by decide), h8])
      (by rw [hag 9 (by decide), h9]) (by rw [hag 10 (by decide), h10]) h15 hP' htR hkK (by omega))
    rintro σ'' ⟨h15', hag', hm''⟩
    refine ⟨h15', ?_⟩
    simp only [I]
    refine ⟨by simp, Agree.setv _ (by decide) (Agree.trans hag hag' ?_), fun a => ?_, ?_⟩
    · intro i hi; simp only [LNXB, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h|h|h|h|h|h <;> subst h <;> decide
    · simp only [State.setv_mem, hm'']
      rw [upd_or _ _ σ.mem σ'.mem _ hmem' a]
      congr 1; apply propext
      rw [NW_succ]
    · simp only [State.setv_mem, hm'']
      refine PMem_upd (fun a => fireN K R t e k jj ∧ a = kcell N (t + 1) 0 (k + jj)) hP' hmK
        (fun a ha => by rw [ha.2]; exact hcr) (fun a => ?_) (by omega)
      rw [Function.update_apply]
      by_cases hac : a = kcell N (t + 1) 0 (k + jj)
      · subst hac; by_cases hF : fireN K R t e k jj <;> simp [hF]
      · simp [hac]
  · unfold cNX; simp only [Expr.cost, forOv, scost, scost_flagS, Cond.cost]
    norm_num
    generalize 4 * N + 8 = L
    omega
  · rintro σ' ⟨-, hag, hmem', hP'⟩
    exact ⟨hmem', hag, hP'⟩
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem exU_succ {m : ℕ} (p : Fin m → Prop) (u : ℕ) (hu : u < m) :
    (∃ uu : Fin m, uu.val < u + 1 ∧ p uu) ↔ (∃ uu : Fin m, uu.val < u ∧ p uu) ∨ p ⟨u, hu⟩ := by
  constructor
  · rintro ⟨uu, h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
    · exact Or.inl ⟨uu, h1, h2⟩
    · right; have : uu = ⟨u, hu⟩ := Fin.ext h1
      rw [← this]; exact h2
  · rintro (⟨uu, h1, h2⟩ | h2)
    · exact ⟨uu, by omega, h2⟩
    · exact ⟨⟨u, hu⟩, by simp, h2⟩
def PushSet {m : ℕ} (K : Kernel (Fin m) ℤ) (R N t e k a : ℕ) : Prop :=
  ∃ t' e' k' : ℕ, t' < N + 4 ∧ e' ≤ m ∧ k' ≤ KK K ∧ a = kcell N t' e' k' ∧
    KArc K R ⟨(t : ℤ), eOpt e, k⟩ ⟨(t' : ℤ), eOpt e', k'⟩
def cPush (N : ℕ) : ℕ := 1000 + (4 * N + 8) * 1000 + (4 * N + 8) * (10 + cJU N)
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem pushLoop_spec {N m R h0 : ℕ} (hok : OkL lim N d h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (mem : ℕ → ℤ) (σ3 : State) (t e k : ℕ) (hb3 : KBase σ3 N)
    (s1 : σ3.loc 1 = m) (s3 : σ3.loc 3 = t) (s4 : σ3.loc 4 = e) (s5 : σ3.loc 5 = k)
    (s6 : σ3.loc 6 = KK K)
    (hm3 : ∀ a, σ3.mem a = if NW K R N t e k (KK K - k + 1) a then 1 else mem a)
    (hP3 : PMem K N t σ3.mem) (htR : t < R) (hem : e ≤ m) (hkK : k ≤ KK K)
    (T : ℕ) (hT : 1 + 1 + 4 + (4 * N + 8) * (forOv (Light.v 1) + cJU N) ≤ T) :
    Ends lim P d (forL 19 (Light.k 0) (Light.v 1) juB) σ3 T (fun σ' =>
      ∀ a, σ'.mem a = if (NW K R N t e k (KK K - k + 1) a ∨ ∃ (uu v : Fin m) (jj : ℕ),
        jj < KK K - k + 1 ∧ fireJ K t e k jj uu v ∧ a = cellJ K N k jj v) then 1 else mem a) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hnw : ((m : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h2 : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    linarith
  let I : ℕ → State → Prop := fun u σ' => σ'.loc 19 = u ∧ Agree σ3 σ' (19 :: LJU) ∧
    (∀ a, σ'.mem a = if (NW K R N t e k (KK K - k + 1) a ∨ ∃ (uu v : Fin m) (jj : ℕ), uu.val < u ∧
      jj < KK K - k + 1 ∧ fireJ K t e k jj uu v ∧ a = cellJ K N k jj v) then 1 else mem a) ∧
    PMem K N t σ'.mem
  refine forGL' (I := I) 0 m (cJU N) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, Agree.setv _ (by simp) (Agree.refl _ _), fun a => ?_, by simpa using hP3⟩
    simp only [State.setv_mem, hm3 a]
    congr 1; apply propext
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨uu, -, -, h, -⟩)
      · exact h
      · omega
  · rintro j σ' - - ⟨h19, hag, -⟩
    refine ⟨h19, trivial, ?_⟩
    simp only [Expr.val]; rw [hag 1 (by decide), s1]
  · rintro u σ' - hu ⟨h19, hag, hmem', hP'⟩
    have hb' : KBase σ' N := KBase.agree hb3 hag (by
      intro i hi; simp only [LJU, List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
    refine Ends.mono (juB_spec hok hW σ' t e k u hu hb' (by rw [hag 1 (by decide), s1])
      (by rw [hag 3 (by decide), s3]) (by rw [hag 4 (by decide), s4]) (by rw [hag 5 (by decide), s5])
      (by rw [hag 6 (by decide), s6]) h19 hP' htR hem hkK) le_rfl ?_
    rintro σ'' ⟨hm'', hag''⟩
    refine ⟨by rw [hag'' 19 (by decide), h19], ?_⟩
    simp only [I]
    refine ⟨by simp, Agree.setv _ (by simp) (Agree.trans hag hag'' (fun i hi => List.mem_cons_of_mem _ hi)),
      fun a => ?_, ?_⟩
    · simp only [State.setv_mem]
      rw [ite_comp _ _ mem σ'.mem σ''.mem hmem' (fun a => by rw [hm'' a]) a]
      congr 1; apply propext
      rw [or_assoc]
      apply or_congr_right
      constructor
      · rintro (⟨uu, v, jj, h1, h2⟩ | h)
        · exact ⟨uu, v, jj, by omega, h2⟩
        · obtain ⟨v, jj, h⟩ := h; exact ⟨⟨u, hu⟩, v, jj, by simp, h⟩
      · rintro ⟨uu, v, jj, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
        · exact Or.inl ⟨uu, v, jj, h1, h2⟩
        · right; have e1 : uu = ⟨u, hu⟩ := Fin.ext h1
          subst e1; exact ⟨v, jj, h2⟩
    · simp only [State.setv_mem]
      refine PMem_upd (fun a => ∃ (v : Fin m) (jj : ℕ), jj < KK K - k + 1 ∧
          fireJ K t e k jj ⟨u, hu⟩ v ∧ a = cellJ K N k jj v) hP' hmK
        (fun a ⟨v, jj, hjj, _, hv⟩ => by rw [hv]; exact cellJ_range hW k jj v.val v.isLt (by omega))
        (fun a => by rw [hm'' a]; split_ifs <;> rfl) (by omega)
  · simp only [Expr.cost] at hT ⊢; omega
  · rintro σ' ⟨-, -, hmem', -⟩ a
    rw [hmem' a]
    congr 1; apply propext
    apply or_congr_right
    constructor
    · rintro ⟨uu, v, jj, -, h⟩; exact ⟨uu, v, jj, h⟩
    · rintro ⟨uu, v, jj, h⟩; exact ⟨uu, v, jj, uu.isLt, h⟩
theorem push_spec {N m R h0 : ℕ} (hok : OkL lim N d h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (t e k : ℕ)
    (hN : σ.loc 0 = N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (ht : σ.loc 3 = t) (he : σ.loc 4 = e)
    (hk : σ.loc 5 = k) (hKK : σ.loc 6 = KK K)
    (hP : PMem K N t σ.mem) (htR : t < R) (hem : e ≤ m) (hkK : k ≤ KK K) :
    Ends lim P d pushBody σ (cPush N) (fun σ' =>
      ∀ a, σ'.mem a = if PushSet K R N t e k a then 1 else σ.mem a) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hRN : R ≤ N + 3 := hW.2.1
  have hcT : cTC m ≤ 20 + (4 * N + 8) * 400 := by unfold cTC; nlinarith
  unfold pushBody
  refine preB hok hN (by unfold cPush; omega) ?_
  intro σ1 hm1 hl hb1
  refine seqW (scost (Stmt.set 7 (Light.k 0))) le_rfl
    (by simp only [scost, Expr.cost]; unfold cPush; omega) ?_
  refine ⟨by simp only [Expr.Safe]; push_cast; linarith, ?_⟩
  have g : ∀ i, i < 30 → i ≠ 7 → (σ1.setv 7 ((Light.k 0).val σ1)).loc i = σ.loc i := by
    intro i hi h7; simp only [State.setv_loc, Function.update_apply, h7, ↓reduceIte]; exact hl i hi
  have hbA : KBase (σ1.setv 7 ((Light.k 0).val σ1)) N :=
    KBase.agree hb1 (Agree.setv _ (List.mem_singleton_self 7) (Agree.refl σ1 [7])) (by simp)
  refine Ends.seqB (T₁ := cTC m) (by simp only [scost, Expr.cost]; unfold cPush; omega)
    (Ends.mono (tcB_spec hok hP.1 hW _ t e 0 hbA (by rw [g 1 (by omega) (by omega), hm])
      (by simp only [State.setv_mem, hm1]) (by rw [g 3 (by omega) (by omega), ht])
      (by rw [g 4 (by omega) (by omega), he]) (by simp [Expr.val]) (by omega) hem (Nat.zero_le _))
      le_rfl ?_)
  rintro σ2 ⟨hm2, hag2, h8, h9, h10⟩
  have g2 : ∀ i, i < 30 → i ≠ 7 → i ∉ LTC → σ2.loc i = σ.loc i := by
    intro i hi h7 hL; rw [hag2 i hL]; exact g i hi h7
  have hmem2 : σ2.mem = σ.mem := by rw [hm2]; simp only [State.setv_mem, hm1]
  have hb2 : KBase σ2 N := KBase.agree hbA hag2 (by
    intro i hi; simp only [LTC, List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
  refine Ends.seqB (T₁ := cNX N) (by simp only [scost, Expr.cost]; unfold cPush cNX; omega)
    (Ends.mono (nxB_spec hok hW σ2 t e k hb2 (by rw [g2 2 (by omega) (by omega) (by decide), hR])
      (by rw [g2 3 (by omega) (by omega) (by decide), ht]) (by rw [g2 5 (by omega) (by omega) (by decide), hk])
      (by rw [g2 6 (by omega) (by omega) (by decide), hKK]) h8 h9 h10 (hmem2 ▸ hP) htR hkK) le_rfl ?_)
  rintro σ3 ⟨hm3, hag3, hP3⟩
  have g3 : ∀ i, i < 7 → σ3.loc i = σ.loc i := by
    intro i hi
    rw [hag3 i (by simp only [LNX, List.mem_cons, List.not_mem_nil, or_false]; omega)]
    exact g2 i (by omega) (by omega) (by simp only [LTC, List.mem_cons, List.not_mem_nil, or_false]; omega)
  have hb3 : KBase σ3 N := KBase.agree hb2 hag3 (by
    intro i hi; simp only [LNX, List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
  refine Ends.mono (pushLoop_spec hok hW σ.mem σ3 t e k hb3 (by rw [g3 1 (by omega), hm])
    (by rw [g3 3 (by omega), ht]) (by rw [g3 4 (by omega), he])
    (by rw [g3 5 (by omega), hk]) (by rw [g3 6 (by omega), hKK])
    (fun a => by rw [hm3 a, hmem2]) hP3 htR hem hkK _ le_rfl) ?_ ?_
  · simp only [scost, Expr.cost, forOv]; unfold cPush cNX
    have : cTC m ≤ 20 + (4 * N + 8) * 400 := hcT
    generalize cTC m = A at this ⊢; generalize cJU N = B; generalize 4 * N + 8 = L at this ⊢
    ring_nf; omega
  · intro σ' h a
    rw [h a]
    congr 1; apply propext
    unfold PushSet
    rw [← pushW_iff K R N hW t e k a hkK hem]
    apply or_congr_right
    unfold JW Pfx
    constructor
    · rintro ⟨uu, v, jj, h1, h2⟩; exact ⟨uu, v, jj, Or.inl uu.isLt, by omega, h2⟩
    · rintro ⟨uu, v, jj, -, h1, h2⟩; exact ⟨uu, v, jj, by omega, h2⟩
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
def cAcc (N : ℕ) : ℕ := 400 + (4 * N + 8) * 400
def AccOK {m : ℕ} (K : Kernel (Fin m) ℤ) (t e k : ℕ) : Prop :=
  TierOK K t (eOpt e) none (KK K - k) ∧ 0 ≤ S0 K t + 2 * (KK K : ℤ)
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem accTail {N m R h0 : ℕ} (hok : OkL lim N d h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (t e k : ℕ) (hb : KBase σ N) (ht : σ.loc 3 = t) (hk : σ.loc 5 = k)
    (hKK : σ.loc 6 = KK K)
    (h8 : σ.loc 8 = if tcLow K t e 0 m then 1 else 0) (h9 : σ.loc 9 = tcU K t e 0 m)
    (h10 : σ.loc 10 = tcG K t e 0 m) (hS0 : σ.mem (KSS N + t + 1) = S0 K t)
    (htN : t ≤ N + 3) (hkK : k ≤ KK K) :
    wp lim (.set 15 (Light.v 6 -' Light.v 5) ;;
      flagS 12 (Light.v 9 <' Light.k 2 *' Light.v 15 +' Light.k 1) ;;
      flagS 13 (Light.k 2 *' Light.v 15 <' Light.v 10 +' Light.k 1) ;;
      flagS 14 (Light.k 0 -' Light.k 2 *' Light.v 6 -' Light.k 1 <' M (Light.v 34 +' Light.v 3 +' Light.k 1)) ;;
      .set 0 (Light.v 8 *' Light.v 12 *' Light.v 13 *' Light.v 14))
      (fun σ' => σ'.loc 0 = (if AccOK K t e k then 1 else 0) ∧ σ'.mem = σ.mem) σ := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hsp := hok.space
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hKKm := KK_le K
  have hTU : tcU K t e 0 m ≤ m := cntP_le _ _
  have hTG : tcG K t e 0 m ≤ m := cntP_le _ _
  have hSb := S0_bound K (t : ℤ)
  have hl5 : KSS N = 52 * N + 40 := KMS_eq N
  have ea : (((KSS N : ℕ) : ℤ) + ((t : ℕ) : ℤ) + 1).toNat = KSS N + t + 1 := by omega
  have hsub : ((KK K : ℕ) : ℤ) - ((k : ℕ) : ℤ) = ((KK K - k : ℕ) : ℤ) := by push_cast [hkK]; ring
  simp only [wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq, bfl_lt,
    State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
    ht, hk, hKK, h8, h9, h10, hb34, Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, hsub]
  simp only [ea, hS0, b01_mul, abs_b01_le _ _ hw1, true_and, and_true]
  have e0 : (eOpt 0 : Option (Fin m)) = none := (eOpt_none_iff 0 (Nat.zero_le m)).2 rfl
  have qf : (((tcLow K t e 0 m ∧ ((tcU K t e 0 m : ℕ) : ℤ) < 2 * ((KK K - k : ℕ) : ℤ) + 1) ∧
      2 * ((KK K - k : ℕ) : ℤ) < ((tcG K t e 0 m : ℕ) : ℤ) + 1) ∧ 0 - 2 * (KK K : ℤ) - 1 < S0 K t) ↔
      AccOK K t e k := by
    unfold AccOK; rw [← e0, tierOK_iff]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, f⟩; exact ⟨⟨a, by omega, by omega⟩, by omega⟩
    · rintro ⟨⟨a, b, c⟩, f⟩; exact ⟨⟨⟨a, by omega⟩, by omega⟩, by omega⟩
  simp only [qf]
  have hKKz : (2 * (KK K : ℤ)) ≤ m := by exact_mod_cast hKKm
  have hmz : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
  have hKSS : ((KSS N : ℕ) : ℤ) = 52 * N + 40 := by rw [hl5]; push_cast; ring
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hsp' : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have hKK1 : ((KK K - k : ℕ) : ℤ) ≤ KK K := by exact_mod_cast (Nat.sub_le _ _)
  and_intros
  all_goals first
    | exact True.intro
    | (simp only [Limits.Addr]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> split_ifs <;> omega)
    | omega
theorem acc_spec {N m R h0 : ℕ} (hok : OkL lim N d h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (t e k : ℕ)
    (hN : σ.loc 0 = N) (hm : σ.loc 1 = m) (ht : σ.loc 3 = t) (he : σ.loc 4 = e)
    (hk : σ.loc 5 = k) (hKK : σ.loc 6 = KK K)
    (hK : KArrIs σ.mem N (KKIND2 N) K) (hS0 : σ.mem (KSS N + t + 1) = S0 K t)
    (htN : t ≤ N + 3) (hem : e ≤ m) (hkK : k ≤ KK K) :
    Ends lim P d accBody σ (cAcc N) (fun σ' =>
      σ'.loc 0 = (if AccOK K t e k then 1 else 0) ∧ σ'.mem = σ.mem) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hcT : cTC m ≤ 20 + (4 * N + 8) * 400 := by unfold cTC; nlinarith
  unfold accBody
  refine preB hok hN (by unfold cAcc; omega) ?_
  intro σ1 hm1 hl hb1
  refine seqW (scost (Stmt.set 7 (Light.k 0))) le_rfl
    (by simp only [scost, Expr.cost]; unfold cAcc; omega) ?_
  refine ⟨by simp only [Expr.Safe]; push_cast; linarith, ?_⟩
  have g : ∀ i, i < 30 → i ≠ 7 → (σ1.setv 7 ((Light.k 0).val σ1)).loc i = σ.loc i := by
    intro i hi h7; simp only [State.setv_loc, Function.update_apply, h7, ↓reduceIte]; exact hl i hi
  have hbA : KBase (σ1.setv 7 ((Light.k 0).val σ1)) N :=
    KBase.agree hb1 (Agree.setv _ (List.mem_singleton_self 7) (Agree.refl σ1 [7])) (by simp)
  refine Ends.seqB (T₁ := cTC m) (by simp only [scost, Expr.cost]; unfold cAcc; omega)
    (Ends.mono (tcB_spec hok hK hW _ t e 0 hbA (by rw [g 1 (by omega) (by omega), hm])
      (by simp only [State.setv_mem, hm1]) (by rw [g 3 (by omega) (by omega), ht])
      (by rw [g 4 (by omega) (by omega), he]) (by simp [Expr.val]) htN hem (Nat.zero_le _))
      le_rfl ?_)
  rintro σ2 ⟨hm2, hag2, h8, h9, h10⟩
  have g2 : ∀ i, i < 8 → i ≠ 7 → σ2.loc i = σ.loc i := by
    intro i hi h7; rw [hag2 i (by simp only [LTC, List.mem_cons, List.not_mem_nil, or_false]; omega)]
    exact g i (by omega) h7
  have hmem2 : σ2.mem = σ.mem := by rw [hm2]; simp only [State.setv_mem, hm1]
  have hb2 : KBase σ2 N := KBase.agree hbA hag2 (by
    intro i hi; simp only [LTC, List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
  refine wpL (by simp only [scost, scost_flagS, Expr.cost, Cond.cost]; unfold cAcc; omega)
    (wp_mono _ ?_ (accTail hok hW σ2 t e k hb2 (by rw [g2 3 (by omega) (by omega), ht])
      (by rw [g2 5 (by omega) (by omega), hk]) (by rw [g2 6 (by omega) (by omega), hKK]) h8 h9 h10
      (by rw [hmem2, hS0]) htN hkK))
  rintro σ' ⟨h0, hm'⟩
  exact ⟨h0, hm'.trans hmem2⟩
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
def cCnt (N : ℕ) : ℕ := 100 + (4 * N + 8) * 100
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem cnt_spec {N m R h0 : ℕ} (hok : OkL lim N d h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (hb : KBase σ N) (hm1 : σ.loc 1 = m) (h3 : σ.loc 3 = 0)
    (h4 : σ.loc 4 = 0) (hK : KArrIs σ.mem N (KKIND2 N) K) :
    Ends lim P d (forL 5 (Light.k 0) (Light.v 1) (
      flagS 6 (M (Light.v 30 +' Light.v 5) =' Light.k 0) ;;
      flagS 7 (M (Light.v 30 +' Light.v 5) =' Light.k 1) ;;
      .set 3 (Light.v 3 +' Light.v 6) ;;
      .set 4 (Light.v 4 +' Light.v 7))) σ (cCnt N) (fun σ' =>
        σ'.loc 3 = nA K ∧ σ'.loc 4 = nT K ∧ σ'.mem = σ.mem ∧ Agree σ σ' [3, 4, 5, 6, 7]) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hsp := hok.space
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb
  have hl1 := KKIND2_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hnw : ((m : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h2 : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    linarith
  let I : ℕ → State → Prop := fun j σ' => σ'.loc 5 = j ∧
    σ'.loc 3 = cntP (fun x : Fin m => K.kind x = .active) j ∧
    σ'.loc 4 = cntP (fun x : Fin m => K.kind x = .token) j ∧ σ'.mem = σ.mem ∧ Agree σ σ' [3, 4, 5, 6, 7]
  refine forWL' (I := I) 0 m (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, ?_, ?_, by simp, Agree.setv _ (by decide) (Agree.refl _ _)⟩
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h3, cntP_zero]; rfl
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h4, cntP_zero]; rfl
  · rintro j σ' - - ⟨h5, -, -, -, hag⟩
    refine ⟨h5, trivial, ?_⟩
    simp only [Expr.val]; rw [hag 1 (by decide), hm1]
  · rintro j σ' - hj ⟨h5, c3, c4, hm', hag⟩
    have g30 : σ'.loc 30 = KKIND2 N := by rw [hag 30 (by decide), hb30]
    have ek := karr_kind hK j hj
    have cA := cntP_succ (fun x : Fin m => K.kind x = .active) j hj
    have cT := cntP_succ (fun x : Fin m => K.kind x = .token) j hj
    have b1 := cntP_le (fun x : Fin m => K.kind x = .active) j
    have b2 := cntP_le (fun x : Fin m => K.kind x = .token) j
    simp only [wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq,
      State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      g30, h5, c3, c4, hm', Op.eval, Nat.cast_one, Nat.cast_zero]
    simp only [toNat_add_cast, ek, kindCode_eq0, kindCode_eq1, true_and, and_true]
    and_intros
    all_goals first
      | exact True.intro
      | (simp only [Limits.Addr]; constructor <;> omega)
      | (rw [abs_le]; constructor <;> omega)
      | (rw [abs_le]; constructor <;> split_ifs <;> omega)
      | omega
      | skip
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; push_cast; rfl
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [cA]; push_cast; split_ifs <;> simp
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [cT]; push_cast; split_ifs <;> simp
    · simp only [State.setv_mem, hm']
    · exact Agree.setv (x := 5) _ (by decide) (Agree.setv (x := 4) _ (by decide)
        (Agree.setv (x := 3) _ (by decide) (Agree.setv (x := 7) _ (by decide)
          (Agree.setv (x := 6) _ (by decide) hag))))
  · simp only [Expr.cost, forOv, scost, scost_flagS, Cond.cost]; unfold cCnt
    norm_num; generalize 4 * N + 8 = L; omega
  · rintro σ' ⟨-, c3, c4, hm', hag⟩
    refine ⟨?_, ?_, hm', hag⟩
    · rw [c3, cntP_full]; rfl
    · rw [c4, cntP_full]; rfl
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
def DPMem (N : ℕ) (mem0 mem : ℕ → ℤ) (S : ℕ → Prop) : Prop :=
  (∀ a, (a < KRS N ∨ KRS N + (N + 4) * KWW N ≤ a) → mem a = mem0 a) ∧
  ∀ a, KRS N ≤ a → a < KRS N + (N + 4) * KWW N → mem a = if S a then 1 else 0
theorem PMem_of_DPMem {N m R : ℕ} {K : Kernel (Fin m) ℤ} (hW : KWf N K R) {mem0 mem : ℕ → ℤ}
    {S : ℕ → Prop} (h : DPMem N mem0 mem S) (hK0 : KArrIs mem0 N (KKIND2 N) K) (t : ℕ) (htN : t ≤ N + 3)
    (hG0 : ∀ v (hv : v < m), mem0 (gcell N t v) = Gval K N t ⟨v, hv⟩)
    (hS0 : mem0 (KSS N + t + 1) = S0 K t) : PMem K N t mem := by
  obtain ⟨h1, h2⟩ := h
  have hmK := hW.1
  have hKRS : KRS N = KMS N + KW N + (N + 4) * KW N := rfl
  have hKW := KW_eq N
  refine ⟨karr_low hK0 hmK (fun a ha => h1 a (Or.inl (by rw [hKRS]; omega))), fun v hv => ?_, ?_, ?_⟩
  · have := gcell_range N t v htN (by have : m ≤ KM N := hmK; rw [hKW]; unfold KM at this; omega)
    rw [h1 _ (Or.inl this.2)]; exact hG0 v hv
  · rw [h1 _ (Or.inl (by unfold KSS; rw [hKRS]; nlinarith))]; exact hS0
  · intro a ha1 ha2; rw [h2 a ha1 ha2]; split_ifs <;> simp
def cStep (N : ℕ) : ℕ := 100 + cPush N
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem cellStep {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp : P[52]? = some pushBody) (σ : State) (mem0 : ℕ → ℤ) (S : ℕ → Prop) (t e k : ℕ)
    (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (ht : σ.loc 8 = t) (he : σ.loc 9 = e) (hk : σ.loc 10 = k)
    (hD : DPMem N mem0 σ.mem S) (hK0 : KArrIs mem0 N (KKIND2 N) K)
    (hG0 : ∀ v (hv : v < m), mem0 (gcell N t v) = Gval K N t ⟨v, hv⟩)
    (hS0 : mem0 (KSS N + t + 1) = S0 K t) (htR : t < R) (hem : e ≤ m) (hkK : k ≤ KK K) :
    Ends lim P d (.ite (M (Light.v 37 +' Light.v 8 *' Light.v 38 +' Light.v 9 *' Light.v 36 +' Light.v 10) =' Light.k 1)
      (.call 52 [Light.v 0, Light.v 1, Light.v 2, Light.v 8, Light.v 9, Light.v 10, Light.v 5] 12) .skip)
      σ (cStep N) (fun σ' => Agree σ σ' [12] ∧
        DPMem N mem0 σ'.mem (fun a => S a ∨ (S (kcell N t e k) ∧ PushSet K R N t e k a))) := by
  have hw := okw hok
  have hsp := hok.space
  have hdep := hok.depth
  obtain ⟨hmK, hRN, hr, hc⟩ := hW
  have hmN : m ≤ 3 * N + 3 := hmK
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb
  have hKKm := KK_le K
  have hcr := kcell_range N t e k (by omega) (by rw [KW_eq]; omega) (by rw [KW_eq]; omega)
  have hS := (space_big N).1
  have hsp2 := (space_big N).2.1
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hsp' : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have FS : (((KRS N + (N + 4) * KWW N : ℕ)) : ℤ) ≤ SPACE N := by exact_mod_cast hsp2
  push_cast at FS
  have FT1 : (0 : ℤ) ≤ (t : ℤ) * ((KWW N : ℕ) : ℤ) := by positivity
  have FT2 : (t : ℤ) * ((KWW N : ℕ) : ℤ) ≤ ((N : ℤ) + 4) * ((KWW N : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have FE1 : (0 : ℤ) ≤ (e : ℤ) * ((KW N : ℕ) : ℤ) := by positivity
  have FE2 : (e : ℤ) * ((KW N : ℕ) : ℤ) ≤ ((KWW N : ℕ) : ℤ) := by
    have : e * KW N ≤ KWW N := Nat.mul_le_mul_right _ (by rw [KW_eq]; omega)
    exact_mod_cast this
  have FWW : (0 : ℤ) ≤ ((N : ℤ) + 4) * ((KWW N : ℕ) : ℤ) - ((KWW N : ℕ) : ℤ) := by
    have : (0 : ℤ) ≤ ((N : ℤ) + 3) * ((KWW N : ℕ) : ℤ) := by positivity
    linarith
  have FK0 : (0 : ℤ) ≤ ((KRS N : ℕ) : ℤ) := by positivity
  have hkz : (k : ℤ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
  have hmz : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
  have hcell : ((KRS N : ℕ) : ℤ) + (t : ℤ) * ((KWW N : ℕ) : ℤ) + (e : ℤ) * ((KW N : ℕ) : ℤ) + (k : ℤ) =
      ((kcell N t e k : ℕ) : ℤ) := by unfold kcell; push_cast; ring
  have FC1' : ((KRS N : ℕ) : ℤ) ≤ ((kcell N t e k : ℕ) : ℤ) := by exact_mod_cast hcr.1
  have FC2' : ((kcell N t e k : ℕ) : ℤ) < ((KRS N : ℕ) : ℤ) + ((N : ℤ) + 4) * ((KWW N : ℕ) : ℤ) := by
    have := hcr.2; zify at this; push_cast at this; exact this
  have hval := hD.2 _ hcr.1 hcr.2
  have hsafe : Cond.Safe lim σ (M (Light.v 37 +' Light.v 8 *' Light.v 38 +' Light.v 9 *' Light.v 36 +'
      Light.v 10) =' Light.k 1) := by
    simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, hb37, hb38, hb36, ht, he, hk, hcell, Limits.Addr]
    and_intros
    all_goals first
      | exact True.intro
      | (rw [abs_le]; constructor <;> omega)
      | omega
      | (rw [abs_le]; constructor <;> linarith only [FT1, FT2, FS, FK0, hw, hN0, hSz, FWW])
      | (rw [abs_le]; constructor <;> linarith only [FT1, FT2, FE1, FE2, FS, FK0, hw, hN0, hSz, FWW])
      | (rw [abs_le]; constructor <;> linarith only [FS, hw, hN0, hSz, FC1', FC2', FK0])
      | linarith only [FS, hsp', FC1', FC2', FK0]
  have hholds : Cond.Holds σ (M (Light.v 37 +' Light.v 8 *' Light.v 38 +' Light.v 9 *' Light.v 36 +'
      Light.v 10) =' Light.k 1) ↔ S (kcell N t e k) := by
    simp only [Cond.Holds, Expr.val, Op.eval, hb37, hb38, hb36, ht, he, hk, hcell, Int.toNat_natCast, hval]
    split_ifs with h <;> simp [h]
  refine Ends.mono (Ends.ite' hsafe (T := cPush N + 30) ?_ ?_) (by simp only [Cond.cost, Expr.cost]; unfold cStep; omega)
    (fun _ h => h)
  · intro hcnd
    have hS : S (kcell N t e k) := hholds.1 hcnd
    have hP := PMem_of_DPMem ⟨hmK, hRN, hr, hc⟩ hD hK0 t (by omega) hG0 hS0
    refine Ends.mono (Ends.call' (fun x hx => ?_) hp (by omega)
      (Ends.mono (push_spec (d := d + 1) ⟨hok.word, hok.space, by omega⟩ (h0 := 0) ⟨hmK, hRN, hr, hc⟩
        _ t e k (by simp [hb0]) (by simp [hm]) (by simp [hR]) (by simp [ht]) (by simp [he])
        (by simp [hk]) (by simp [hKK]) hP htR hem hkK) le_rfl ?_)) (by simp; omega) (fun _ h => h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro σ' hσ'
      refine ⟨fun i hi => ?_, ⟨fun a ha => ?_, fun a ha1 ha2 => ?_⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        simp [Function.update_apply, hi]
      · simp only
        rw [hσ' a, if_neg]
        · exact hD.1 a ha
        · rintro ⟨t', e', k', h1, h2, h3, rfl, -⟩
          have := kcell_range N t' e' k' h1 (by rw [KW_eq]; omega) (by rw [KW_eq]; omega)
          omega
      · simp only
        rw [hσ' a, hD.2 a ha1 ha2]
        by_cases h1 : S a <;> by_cases h2 : PushSet K R N t e k a <;> simp [h1, h2, hS]
  · intro hcnd
    have hS : ¬ S (kcell N t e k) := fun h => hcnd (hholds.2 h)
    refine Ends.skip' ⟨Agree.refl _ _, hD.1, fun a ha1 ha2 => ?_⟩
    rw [hD.2 a ha1 ha2]
    simp [hS]
end
end WSR.KMP


