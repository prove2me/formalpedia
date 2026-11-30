-- Prove2me | Definitions.hex_27.hex_f3.Def_WSR_PKMb
-- name    : WSR_PKMb
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:07:26.566839+00:00
-- url     : https://prove2.me/theorems/27f3c613-98f8-5bd2-98e2-87bd4eb971e4
-- title:
--   Two-master roommates program verification unit WSR_PKMb
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_d2.hex_78.Def_WSR_PKMa
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
section
variable {m : ℕ} (K : Kernel (Fin m) ℤ)
def hcP (t : ℕ) (v : Fin m) (τ : ℤ) (w : Fin m) : Prop :=
  K.kind w = .active ∧ (t : ℤ) < K.r w ∧ K.r w < K.r v ∧ (τ : WithTop ℤ) < K.c w ∧ τ < K.r w
noncomputable def gH (t : ℕ) (v : Fin m) (τ : ℤ) : ℤ :=
  -(S0 K τ + 1 + (if K.kind v = .active ∧ K.c v ≤ (τ : WithTop ℤ) then 1 else 0) -
    (cntP (hcP K t v τ) m : ℤ))
noncomputable def gM (N t : ℕ) (v : Fin m) : ℕ → ℤ
  | 0 => -(4 * (N : ℤ) + 20)
  | n + 1 => max (gM N t v n) (gH K t v ((t : ℤ) + n))
def gB (t : ℕ) (v : Fin m) : Prop :=
  K.kind v ≠ .optional ∧ (t : ℤ) < K.r v ∧ ¬ (K.kind v = .active ∧ K.c v < ((t : ℤ) : WithTop ℤ))
def gInsP (t : ℕ) (v : Fin m) (j : ℕ) : Prop :=
  ∀ w : Fin m, w.val < j → K.kind w = .active → (t : ℤ) < K.r w → K.r w < K.r v → K.marked w = true
noncomputable def Gval (N t : ℕ) (v : Fin m) : ℤ :=
  if gB K t v ∧ gInsP K t v m then gM K N t v ((K.r v).toNat - t) else 4 * (N : ℤ) + 20
theorem delta_eq (t : ℕ) (v : Fin m) (τ : ℤ) (h1 : (t : ℤ) ≤ τ) (h2 : τ < K.r v) :
    Delta K t v τ = 1 + (if K.kind v = .active ∧ K.c v ≤ (τ : WithTop ℤ) then 1 else 0) -
      (cntP (hcP K t v τ) m : ℤ) := by
  unfold Delta
  have e1 : (K.kind v = .active ∧ dz K v ≤ (τ : WithTop ℤ)) ↔
      (K.kind v = .active ∧ K.c v ≤ (τ : WithTop ℤ)) := by
    rw [dz_le_iff]; constructor
    · rintro ⟨a, b | b⟩
      · exact ⟨a, b⟩
      · omega
    · rintro ⟨a, b⟩; exact ⟨a, Or.inl b⟩
  rw [b01_congr _ _ e1, cntP_full]
  congr 2
  have e2 : ((Finset.univ.filter fun w => K.kind w = .active ∧ (t : ℤ) < K.r w ∧ K.r w < K.r v ∧
      min (K.c w) ((t : ℤ) : WithTop ℤ) ≤ (τ : WithTop ℤ) ∧ (τ : WithTop ℤ) < dz K w)) =
      Finset.univ.filter (hcP K t v τ) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcP, dz, lt_min_iff,
      WithTop.coe_lt_coe]
    have : min (K.c w) ((t : ℤ) : WithTop ℤ) ≤ (τ : WithTop ℤ) :=
      le_trans (min_le_right _ _) (WithTop.coe_le_coe.2 h1)
    constructor
    · rintro ⟨a, b, c, -, d, e⟩; exact ⟨a, b, c, d, e⟩
    · rintro ⟨a, b, c, d, e⟩; exact ⟨a, b, c, this, d, e⟩
  rw [e2]
theorem gM_le (N t : ℕ) (v : Fin m) (X : ℤ) :
    ∀ n : ℕ, gM K N t v n ≤ X ↔ (-(4 * (N : ℤ) + 20) ≤ X ∧ ∀ i : ℕ, i < n → gH K t v ((t : ℤ) + i) ≤ X)
  | 0 => by simp [gM]
  | n + 1 => by
    rw [gM, max_le_iff, gM_le N t v X n]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨a, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact b i hi
      · exact c
    · rintro ⟨a, b⟩
      exact ⟨⟨a, fun i hi => b i (by omega)⟩, b n (by omega)⟩
theorem Gval_le (N t : ℕ) (v : Fin m) (k0 : ℕ) (hk : 2 * k0 < 4 * N + 20) :
    Gval K N t v ≤ 2 * (k0 : ℤ) ↔ gB K t v ∧ gInsP K t v m ∧
      ∀ τ : ℤ, (t : ℤ) ≤ τ → τ < K.r v → 0 ≤ S0 K τ + 2 * (k0 : ℤ) + Delta K t v τ := by
  unfold Gval
  split_ifs with h
  · rw [gM_le]
    have hb := h.1.2.1
    constructor
    · rintro ⟨-, h2⟩
      refine ⟨h.1, h.2, fun τ h1 h3 => ?_⟩
      have := h2 (τ - t).toNat (by omega)
      rw [show (t : ℤ) + ((τ - t).toNat : ℕ) = τ by omega] at this
      unfold gH at this
      rw [delta_eq K t v τ h1 h3]; linarith
    · rintro ⟨-, -, h2⟩
      refine ⟨by omega, fun i hi => ?_⟩
      have := h2 ((t : ℤ) + i) (by omega) (by omega)
      rw [delta_eq K t v _ (by omega) (by omega)] at this
      unfold gH; linarith
  · constructor
    · intro h'; push_cast at h'; omega
    · rintro ⟨a, b, -⟩; exact absurd ⟨a, b⟩ h
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem flagB {lim : Limits} {P : Program} {d : ℕ} {x : ℕ} {c : Cond} {s : Stmt} {σ : State}
    {T : ℕ} {Q : State → Prop} (hw : (1 : ℤ) ≤ lim.word) (hs : c.Safe lim σ) (hT : c.cost + 3 ≤ T)
    (h : Ends lim P d s (σ.setv x (bfl c σ)) (T - (c.cost + 3)) Q) :
    Ends lim P d (.seq (flagS x c) s) σ T Q :=
  seqW (c.cost + 3) (by rw [scost_flagS]) hT ((wp_flagS x c _ σ hw).2 ⟨hs, h⟩)
theorem and3_assoc (a b c : Prop) : ((a ∧ b) ∧ c) ↔ (a ∧ b ∧ c) := and_assoc
theorem and5_assoc (a b c d e : Prop) : ((((a ∧ b) ∧ c) ∧ d) ∧ e) ↔ (a ∧ b ∧ c ∧ d ∧ e) := by tauto
theorem insP_lemma (A a b c mk : Prop) : (A ∧ ¬(((a ∧ b) ∧ c) ∧ ¬mk)) ↔ A ∧ (a → b → c → mk) := by
  tauto
section
variable {m : ℕ} (K : Kernel (Fin m) ℤ)
theorem gInsP_zero (t : ℕ) (v : Fin m) : gInsP K t v 0 := fun w hw => absurd hw (Nat.not_lt_zero _)
theorem gInsP_succ (t : ℕ) (v : Fin m) (j : ℕ) (hj : j < m) :
    gInsP K t v (j + 1) ↔ gInsP K t v j ∧ (K.kind ⟨j, hj⟩ = .active → (t : ℤ) < K.r ⟨j, hj⟩ →
      K.r ⟨j, hj⟩ < K.r v → K.marked ⟨j, hj⟩ = true) := by
  constructor
  · intro h; exact ⟨fun w hw => h w (by omega), h ⟨j, hj⟩ (by simp)⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
    · exact h1 w hw
    · have : w = ⟨j, hj⟩ := Fin.ext hw
      subst this; exact h2
end
def LIN : List ℕ := [10, 11, 12, 13, 14, 15]
def cIns (N : ℕ) : ℕ := 20 + (4 * N + 8) * 100
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem insB_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (hK : KArrIs σ.mem N (KKIND2 N) K) (t v : ℕ)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (ht : σ.loc 3 = t) (hv : σ.loc 4 = v)
    (htN : t ≤ N + 3) (hvm : v < m) :
    Ends lim P d insB σ (cIns N) (fun σ' => σ'.mem = σ.mem ∧ Agree σ σ' LIN ∧
      σ'.loc 10 = if gInsP K t ⟨v, hvm⟩ m then 1 else 0) := by
  have hw := okw hok
  obtain ⟨hmK, hRN, hr, hc⟩ := hW
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  obtain ⟨hb0, hb30, hb31, hb32, hb33, -, -, -, -, -⟩ := hb
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  unfold insB
  refine Ends.setB (by simp; linarith) (by unfold cIns; simp; omega) ?_
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = σ.mem ∧ Agree σ σ' LIN ∧ σ'.loc 11 = j ∧
    σ'.loc 10 = (if gInsP K t ⟨v, hvm⟩ j then 1 else 0)
  have evr := karr_r hK v hvm
  refine forWL' (I := I) 0 m (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    (by push_cast; linarith) ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, ?_, by simp, ?_⟩
    · exact Agree.setv _ (by simp [LIN]) (Agree.setv _ (by simp [LIN]) (Agree.refl _ _))
    · simp [gInsP_zero]
  · rintro j σ' - - ⟨-, hag, h11, -⟩
    refine ⟨h11, trivial, ?_⟩
    simp only [Expr.val]; rw [hag 1 (by simp [LIN]), hm1]
  · rintro j σ' - hj ⟨hmem', hag, h11, h10⟩
    have g : ∀ i, i ∉ LIN → σ'.loc i = σ.loc i := hag
    have h3' := g 3 (by simp [LIN]); have h4' := g 4 (by simp [LIN])
    have h30' := g 30 (by simp [LIN]); have h31' := g 31 (by simp [LIN])
    have h32' := g 32 (by simp [LIN])
    simp only [wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq, bfl_lt,
      State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h3', h4', h30', h31', h32', h11, hb30, hb31, hb32, ht, hv,
      hmem', Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    have ek := karr_kind hK j hj; have er := karr_r hK j hj; have emk := karr_mark hK j hj
    simp only [toNat_add_cast, ek, er, evr, emk, kindCode_eq0, b01_eq_one, b01_mul, one_sub_b01,
      h10, abs_b01_le _ _ hw1, true_and, and_true]
    have hsp' := hok.space
    and_intros
    all_goals first
      | exact True.intro
      | (simp only [Limits.Addr]; constructor <;> omega)
      | (rw [abs_le]; constructor <;> omega)
      | (rw [abs_le]; constructor <;> split_ifs <;> omega)
      | omega
      | skip
    · simp only [State.setv_mem, hmem']
    · intro i hi; have h' := hag i hi
      simp only [LIN, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [State.setv_loc, hi, h']
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; push_cast; rfl
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      apply b01_congr; rw [gInsP_succ K t _ j hj]; exact insP_lemma _ _ _ _ _
  · unfold cIns; simp only [scost, scost_flagS, Expr.cost, Cond.cost, forOv]
    generalize 4 * N + 8 = L; omega
  · rintro σ' ⟨h1, h2, -, h4⟩
    exact ⟨h1, Agree.mono h2 (fun i hi => hi), h4⟩
def LDC : List ℕ := [18, 19, 12, 13, 14, 20, 21]
def cDC (N : ℕ) : ℕ := 20 + (4 * N + 8) * 100
theorem dcB_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (hK : KArrIs σ.mem N (KKIND2 N) K) (t v : ℕ) (τ : ℤ)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (ht : σ.loc 3 = t) (hv : σ.loc 4 = v)
    (hτ : σ.loc 17 = τ) (hτN : τ ≤ N + 3) (hvm : v < m) :
    Ends lim P d dcB σ (cDC N) (fun σ' => σ'.mem = σ.mem ∧ Agree σ σ' LDC ∧
      σ'.loc 18 = cntP (hcP K t ⟨v, hvm⟩ τ) m) := by
  have hw := okw hok
  obtain ⟨hmK, hRN, hr, hc⟩ := hW
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  obtain ⟨hb0, hb30, hb31, hb32, hb33, -, -, -, -, -⟩ := hb
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  unfold dcB
  refine Ends.setB (by simp; linarith) (by unfold cDC; simp; omega) ?_
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = σ.mem ∧ Agree σ σ' LDC ∧ σ'.loc 19 = j ∧
    σ'.loc 18 = (cntP (hcP K t ⟨v, hvm⟩ τ) j : ℤ)
  have evr := karr_r hK v hvm
  refine forWL' (I := I) 0 m (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    (by push_cast; linarith) ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, ?_, by simp, ?_⟩
    · exact Agree.setv _ (by simp [LDC]) (Agree.setv _ (by simp [LDC]) (Agree.refl _ _))
    · simp [cntP_zero]
  · rintro j σ' - - ⟨-, hag, h19, -⟩
    refine ⟨h19, trivial, ?_⟩
    simp only [Expr.val]; rw [hag 1 (by simp [LDC]), hm1]
  · rintro j σ' - hj ⟨hmem', hag, h19, h18⟩
    have g : ∀ i, i ∉ LDC → σ'.loc i = σ.loc i := hag
    have h3' := g 3 (by simp [LDC]); have h4' := g 4 (by simp [LDC])
    have h17' := g 17 (by simp [LDC])
    have h30' := g 30 (by simp [LDC]); have h33' := g 33 (by simp [LDC])
    have h32' := g 32 (by simp [LDC])
    simp only [wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq, bfl_lt,
      State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h3', h4', h17', h30', h33', h32', h19, hb30, hb33, hb32, ht, hv, hτ,
      hmem', Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    have ek := karr_kind hK j hj; have er := karr_r hK j hj; have ec := karr_c hK j hj
    have hcw := hc ⟨j, hj⟩
    have c1 := lt_capCode _ hcw τ (by unfold TOPV; omega)
    simp only [toNat_add_cast, ek, er, evr, ec, c1, kindCode_eq0, b01_eq_one, b01_mul,
      h18, abs_b01_le _ _ hw1, true_and, and_true]
    have hG : cntP (hcP K t ⟨v, hvm⟩ τ) j ≤ m := cntP_le _ _
    and_intros
    all_goals first
      | exact True.intro
      | (simp only [Limits.Addr]; constructor <;> omega)
      | (rw [abs_le]; constructor <;> omega)
      | (rw [abs_le]; constructor <;> split_ifs <;> omega)
      | omega
      | skip
    · simp only [State.setv_mem, hmem']
    · intro i hi; have h' := hag i hi
      simp only [LDC, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [State.setv_loc, hi, h']
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; push_cast; rfl
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [cntP_succ _ _ hj]; push_cast; congr 1
      apply b01_congr; unfold hcP; exact and5_assoc _ _ _ _ _
  · unfold cDC; simp only [scost, scost_flagS, Expr.cost, Cond.cost, forOv]
    generalize 4 * N + 8 = L; omega
  · rintro σ' ⟨h1, h2, -, h4⟩
    exact ⟨h1, h2, h4⟩
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem S0_bound {m : ℕ} (K : Kernel (Fin m) ℤ) (τ : ℤ) : -(m : ℤ) ≤ S0 K τ ∧ S0 K τ ≤ m := by
  unfold S0
  have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun x => K.kind x = .token ∧ K.r x ≤ τ)
  have h2 := Finset.card_filter_le (Finset.univ : Finset (Fin m))
    (fun w => K.kind w = .active ∧ dz K w ≤ (τ : WithTop ℤ))
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  constructor <;> omega
theorem maxf (g h : ℤ) : g + (if g < h then 1 else 0) * (h - g) = max g h := by
  split_ifs with hh
  · rw [max_eq_right hh.le]; ring
  · rw [max_eq_left (not_lt.1 hh)]; ring
def slist : List Stmt → Stmt
  | [] => .skip
  | s :: l => .seq s (slist l)
def chain : List Stmt → Stmt → Stmt
  | [], r => r
  | s :: l, r => .seq s (chain l r)
theorem wp_chain {lim : Limits} {P : Program} {d : ℕ} :
    ∀ (l : List Stmt) (r : Stmt) (σ : State) (T : ℕ) (Q : State → Prop), scost (slist l) ≤ T →
      wp lim (slist l) (fun σ' => Ends lim P d r σ' (T - scost (slist l)) Q) σ →
      Ends lim P d (chain l r) σ T Q
  | [], r, σ, T, Q, _, h => Ends.mono h (by omega) (fun _ h => h)
  | s :: l, r, σ, T, Q, hT, h => by
    simp only [slist, scost] at hT
    simp only [chain]
    refine Ends.seqB (T₁ := scost s) (by omega) (Ends.mono (ofWp s h) le_rfl ?_)
    intro σ' h'
    refine wp_chain l r σ' (T - scost s) Q (by omega) (wp_mono _ ?_ h')
    intro σ'' h''
    refine Ends.mono h'' (by simp only [slist, scost]; omega) (fun _ h => h)
theorem gH_abs {m : ℕ} (K : Kernel (Fin m) ℤ) (t : ℕ) (v : Fin m) (τ : ℤ) :
    |gH K t v τ| ≤ 2 * m + 2 := by
  unfold gH
  have := S0_bound K τ
  have h2 : cntP (hcP K t v τ) m ≤ m := cntP_le _ _
  rw [abs_le]; constructor <;> split_ifs <;> omega
theorem gM_abs {m : ℕ} (K : Kernel (Fin m) ℤ) (N t : ℕ) (v : Fin m) (hm : m ≤ 3 * N + 3) :
    ∀ n, |gM K N t v n| ≤ 8 * N + 40
  | 0 => by simp only [gM]; rw [abs_le]; constructor <;> omega
  | n + 1 => by
    simp only [gM]
    have h1 := gM_abs K N t v hm n
    have h2 := gH_abs K t v ((t : ℤ) + n)
    rw [abs_le] at h1 h2 ⊢
    constructor
    · exact le_trans h1.1 (le_max_left _ _)
    · exact max_le h1.2 (by omega)
theorem gstore (p q : Prop) [Decidable p] [Decidable q] (x Z : ℤ) :
    (if p then (1 : ℤ) else 0) * (if q then 1 else 0) * x +
      (1 - (if p then (1 : ℤ) else 0) * (if q then 1 else 0)) * Z = if p ∧ q then x else Z := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
def LHA : List ℕ := [16, 18, 19, 12, 13, 14, 20, 21, 22, 23, 24]
def cHall (N : ℕ) : ℕ := cDC N + 80
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem hallR_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (hK : KArrIs σ.mem N (KKIND2 N) K) (t v τ : ℕ)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (ht : σ.loc 3 = t) (hv : σ.loc 4 = v)
    (hτ : σ.loc 17 = τ) (hτN : τ ≤ N + 2) (hvm : v < m)
    (h7 : σ.loc 7 = if K.kind ⟨v, hvm⟩ = .active then 1 else 0) (g : ℤ) (h16 : σ.loc 16 = g)
    (hg : |g| ≤ 8 * N + 40) (hS0 : σ.mem (KSS N + τ + 1) = S0 K τ) :
    Ends lim P d hallR σ (cHall N) (fun σ' => σ'.mem = σ.mem ∧ Agree σ σ' LHA ∧
      σ'.loc 16 = max g (gH K t ⟨v, hvm⟩ τ)) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, -, -, -, -⟩ := hb'
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hl5 : KSS N = 52 * N + 40 := KMS_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  unfold hallR
  refine Ends.seqB (T₁ := cDC N) (by unfold cHall; omega)
    (Ends.mono (dcB_spec (P := P) (d := d) hok hW σ hK t v τ hb hm1 ht hv hτ (by omega) hvm)
      le_rfl ?_)
  rintro σ1 ⟨hm', hag, h18⟩
  refine wpL (by unfold cHall; simp only [scost, scost_flagS, Expr.cost, Cond.cost]; omega) ?_
  have gg : ∀ i, i ∉ LDC → σ1.loc i = σ.loc i := hag
  have h4' := gg 4 (by simp [LDC]); have h7' := gg 7 (by simp [LDC])
  have h16' := gg 16 (by simp [LDC]); have h17' := gg 17 (by simp [LDC])
  have h33' := gg 33 (by simp [LDC]); have h34' := gg 34 (by simp [LDC])
  simp only [wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq, bfl_lt,
    State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
    h4', h7', h16', h17', h33', h34', h18, hb33, hb34, hv, hτ, h7, h16,
    hm', Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
  have ec := karr_c hK v hvm
  have hcw := hc ⟨v, hvm⟩
  have c1 := capCode_lt _ hcw ((τ : ℤ) + 1) (by unfold TOPV; omega)
  have ea : (((KSS N : ℕ) : ℤ) + ((τ : ℕ) : ℤ) + 1).toNat = KSS N + τ + 1 := by omega
  have hSb := S0_bound K (τ : ℤ)
  have hcnt : cntP (hcP K t ⟨v, hvm⟩ (τ : ℤ)) m ≤ m := cntP_le _ _
  simp only [toNat_add_cast, ea, hS0, ec, c1, b01_mul, abs_b01_le _ _ hw1, true_and, and_true]
  rw [abs_le] at hg
  and_intros
  all_goals first
    | exact True.intro
    | (simp only [Limits.Addr]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> split_ifs <;> omega)
    | omega
    | skip
  · intro i hi
    have hi' : i ∉ LDC := fun h => hi (by
      simp only [LDC, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h <;> subst h <;> simp [LHA])
    have h' := hag i hi'
    simp only [LHA, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [State.setv_loc, hi, h']
  · rw [maxf]; congr 1; unfold gH
    have q : (K.kind ⟨v, hvm⟩ = .active ∧ K.c ⟨v, hvm⟩ < (((τ : ℤ) + 1 : ℤ) : WithTop ℤ)) ↔
        (K.kind ⟨v, hvm⟩ = .active ∧ K.c ⟨v, hvm⟩ ≤ ((τ : ℤ) : WithTop ℤ)) := by
      rw [wt_lt_iff, add_sub_cancel_right]
    rw [b01_congr _ _ q]; ring
def LGV : List ℕ := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
def cGV (N : ℕ) : ℕ := 1000 + (4 * N + 8) * (300 + (4 * N + 8) * 100)
def gv5 : List Stmt :=
  [flagS 5 (M (Light.v 30 +' Light.v 4) =' k 2), flagS 6 (Light.v 3 <' M (Light.v 32 +' Light.v 4)),
    flagS 7 (M (Light.v 30 +' Light.v 4) =' k 0), flagS 8 (M (Light.v 33 +' Light.v 4) <' Light.v 3),
    .set 9 ((k 1 -' Light.v 5) *' Light.v 6 *' (k 1 -' Light.v 7 *' Light.v 8))]
def gvLoopT (N : ℕ) : ℕ :=
  (Light.v 3).cost + (M (Light.v 32 +' Light.v 4)).cost + 4 +
    (4 * N + 8) * (forOv (M (Light.v 32 +' Light.v 4)) + cHall N)
def gvT (N : ℕ) : ℕ :=
  scost (slist gv5) + (cIns N + ((k 0 -' (k 4 *' Light.v 0 +' k 20)).cost + 1 +
    ((Light.v 3 <' M (Light.v 32 +' Light.v 4)).cost + 1 + (gvLoopT N + 30))))
theorem gvT_le (N : ℕ) : gvT N ≤ cGV N := by
  unfold gvT gvLoopT cGV cIns cHall cDC
  simp only [gv5, slist, scost, scost_flagS, Expr.cost, Cond.cost, forOv]
  nlinarith
theorem gvStore {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (hK : KArrIs σ.mem N (KKIND2 N) K) (t v : ℕ)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (ht : σ.loc 3 = t) (hv : σ.loc 4 = v)
    (htR : t < R) (hvm : v < m) (σ8 : State) (hm8 : σ8.mem = σ.mem) (hag8 : Agree σ σ8 LGV)
    (h9 : σ8.loc 9 = (if gB K t ⟨v, hvm⟩ then 1 else 0))
    (h10 : σ8.loc 10 = (if gInsP K t ⟨v, hvm⟩ m then 1 else 0))
    (h16 : gB K t ⟨v, hvm⟩ ∧ gInsP K t ⟨v, hvm⟩ m → σ8.loc 16 = gM K N t ⟨v, hvm⟩ ((K.r ⟨v, hvm⟩).toNat - t))
    (hb16 : |σ8.loc 16| ≤ 8 * N + 40) :
    Ends lim P d (.store (Light.v 35 +' Light.v 3 *' Light.v 36 +' Light.v 4)
      (Light.v 9 *' Light.v 10 *' Light.v 16 +' (k 1 -' Light.v 9 *' Light.v 10) *' (k 4 *' Light.v 0 +' k 20))) σ8 30 (fun σ' => σ'.mem = Function.update σ.mem (gcell N t v) (Gval K N t ⟨v, hvm⟩) ∧ Agree σ σ' LGV) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, -, -⟩ := hb'
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hl5 : KSS N = 52 * N + 40 := KMS_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have ek := karr_kind hK v hvm; have er := karr_r hK v hvm; have ec := karr_c hK v hvm
  have hcw := hc ⟨v, hvm⟩
  have hrv := hr ⟨v, hvm⟩
  have hKW := KW_eq N
  have hKGS : KGS N = 55 * N + 45 := by unfold KGS; rw [KMS_eq, KW_eq]; ring
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hKRS := (space_big N).2.2.2.1
  have hsp2 := (space_big N).2.1
  have e0 := hag8 0 (by simp [LGV]); have e3 := hag8 3 (by simp [LGV])
  have e4 := hag8 4 (by simp [LGV]); have e35 := hag8 35 (by simp [LGV])
  have e36 := hag8 36 (by simp [LGV])
  rw [abs_le] at hb16
  have htN : t ≤ N + 2 := by omega
  have hp1 : t * KW N ≤ (N + 2) * KW N := Nat.mul_le_mul_right _ htN
  have hp1' : ((t : ℕ) : ℤ) * ((KW N : ℕ) : ℤ) ≤ (((N + 2) * KW N : ℕ) : ℤ) := by exact_mod_cast hp1
  have hp2 : (N + 2) * KW N + KW N ≤ (N + 4) * KW N :=
    calc (N + 2) * KW N + KW N = (N + 3) * KW N := by ring
      _ ≤ (N + 4) * KW N := Nat.mul_le_mul_right _ (by omega)
  have hp3 : (((N + 2) * KW N + KW N : ℕ) : ℤ) ≤ (((N + 4) * KW N : ℕ) : ℤ) := by exact_mod_cast hp2
  have hp4 : (((N + 4) * KW N : ℕ) : ℤ) + 55 * N + 45 + 1 ≤ SPACE N := by
    have : (N + 4) * KW N + 55 * N + 45 + 1 ≤ SPACE N := by
      have := (space_big N).2.1
      have h5 : KWW N = KW N * KW N := rfl
      have : (N + 4) * KWW N ≥ 1 := Nat.one_le_iff_ne_zero.2 (by rw [h5, hKW]; positivity)
      omega
    exact_mod_cast this
  have hvW : (v : ℤ) + 1 ≤ ((KW N : ℕ) : ℤ) := by rw [hKW]; push_cast; omega
  have hp0 : (0 : ℤ) ≤ ((t : ℕ) : ℤ) * ((KW N : ℕ) : ℤ) := by positivity
  push_cast at hp1' hp3 hp4
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hsp' : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hKRS := (space_big N).2.2.2.1
  have hsp2 := (space_big N).2.1
  refine Ends.storeL ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, e3, e4, e35, e36, hb35, hb36, ht, hv, true_and, hKGS]
    push_cast
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      linarith only [hp1', hp3, hp4, hvW, hp0, hw, hN0]
  · simp only [Expr.Safe, Expr.val, Op.eval, e0, h9, h10, hb0, true_and, Nat.cast_ofNat, b01_mul]
    simp only [abs_le]
    by_cases hpq : gB K t ⟨v, hvm⟩ ∧ gInsP K t ⟨v, hvm⟩ m
    · rw [if_pos hpq]; push_cast; and_intros <;>
        linarith only [hb16.1, hb16.2, hw, hSz, hN0]
    · rw [if_neg hpq]; push_cast; and_intros <;>
        linarith only [hb16.1, hb16.2, hw, hSz, hN0]
  · simp only [Expr.val, Op.eval, e3, e4, e35, e36, hb35, hb36, ht, hv, Limits.Addr, hKGS]
    push_cast
    constructor <;> linarith only [hp1', hp3, hp4, hvW, hp0, hsp', hN0]
  · simp only [Expr.val, Op.eval, e0, e3, e4, e35, e36, h9, h10, hb0, hb35, hb36, ht, hv,
      State.setm_mem]
    refine ⟨?_, ?_⟩
    · rw [hm8]
      have ea : (((KGS N : ℕ) : ℤ) + ((t : ℕ) : ℤ) * ((KW N : ℕ) : ℤ) + ((v : ℕ) : ℤ)).toNat =
          gcell N t v := by unfold gcell; push_cast; omega
      simp only [Nat.cast_one, Nat.cast_ofNat]
      rw [ea, gstore]
      congr 1
      unfold Gval
      split_ifs with hh
      · exact h16 hh
      · push_cast; ring
    · intro i hi; simp only [State.setm_loc]; exact hag8 i hi
theorem gvLoop {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (hK : KArrIs σ.mem N (KKIND2 N) K) (t v : ℕ)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (ht : σ.loc 3 = t) (hv : σ.loc 4 = v)
    (htR : t < R) (hvm : v < m)
    (hS0 : ∀ i, i < R + 1 → σ.mem (KSS N + i) = S0 K ((i : ℤ) - 1))
    (σ7 : State) (qm : σ7.mem = σ.mem) (hag7 : Agree σ σ7 LGV)
    (v16 : σ7.loc 16 = -(4 * (N : ℤ) + 20))
    (q9 : σ7.loc 9 = (if gB K t ⟨v, hvm⟩ then 1 else 0))
    (q10 : σ7.loc 10 = (if gInsP K t ⟨v, hvm⟩ m then 1 else 0))
    (q7 : σ7.loc 7 = (if K.kind ⟨v, hvm⟩ = .active then 1 else 0))
    (hc' : (t : ℤ) < K.r ⟨v, hvm⟩) :
    Ends lim P d (.seq (forL 17 (Light.v 3) (M (Light.v 32 +' Light.v 4)) hallR) (.store (Light.v 35 +' Light.v 3 *' Light.v 36 +' Light.v 4)
      (Light.v 9 *' Light.v 10 *' Light.v 16 +' (k 1 -' Light.v 9 *' Light.v 10) *' (k 4 *' Light.v 0 +' k 20))))
      σ7 (gvLoopT N + 30) (fun σ' => σ'.mem = Function.update σ.mem (gcell N t v) (Gval K N t ⟨v, hvm⟩) ∧ Agree σ σ' LGV) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, -, -⟩ := hb'
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hl5 : KSS N = 52 * N + 40 := KMS_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have ek := karr_kind hK v hvm; have er := karr_r hK v hvm; have ec := karr_c hK v hvm
  have hcw := hc ⟨v, hvm⟩
  have hrv := hr ⟨v, hvm⟩
  have hKW := KW_eq N
  have hKGS : KGS N = 55 * N + 45 := by unfold KGS; rw [KMS_eq, KW_eq]; ring
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hKRS := (space_big N).2.2.2.1
  have hsp2 := (space_big N).2.1
  have q3 := hag7 3 (by simp [LGV])
  have hrN : (K.r ⟨v, hvm⟩) ≤ N + 2 := by omega
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = σ.mem ∧ Agree σ σ' LGV ∧ σ'.loc 17 = j ∧
    σ'.loc 16 = gM K N t ⟨v, hvm⟩ (j - t) ∧ σ'.loc 9 = (if gB K t ⟨v, hvm⟩ then 1 else 0) ∧
    σ'.loc 10 = (if gInsP K t ⟨v, hvm⟩ m then 1 else 0) ∧
    σ'.loc 7 = (if K.kind ⟨v, hvm⟩ = .active then 1 else 0)
  refine forGB' (I := I) t (K.r ⟨v, hvm⟩).toNat (cHall N) (4 * N + 8) trivial
    (by show σ7.loc 3 = _; rw [q3, ht]) (by omega) (by push_cast; omega) ?_ ?_ ?_ (by omega) 30
    (by unfold gvLoopT; omega) ?_
  · refine ⟨by simp [qm], Agree.setv _ (by simp [LGV]) hag7, by simp, ?_, ?_, ?_, ?_⟩
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.sub_self]
      rw [v16]; rfl
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact q9
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact q10
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact q7
  · rintro j σ' - - ⟨hm', hag', h17, -⟩
    refine ⟨h17, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, hag' 32 (by simp [LGV]), hag' 4 (by simp [LGV]),
        hb32, hv, true_and, Limits.Addr]
      rw [abs_le]; omega
    · simp only [Expr.val, Op.eval, hag' 32 (by simp [LGV]), hag' 4 (by simp [LGV]), hb32, hv,
        hm', toNat_add_cast, er]
      omega
  · rintro j σ' htj hj ⟨hm', hag', h17, h16', h9', h10', h7'⟩
    have hK' : KArrIs σ'.mem N (KKIND2 N) K := by rw [hm']; exact hK
    have hbj : KBase σ' N := KBase.agree hb hag' (by simp [LGV] <;> omega)
    have hS0j : σ'.mem (KSS N + j + 1) = S0 K j := by
      rw [hm', show KSS N + j + 1 = KSS N + (j + 1) by ring, hS0 (j + 1) (by omega)]; push_cast; ring_nf
    refine Ends.mono (hallR_spec hok hW σ' hK' t v j hbj (by rw [hag' 1 (by simp [LGV]), hm1])
      (by rw [hag' 3 (by simp [LGV]), ht]) (by rw [hag' 4 (by simp [LGV]), hv]) h17 (by omega)
      hvm h7' _ h16' (gM_abs K N t _ hmN _) hS0j) le_rfl ?_
    rintro σ'' ⟨hm'', hag'', h16''⟩
    have keep : ∀ i, i ∉ LHA → σ''.loc i = σ'.loc i := hag''
    refine ⟨by rw [keep 17 (by simp [LHA]), h17], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hm'', hm']
    · intro i hi
      have hi0 := hi
      have hi' : i ∉ LHA := fun h => hi (by
        simp only [LHA, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [LGV])
      simp only [LGV, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [State.setv_loc, hi, keep i hi', hag' i hi0]
    · simp
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [h16'', show j + 1 - t = (j - t) + 1 by omega, gM]
      congr 2; push_cast; omega
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [keep 9 (by simp [LHA]), h9']
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [keep 10 (by simp [LHA]), h10']
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [keep 7 (by simp [LHA]), h7']
  · rintro σ' ⟨hm', hag', -, h16', h9', h10', -⟩
    exact gvStore hok hW σ hK t v hb hm1 ht hv htR hvm σ' hm' hag' h9' h10' (fun _ => h16') (by rw [h16']; exact gM_abs K N t _ hmN _)
set_option maxHeartbeats 1000000 in
theorem gvB_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (hK : KArrIs σ.mem N (KKIND2 N) K) (t v : ℕ)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (ht : σ.loc 3 = t) (hv : σ.loc 4 = v)
    (htR : t < R) (hvm : v < m)
    (hS0 : ∀ i, i < R + 1 → σ.mem (KSS N + i) = S0 K ((i : ℤ) - 1)) :
    Ends lim P d gvB σ (cGV N) (fun σ' => σ'.mem = Function.update σ.mem (gcell N t v) (Gval K N t ⟨v, hvm⟩) ∧ Agree σ σ' LGV) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, hr, hc⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hsp := hok.space
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, -, -⟩ := hb'
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hl5 : KSS N = 52 * N + 40 := KMS_eq N
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have ek := karr_kind hK v hvm; have er := karr_r hK v hvm; have ec := karr_c hK v hvm
  have hcw := hc ⟨v, hvm⟩
  have hrv := hr ⟨v, hvm⟩
  have hKW := KW_eq N
  have hKGS : KGS N = 55 * N + 45 := by unfold KGS; rw [KMS_eq, KW_eq]; ring
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hKRS := (space_big N).2.2.2.1
  have hsp2 := (space_big N).2.1
  have c1 := capCode_lt _ hcw (t : ℤ) (by unfold TOPV; omega)
  refine Ends.mono (T := gvT N) ?_ (gvT_le N) (fun _ h => h)
  unfold gvB gvT
  refine wp_chain gv5 _ σ _ _ (by omega) ?_
  simp only [Nat.add_sub_cancel_left]
  simp only [gv5, slist, wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq,
    bfl_lt, State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
    hb30, hb32, hb33, ht, hv, Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
  simp only [toNat_add_cast, ek, er, ec, c1, kindCode_eq0, kindCode_eq2, b01_mul, one_sub_b01,
    abs_b01_le _ _ hw1, true_and, and_true]
  and_intros
  all_goals first
    | exact True.intro
    | (simp only [Limits.Addr]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> split_ifs <;> omega)
    | omega
    | skip
  refine Ends.seqB (T₁ := cIns N) (by omega) ?_
  refine Ends.mono (insB_spec hok hW _ ?_ t v ?_ ?_ ?_ ?_ (by omega) hvm) le_rfl ?_
  · simpa using hK
  · refine KBase.agree hb ?_ (L := [5, 6, 7, 8, 9]) (by simp <;> omega)
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [State.setv_loc, hi]
  · simp [hm1]
  · simp [ht]
  · simp [hv]
  rintro σ6 ⟨hm6, hag6, h10⟩
  simp only [State.setv_mem] at hm6
  have f9 : σ6.loc 9 = (if gB K t ⟨v, hvm⟩ then 1 else 0) := by
    rw [hag6 9 (by simp [LIN])]; simp only [State.setv_loc, Function.update_apply, ↓reduceIte]
    apply b01_congr; unfold gB; push_cast; tauto
  have f7 : σ6.loc 7 = (if K.kind ⟨v, hvm⟩ = .active then 1 else 0) := by
    rw [hag6 7 (by simp [LIN])]; simp [State.setv_loc, Function.update_apply]
  have hag6' : Agree σ σ6 LGV := by
    intro i hi
    have hi' : i ∉ LIN := fun h => hi (by
      simp only [LIN, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h <;> subst h <;> simp [LGV])
    rw [hag6 i hi']
    simp only [LGV, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [State.setv_loc, hi]
  have hb6 : KBase σ6 N := KBase.agree hb hag6' (by simp [LGV] <;> omega)
  have g3 := hag6' 3 (by simp [LGV]); have g4 := hag6' 4 (by simp [LGV])
  have g1 := hag6' 1 (by simp [LGV]); have g0 := hag6' 0 (by simp [LGV])
  have g32 := hag6' 32 (by simp [LGV])
  have g7 := f7
  rw [Nat.add_sub_cancel_left]
  refine Ends.setB ?_ (by omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, g0, hb0, true_and]
    simp only [abs_le, Nat.cast_ofNat]; and_intros <;> push_cast <;> linarith
  rw [Nat.add_sub_cancel_left]
  have v16 : (σ6.setv 16 ((k 0 -' (k 4 *' Light.v 0 +' k 20)).val σ6)).loc 16 = -(4 * (N : ℤ) + 20) := by
    simp only [State.setv_loc, Function.update_apply, ↓reduceIte, Expr.val, Op.eval, g0, hb0]
    push_cast; ring
  have hag7 : Agree σ (σ6.setv 16 ((k 0 -' (k 4 *' Light.v 0 +' k 20)).val σ6)) LGV :=
    Agree.setv _ (by simp [LGV]) hag6'
  have q9 : (σ6.setv 16 ((k 0 -' (k 4 *' Light.v 0 +' k 20)).val σ6)).loc 9 =
      (if gB K t ⟨v, hvm⟩ then 1 else 0) := by
    simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact f9
  have q10 : (σ6.setv 16 ((k 0 -' (k 4 *' Light.v 0 +' k 20)).val σ6)).loc 10 =
      (if gInsP K t ⟨v, hvm⟩ m then 1 else 0) := by
    simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact h10
  have q7 : (σ6.setv 16 ((k 0 -' (k 4 *' Light.v 0 +' k 20)).val σ6)).loc 7 =
      (if K.kind ⟨v, hvm⟩ = .active then 1 else 0) := by
    simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact f7
  have qm : (σ6.setv 16 ((k 0 -' (k 4 *' Light.v 0 +' k 20)).val σ6)).mem = σ.mem := by
    simp only [State.setv_mem]; exact hm6
  have q3 := hag7 3 (by simp [LGV]); have q4 := hag7 4 (by simp [LGV])
  have q32 := hag7 32 (by simp [LGV])
  have hsp' : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  refine Ends.iteB ?_ (by omega) ?_ ?_
  · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, State.setv_loc, Function.update_apply,
      Nat.reduceEqDiff, ↓reduceIte, g32, g4, hb32, hv, true_and, Limits.Addr]
    rw [abs_le]; omega
  · intro hc'
    simp only [Cond.Holds, Expr.val, Op.eval, State.setv_loc, State.setv_mem, Function.update_apply,
      Nat.reduceEqDiff, ↓reduceIte, g32, g4, g3, hb32, hv, ht, hm6, toNat_add_cast, er] at hc'
    rw [Nat.add_sub_cancel_left]
    exact gvLoop hok hW σ hK t v hb hm1 ht hv htR hvm hS0 _ qm hag7 v16 q9 q10 q7 hc'
  · intro hc'
    simp only [Cond.Holds, Expr.val, Op.eval, State.setv_loc, State.setv_mem, Function.update_apply,
      Nat.reduceEqDiff, ↓reduceIte, g32, g4, g3, hb32, hv, ht, hm6, toNat_add_cast, er] at hc'
    refine Ends.skipB ?_
    refine Ends.mono (gvStore hok hW σ hK t v hb hm1 ht hv htR hvm _ qm hag7 q9 q10 ?_ ?_) (by omega)
      (fun _ h => h)
    · rintro ⟨⟨-, h2, -⟩, -⟩; exact absurd h2 hc'
    · rw [v16, abs_le]; constructor <;> linarith
end
end WSR.KMP


