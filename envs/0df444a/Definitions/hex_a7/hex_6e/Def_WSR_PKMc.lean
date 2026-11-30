-- Prove2me | Definitions.hex_a7.hex_6e.Def_WSR_PKMc
-- name    : WSR_PKMc
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:24:00.52878+00:00
-- url     : https://prove2.me/theorems/a76ef507-40d7-5066-86ba-1bbc5545cdad
-- title:
--   Two-master roommates program verification unit WSR_PKMc
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_27.hex_f3.Def_WSR_PKMb
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem gcell_inj (N t v t' v' : ℕ) (hv : v < KW N) (hv' : v' < KW N)
    (h : gcell N t v = gcell N t' v') : t = t' ∧ v = v' := by
  unfold gcell at h
  have h1 : t * KW N + v = t' * KW N + v' := by omega
  have h2 := congrArg (· / KW N) h1
  have h3 := congrArg (· % KW N) h1
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv,
    Nat.mul_comm t', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv'] at h2
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv,
    Nat.mul_comm t', Nat.mul_add_mod, Nat.mod_eq_of_lt hv'] at h3
  omega
theorem gcell_range (N t v : ℕ) (ht : t ≤ N + 3) (hv : v < KW N) :
    KGS N ≤ gcell N t v ∧ gcell N t v < KRS N := by
  unfold gcell KRS KGS
  have : t * KW N + v < (N + 4) * KW N := by
    calc t * KW N + v < t * KW N + KW N := by omega
      _ = (t + 1) * KW N := by ring
      _ ≤ (N + 4) * KW N := Nat.mul_le_mul_right _ (by omega)
  omega
def LG : List ℕ := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
def cG (N : ℕ) : ℕ := 100 + (4 * N + 8) * (40 + (4 * N + 8) * (20 + cGV N))
def GDone {m : ℕ} (K : Kernel (Fin m) ℤ) (N : ℕ) (mem : ℕ → ℤ) (t v : ℕ) : Prop :=
  ∀ t' v' (hv' : v' < m), (t' < t ∨ (t' = t ∧ v' < v)) → mem (gcell N t' v') = Gval K N t' ⟨v', hv'⟩
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem g_spec {N m R d0 h0 : ℕ} (hok : OkL lim N d0 h0) {K : Kernel (Fin m) ℤ}
    (hW : KWf N K R) (σ : State) (hK : KArrIs σ.mem N (KKIND2 N) K)
    (hN : σ.loc 0 = N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R)
    (hS0 : ∀ i, i < R + 1 → σ.mem (KSS N + i) = S0 K ((i : ℤ) - 1)) :
    Ends lim P d gBody σ (cG N) (fun σ' =>
      (∀ a, (a < KGS N ∨ KRS N ≤ a) → σ'.mem a = σ.mem a) ∧
      ∀ t v (hv : v < m), t < R → σ'.mem (gcell N t v) = Gval K N t ⟨v, hv⟩) := by
  have hw := okw hok
  have hW' := hW
  obtain ⟨hmK, hRN, -, -⟩ := hW'
  have hmN : m ≤ 3 * N + 3 := hmK
  have hKW := KW_eq N
  have hKGS : KGS N = 55 * N + 45 := by unfold KGS; rw [KMS_eq, KW_eq]; ring
  have hl5 : KSS N = 52 * N + 40 := KMS_eq N
  have hl1 := KKIND2_eq N
  have hS := (space_big N).1
  have hw0 : (0 : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ SPACE N := by positivity
    linarith
  unfold gBody
  refine preB hok hN (by unfold cG; omega) ?_
  intro σ1 hm1 hloc1 hb1
  have g1 : σ1.loc 1 = m := by rw [hloc1 1 (by omega), hm]
  have g2 : σ1.loc 2 = R := by rw [hloc1 2 (by omega), hR]
  have keepK : ∀ mem : ℕ → ℤ, (∀ a, (a < KGS N ∨ KRS N ≤ a) → mem a = σ.mem a) →
      KArrIs mem N (KKIND2 N) K ∧ ∀ i, i < R + 1 → mem (KSS N + i) = S0 K ((i : ℤ) - 1) := by
    intro mem hf
    refine ⟨karr_low hK hmK (fun a ha => hf a (Or.inl (by rw [hKGS]; rw [KMS_eq] at ha; omega))),
      fun i hi => by rw [hf _ (Or.inl (by omega))]; exact hS0 i hi⟩
  let I : ℕ → State → Prop := fun t σ' => σ'.loc 3 = t ∧ Agree σ1 σ' LG ∧
    (∀ a, (a < KGS N ∨ KRS N ≤ a) → σ'.mem a = σ.mem a) ∧ GDone K N σ'.mem t 0
  refine forGL' (I := I) 0 R ((4 * N + 8) * (20 + cGV N) + 20) (4 * N + 8) (by simp; linarith) rfl
    (Nat.zero_le _) (by push_cast; linarith) ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, Agree.setv _ (by simp [LG]) (Agree.refl _ _), fun a _ => by simp [hm1], ?_⟩
    intro t' v' _ h; omega
  · rintro j σ' - - ⟨h3, hag, -⟩
    refine ⟨h3, trivial, ?_⟩
    simp only [Expr.val]; rw [hag 2 (by simp [LG]), g2]
  · rintro t σ' - ht ⟨h3, hag, hfr, hdone⟩
    let I2 : ℕ → State → Prop := fun v σ'' => σ''.loc 3 = t ∧ σ''.loc 4 = v ∧ Agree σ1 σ'' LG ∧
      (∀ a, (a < KGS N ∨ KRS N ≤ a) → σ''.mem a = σ.mem a) ∧ GDone K N σ''.mem t v
    refine forGL' (I := I2) 0 m (cGV N) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
      (by push_cast; linarith) ?_ ?_ ?_ (by omega) (by simp only [Expr.cost, forOv]; nlinarith) ?_
    · refine ⟨by simp [h3], by simp, Agree.setv _ (by simp [LG]) hag, by simpa using hfr, ?_⟩
      simpa using hdone
    · rintro j σ'' - - ⟨-, h4, hag2, -⟩
      refine ⟨h4, trivial, ?_⟩
      simp only [Expr.val]; rw [hag2 1 (by simp [LG]), g1]
    · rintro v σ'' - hv ⟨h3', h4, hag2, hfr2, hd2⟩
      obtain ⟨hK2, hS02⟩ := keepK σ''.mem hfr2
      have hb2 : KBase σ'' N := KBase.agree hb1 hag2 (by simp [LG] <;> omega)
      refine Ends.mono (gvB_spec hok hW σ'' hK2 t v hb2 (by rw [hag2 1 (by simp [LG]), g1]) h3' h4
        ht hv hS02) le_rfl ?_
      rintro σ3 ⟨hm3, hag3⟩
      have hr := gcell_range N t v (by omega) (by omega)
      refine ⟨by rw [hag3 4 (by simp [LGV]), h4], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        rw [hag3 3 (by simp [LGV]), h3']
      · simp
      · intro i hi
        have hi0 := hi
        simp only [LG, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        have hi' : i ∉ LGV := by simp only [LGV, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
        simp [State.setv_loc, hi, hag3 i hi', hag2 i hi0]
      · intro a ha
        simp only [State.setv_mem, hm3, Function.update_apply]
        rw [if_neg (by omega)]; exact hfr2 a ha
      · intro t' v' hv' hh
        simp only [State.setv_mem, hm3, Function.update_apply]
        by_cases he : gcell N t' v' = gcell N t v
        · obtain ⟨rfl, rfl⟩ := gcell_inj N t' v' t v (by omega) (by omega) he
          rw [if_pos rfl]
        · rw [if_neg he]
          refine hd2 t' v' hv' ?_
          rcases hh with hh | ⟨rfl, hh⟩
          · exact Or.inl hh
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
            · exact Or.inr ⟨rfl, hh⟩
            · exact absurd rfl he
    · rintro σ'' ⟨h3', -, hag2, hfr2, hd2⟩
      refine ⟨h3', ?_, ?_, ?_, ?_⟩
      · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; push_cast; rfl
      · exact Agree.setv _ (by simp [LG]) hag2
      · simpa using hfr2
      · intro t' v' hv' hh
        simp only [State.setv_mem]
        refine hd2 t' v' hv' ?_
        rcases hh with hh | ⟨-, hh⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
          · exact Or.inl hh
          · exact Or.inr ⟨rfl, hv'⟩
        · omega
  · apply Nat.le_sub_of_add_le; unfold cG; simp only [Expr.cost, forOv]
    generalize cGV N = C; generalize 4 * N + 8 = L; ring_nf; omega
  · rintro σ' ⟨-, -, hfr, hd⟩
    exact ⟨hfr, fun t v hv htR => hd t v hv (Or.inl htR)⟩
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
section
variable {m : ℕ} (K : Kernel (Fin m) ℤ) (R : ℕ)
def KArc (s s' : KSt (Fin m)) : Prop :=
  (s'.e = none ∧ s'.t = s.t + 1 ∧ ∃ jj : ℕ, s'.k = s.k + jj ∧ TierOK K s.t s.e none jj ∧
      s.k + jj ≤ KK K ∧ 0 ≤ S0 K s.t + 2 * ((s.k + jj : ℕ) : ℤ) ∧ s.t + 1 < (R : ℤ)) ∨
  (∃ (jj : ℕ) (u v : Fin m), K.kind u = .active ∧ K.r u = s.t ∧ s.e ≠ some u ∧
      TierOK K s.t s.e (some u) jj ∧ JumpOK K s.t s.e (s.k + jj) u v ∧
      s' = ⟨K.r v, some v, s.k + jj + (if K.kind v = .active then 1 else 0)⟩)
theorem KReach_iff (s : KSt (Fin m)) :
    KReach K R s ↔ (s = ⟨0, none, 0⟩ ∧ 0 ≤ S0 K (-1)) ∨ ∃ s0, KReach K R s0 ∧ KArc K R s0 s := by
  constructor
  · intro h
    cases h with
    | init h0 => exact Or.inl ⟨rfl, h0⟩
    | @next t e k jj h1 h2 h3 h4 h5 =>
      exact Or.inr ⟨⟨t, e, k⟩, h1, Or.inl ⟨rfl, rfl, jj, rfl, h2, h3, h4, h5⟩⟩
    | @jump t e k jj u v h1 h2 h3 h4 h5 h6 =>
      exact Or.inr ⟨⟨t, e, k⟩, h1, Or.inr ⟨jj, u, v, h2, h3, h4, h5, h6, rfl⟩⟩
  · rintro (⟨rfl, h0⟩ | ⟨⟨t, e, k⟩, h1, h2⟩)
    · exact KReach.init h0
    · rcases h2 with ⟨he, ht, jj, hk, a, b, c, d⟩ | ⟨jj, u, v, a, b, c, d, f, rfl⟩
      · obtain ⟨t', e', k'⟩ := s
        simp only at he ht hk
        subst he ht hk
        exact KReach.next h1 a b c d
      · exact KReach.jump h1 a b c d f
theorem KArc_lt {s s' : KSt (Fin m)} (h : KArc K R s s') : s.t < s'.t := by
  rcases h with ⟨-, ht, -⟩ | ⟨jj, u, v, -, -, -, -, hj, rfl⟩
  · omega
  · exact hj.2.2.2.1
theorem KReach_bounds {N : ℕ} (hW : KWf N K R) (hR : 1 ≤ R) {s : KSt (Fin m)}
    (h : KReach K R s) :
    0 ≤ s.t ∧ s.t < R ∧ s.k ≤ KK K ∧ ∀ w, s.e = some w → K.r w = s.t := by
  induction h with
  | init _ => refine ⟨le_rfl, by simp only; omega, Nat.zero_le _, fun w hw => by simp at hw⟩
  | next _ _ h3 _ h5 ih =>
    obtain ⟨i0, -, -, -⟩ := ih
    simp only at i0
    refine ⟨by simp only; omega, h5, h3, fun w hw => by simp at hw⟩
  | @jump t e k jj u v _ _ _ _ _ hj ih =>
    obtain ⟨hr0, hrR⟩ := hW.2.2.1 v
    refine ⟨hr0, hrR, hj.2.2.2.2.2.2.2.2.1, fun w hw => ?_⟩
    simp only [Option.some.injEq] at hw
    subst hw; rfl
theorem KAccept_iff :
    KAccept K R ↔ ∃ (e : Option (Fin m)) (k : ℕ), k ≤ KK K ∧ KReach K R ⟨(R : ℤ) - 1, e, k⟩ ∧
      TierOK K ((R : ℤ) - 1) e none (KK K - k) ∧ 0 ≤ S0 K ((R : ℤ) - 1) + 2 * (KK K : ℤ) := by
  constructor
  · rintro ⟨e, k, jj, h1, h2, h3, h4⟩
    refine ⟨e, k, by omega, h1, ?_, ?_⟩
    · rw [show KK K - k = jj by omega]; exact h2
    · rw [← h3]; exact h4
  · rintro ⟨e, k, hk, h1, h2, h3⟩
    refine ⟨e, k, KK K - k, h1, h2, by omega, ?_⟩
    rw [show k + (KK K - k) = KK K by omega]; exact h3
theorem JumpOK_iff (N tn : ℕ) (e : Option (Fin m)) (k0 : ℕ) (u v : Fin m)
    (hk : 2 * k0 < 4 * N + 20) :
    JumpOK K (tn : ℤ) e k0 u v ↔ v ≠ u ∧ e ≠ some v ∧ (K.kind v = .token → K.marked u = true) ∧
      (K.r v : WithTop ℤ) ≤ K.c u ∧ k0 + (if K.kind v = .active then 1 else 0) ≤ KK K ∧
      Gval K N tn v ≤ 2 * (k0 : ℤ) := by
  rw [Gval_le K N tn v k0 hk]
  unfold JumpOK gB gInsP
  constructor
  · rintro ⟨a, b, c, d, f, g, h, i, j, l⟩
    refine ⟨a, b, f, g, j, ⟨c, d, ?_⟩, ?_, l⟩
    · rintro ⟨x, y⟩; exact absurd (h x) (not_le.2 y)
    · intro w _ hw1 hw2 hw3; exact i w hw1 hw2 hw3
  · rintro ⟨a, b, f, g, j, ⟨c, d, h⟩, i, l⟩
    refine ⟨a, b, c, d, f, g, ?_, ?_, j, l⟩
    · intro hx; exact not_lt.1 (fun y => h ⟨hx, y⟩)
    · intro w hw1 hw2 hw3; exact i w w.isLt hw1 hw2 hw3
theorem KK_le : 2 * KK K ≤ m := by
  unfold KK
  have h1 : nA K ≤ m := by
    unfold nA
    calc (Finset.univ.filter fun x => K.kind x = .active).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_filter_le _ _
      _ = m := by simp
  have h2 := Nat.mul_div_le (nA K - nT K) 2
  omega
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
section
variable {m : ℕ} (K : Kernel (Fin m) ℤ) (R : ℕ)
def RchT (T t e k : ℕ) : Prop :=
  (t = 0 ∧ e = 0 ∧ k = 0 ∧ 0 ≤ S0 K (-1)) ∨
  ∃ t0 e0 k0 : ℕ, t0 < T ∧ e0 ≤ m ∧ k0 ≤ KK K ∧ KReach K R ⟨(t0 : ℤ), eOpt e0, k0⟩ ∧
    KArc K R ⟨(t0 : ℤ), eOpt e0, k0⟩ ⟨(t : ℤ), eOpt e, k⟩
def encE : Option (Fin m) → ℕ
  | none => 0
  | some w => (w : ℕ) + 1
theorem encE_le (o : Option (Fin m)) : encE o ≤ m := by
  cases o with
  | none => simp [encE]
  | some w => simp only [encE]; omega
theorem eOpt_encE (o : Option (Fin m)) : eOpt (m := m) (encE o) = o := by
  cases o with
  | none => simp [encE, eOpt]
  | some w => rw [eOpt_eq_some _ (encE_le (some w))]; simp [encE]
theorem eOpt_none {e : ℕ} (he : e ≤ m) (h : eOpt (m := m) e = none) : e = 0 := by
  unfold eOpt at h
  split_ifs at h with h1
  omega
theorem RchT_zero (t e k : ℕ) : RchT K R 0 t e k ↔ (t = 0 ∧ e = 0 ∧ k = 0 ∧ 0 ≤ S0 K (-1)) := by
  unfold RchT
  constructor
  · rintro (h | ⟨t0, -, -, h, -⟩)
    · exact h
    · omega
  · exact Or.inl
theorem RchT_succ (T t e k : ℕ) : RchT K R (T + 1) t e k ↔ RchT K R T t e k ∨
    ∃ e0 k0 : ℕ, e0 ≤ m ∧ k0 ≤ KK K ∧ KReach K R ⟨(T : ℤ), eOpt e0, k0⟩ ∧
      KArc K R ⟨(T : ℤ), eOpt e0, k0⟩ ⟨(t : ℤ), eOpt e, k⟩ := by
  unfold RchT
  constructor
  · rintro (h | ⟨t0, e0, k0, ht, a, b, c, d⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · exact Or.inl (Or.inr ⟨t0, e0, k0, ht, a, b, c, d⟩)
      · exact Or.inr ⟨e0, k0, a, b, c, d⟩
  · rintro ((h | ⟨t0, e0, k0, ht, a, b, c, d⟩) | ⟨e0, k0, a, b, c, d⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t0, e0, k0, by omega, a, b, c, d⟩
    · exact Or.inr ⟨T, e0, k0, by omega, a, b, c, d⟩
theorem RchT_iff {N : ℕ} (hW : KWf N K R) (hR : 1 ≤ R) (T t e k : ℕ) (htT : t ≤ T) (he : e ≤ m) :
    RchT K R T t e k ↔ KReach K R ⟨(t : ℤ), eOpt e, k⟩ := by
  constructor
  · rintro (⟨rfl, rfl, rfl, h0⟩ | ⟨t0, e0, k0, -, -, -, h1, h2⟩)
    · have : eOpt (m := m) 0 = none := by simp [eOpt]
      rw [this]; exact KReach.init h0
    · exact (KReach_iff K R _).2 (Or.inr ⟨_, h1, h2⟩)
  · intro h
    rcases (KReach_iff K R _).1 h with ⟨hs, h0⟩ | ⟨s0, h1, h2⟩
    · simp only [KSt.mk.injEq] at hs
      obtain ⟨ht, hee, hk⟩ := hs
      exact Or.inl ⟨by omega, eOpt_none he hee, hk, h0⟩
    · right
      obtain ⟨b0, -, bk, -⟩ := KReach_bounds K R hW hR h1
      have hlt := KArc_lt K R h2
      simp only at hlt
      obtain ⟨t0, e0, k0⟩ := s0
      simp only at b0 bk hlt
      refine ⟨t0.toNat, encE e0, k0, by omega, encE_le e0, bk, ?_, ?_⟩
      · rw [eOpt_encE, Int.toNat_of_nonneg b0]; exact h1
      · rw [eOpt_encE, Int.toNat_of_nonneg b0]; exact h2
end
end WSR.KMP


