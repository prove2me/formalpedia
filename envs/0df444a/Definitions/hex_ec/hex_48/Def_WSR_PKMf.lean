-- Prove2me | Definitions.hex_ec.hex_48.Def_WSR_PKMf
-- name    : WSR_PKMf
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T01:20:52.554553+00:00
-- url     : https://prove2.me/theorems/ec481db2-6bd9-5c62-a613-d340d37eb056
-- title:
--   Two-master roommates program verification unit WSR_PKMf
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_84.hex_8c.Def_WSR_PKMe
import Definitions.hex_a7.hex_6e.Def_WSR_PKMc
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem divmod_inj (B a r a' r' : ℕ) (hr : r < B) (hr' : r' < B) (h : a * B + r = a' * B + r') :
    a = a' ∧ r = r' := by
  have h2 := congrArg (· / B) h
  have h3 := congrArg (· % B) h
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr,
    Nat.mul_comm a', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr'] at h2
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    Nat.mul_comm a', Nat.mul_add_mod, Nat.mod_eq_of_lt hr'] at h3
  omega
theorem kcell_inj (N t e k t' e' k' : ℕ) (he : e < KW N) (hk : k < KW N) (he' : e' < KW N)
    (hk' : k' < KW N) (h : kcell N t e k = kcell N t' e' k') : t = t' ∧ e = e' ∧ k = k' := by
  unfold kcell at h
  have r1 : e * KW N + k < KWW N := by
    unfold KWW
    calc e * KW N + k < e * KW N + KW N := by omega
      _ = (e + 1) * KW N := by ring
      _ ≤ KW N * KW N := Nat.mul_le_mul_right _ (by omega)
  have r2 : e' * KW N + k' < KWW N := by
    unfold KWW
    calc e' * KW N + k' < e' * KW N + KW N := by omega
      _ = (e' + 1) * KW N := by ring
      _ ≤ KW N * KW N := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h1, h2⟩ := divmod_inj (KWW N) t (e * KW N + k) t' (e' * KW N + k') r1 r2 (by omega)
  obtain ⟨h3, h4⟩ := divmod_inj (KW N) e k e' k' hk hk' h2
  exact ⟨h1, h3, h4⟩
section
variable {m : ℕ} (K : Kernel (Fin m) ℤ) (R N : ℕ)
def RSet (T a : ℕ) : Prop :=
  ∃ t' e' k' : ℕ, t' < N + 4 ∧ e' ≤ m ∧ k' ≤ KK K ∧ a = kcell N t' e' k' ∧ RchT K R T t' e' k'
def TierSet (B : ℕ → Prop) (t : ℕ) (Q : ℕ → ℕ → Prop) (a : ℕ) : Prop :=
  B a ∨ ∃ e0 k0 : ℕ, Q e0 k0 ∧ e0 ≤ m ∧ k0 ≤ KK K ∧ B (kcell N t e0 k0) ∧ PushSet K R N t e0 k0 a
theorem pushSet_not_same (hW : KWf N K R) (t e0 k0 e k : ℕ) (he : e ≤ m) (hk : k ≤ KK K) :
    ¬ PushSet K R N t e0 k0 (kcell N t e k) := by
  rintro ⟨t', e', k', h1, h2, h3, h4, h5⟩
  have hmK := hW.1
  have hKKm := KK_le K
  have hKW := KW_eq N
  have hm : m ≤ 3 * N + 3 := hmK
  obtain ⟨rfl, -, -⟩ := kcell_inj N t e k t' e' k' (by omega) (by omega) (by omega) (by omega) h4
  have := KArc_lt K R h5
  simp only at this
  omega
theorem tierSet_cell (hW : KWf N K R) (B : ℕ → Prop) (t : ℕ) (Q : ℕ → ℕ → Prop) (e k : ℕ) (he : e ≤ m)
    (hk : k ≤ KK K) : TierSet K R N B t Q (kcell N t e k) ↔ B (kcell N t e k) := by
  unfold TierSet
  constructor
  · rintro (h | ⟨e0, k0, -, -, -, -, h⟩)
    · exact h
    · exact absurd h (pushSet_not_same K R N hW t e0 k0 e k he hk)
  · exact Or.inl
theorem tierSet_stepK (hW : KWf N K R) (B : ℕ → Prop) (t e k : ℕ) (he : e ≤ m) (hk : k ≤ KK K) (a : ℕ) :
    (TierSet K R N B t (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < k)) a ∨
      (TierSet K R N B t (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < k)) (kcell N t e k) ∧
        PushSet K R N t e k a)) ↔
      TierSet K R N B t (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < k + 1)) a := by
  rw [tierSet_cell K R N hW B t _ e k he hk]
  unfold TierSet
  constructor
  · rintro ((h | ⟨e0, k0, h1, h2, h3, h4, h5⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e0, k0, by omega, h2, h3, h4, h5⟩
    · exact Or.inr ⟨e, k, by omega, he, hk, h1, h2⟩
  · rintro (h | ⟨e0, k0, h1, h2, h3, h4, h5⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hh : e0 = e ∧ k0 = k
      · obtain ⟨rfl, rfl⟩ := hh; exact Or.inr ⟨h4, h5⟩
      · exact Or.inl (Or.inr ⟨e0, k0, by omega, h2, h3, h4, h5⟩)
theorem tierSet_endK (B : ℕ → Prop) (t e a : ℕ) :
    TierSet K R N B t (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < KK K + 1)) a ↔
      TierSet K R N B t (fun e0 _ => e0 < e + 1) a := by
  unfold TierSet
  constructor
  · rintro (h | ⟨e0, k0, h1, h2, h3, h4, h5⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e0, k0, by omega, h2, h3, h4, h5⟩
  · rintro (h | ⟨e0, k0, h1, h2, h3, h4, h5⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e0, k0, by omega, h2, h3, h4, h5⟩
theorem tierSet_startK (B : ℕ → Prop) (t e a : ℕ) :
    TierSet K R N B t (fun e0 _ => e0 < e) a ↔
      TierSet K R N B t (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < 0)) a := by
  unfold TierSet
  constructor
  · rintro (h | ⟨e0, k0, h1, h2, h3, h4, h5⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e0, k0, by omega, h2, h3, h4, h5⟩
  · rintro (h | ⟨e0, k0, h1, h2, h3, h4, h5⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e0, k0, by omega, h2, h3, h4, h5⟩
theorem tierSet_zero (B : ℕ → Prop) (t a : ℕ) : TierSet K R N B t (fun e0 _ => e0 < 0) a ↔ B a := by
  unfold TierSet
  constructor
  · rintro (h | ⟨e0, k0, h1, -⟩)
    · exact h
    · omega
  · exact Or.inl
theorem rset_cell (hW : KWf N K R) (hR : 1 ≤ R) (T e k : ℕ) (hTN : T < N + 4) (he : e ≤ m)
    (hk : k ≤ KK K) : RSet K R N T (kcell N T e k) ↔ KReach K R ⟨(T : ℤ), eOpt e, k⟩ := by
  have hmK := hW.1
  have hKKm := KK_le K
  have hKW := KW_eq N
  have hm : m ≤ 3 * N + 3 := hmK
  rw [← RchT_iff K R hW hR T T e k le_rfl he]
  constructor
  · rintro ⟨t', e', k', -, h2, h3, h4, h5⟩
    obtain ⟨rfl, rfl, rfl⟩ := kcell_inj N T e k t' e' k' (by omega) (by omega) (by omega) (by omega) h4
    exact h5
  · intro h; exact ⟨T, e, k, hTN, he, hk, rfl, h⟩
theorem rset_succ (hW : KWf N K R) (hR : 1 ≤ R) (T : ℕ) (hTN : T < N + 4) (a : ℕ) :
    TierSet K R N (RSet K R N T) T (fun e0 _ => e0 < m + 1) a ↔ RSet K R N (T + 1) a := by
  unfold TierSet
  constructor
  · rintro (⟨t', e', k', h1, h2, h3, h4, h5⟩ | ⟨e0, k0, -, h2, h3, h4, ⟨t', e', k', g1, g2, g3, g4, g5⟩⟩)
    · exact ⟨t', e', k', h1, h2, h3, h4, (RchT_succ K R T t' e' k').2 (Or.inl h5)⟩
    · rw [rset_cell K R N hW hR T e0 k0 hTN h2 h3] at h4
      exact ⟨t', e', k', g1, g2, g3, g4, (RchT_succ K R T t' e' k').2 (Or.inr ⟨e0, k0, h2, h3, h4, g5⟩)⟩
  · rintro ⟨t', e', k', h1, h2, h3, h4, h5⟩
    rcases (RchT_succ K R T t' e' k').1 h5 with h5 | ⟨e0, k0, g2, g3, g4, g5⟩
    · exact Or.inl ⟨t', e', k', h1, h2, h3, h4, h5⟩
    · refine Or.inr ⟨e0, k0, by omega, g2, g3, ?_, ⟨t', e', k', h1, h2, h3, h4, g5⟩⟩
      exact (rset_cell K R N hW hR T e0 k0 hTN g2 g3).2 g4
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem DPMem_congr {N : ℕ} {mem0 mem : ℕ → ℤ} {S S' : ℕ → Prop} (h : DPMem N mem0 mem S)
    (hS : ∀ a, S a ↔ S' a) : DPMem N mem0 mem S' := by
  refine ⟨h.1, fun a h1 h2 => ?_⟩
  rw [h.2 a h1 h2]
  by_cases hh : S a
  · rw [if_pos hh, if_pos ((hS a).1 hh)]
  · rw [if_neg hh, if_neg (fun h' => hh ((hS a).2 h'))]
def cKL (N : ℕ) : ℕ := 20 + (4 * N + 8) * (10 + cStep N)
def cEL (N : ℕ) : ℕ := 20 + (4 * N + 8) * (10 + cKL N)
def cDP (N : ℕ) : ℕ := 20 + (4 * N + 8) * (10 + cEL N)
def cellB : Stmt :=
  .ite (M (Light.v 37 +' Light.v 8 *' Light.v 38 +' Light.v 9 *' Light.v 36 +' Light.v 10) =' Light.k 1)
    (.call 52 [Light.v 0, Light.v 1, Light.v 2, Light.v 8, Light.v 9, Light.v 10, Light.v 5] 12) .skip
theorem dpB_eq : dpB = forL 8 (Light.k 0) (Light.v 2) (forL 9 (Light.k 0) (Light.v 1 +' Light.k 1)
    (forL 10 (Light.k 0) (Light.v 5 +' Light.k 1) cellB)) := rfl
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem kLoop {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp : P[52]? = some pushBody) (σ : State) (mem0 : ℕ → ℤ) (B : ℕ → Prop) (t e : ℕ)
    (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (ht : σ.loc 8 = t) (he : σ.loc 9 = e)
    (hD : DPMem N mem0 σ.mem (TierSet K R N B t (fun e0 _ => e0 < e)))
    (hK0 : KArrIs mem0 N (KKIND2 N) K)
    (hG0 : ∀ v (hv : v < m), mem0 (gcell N t v) = Gval K N t ⟨v, hv⟩)
    (hS0 : mem0 (KSS N + t + 1) = S0 K t) (htR : t < R) (hem : e ≤ m) :
    Ends lim P d (forL 10 (Light.k 0) (Light.v 5 +' Light.k 1) cellB) σ (cKL N) (fun σ' =>
      Agree σ σ' [10, 12] ∧ DPMem N mem0 σ'.mem (TierSet K R N B t (fun e0 _ => e0 < e + 1))) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hKKm := KK_le K
  have hnw : ((KK K + 1 : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h1 : ((KK K + 1 : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast (by omega : KK K + 1 ≤ m + 1)
    have h2 : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    linarith
  let I : ℕ → State → Prop := fun k σ' => σ'.loc 10 = k ∧ Agree σ σ' [10, 12] ∧
    DPMem N mem0 σ'.mem (TierSet K R N B t (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < k)))
  refine forGL' (I := I) 0 (KK K + 1) (cStep N) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, Agree.setv _ (by simp) (Agree.refl _ _), ?_⟩
    exact DPMem_congr hD (fun a => tierSet_startK K R N B t e a)
  · rintro j σ' - - ⟨h10, hag, -⟩
    refine ⟨h10, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval]
      rw [hag 5 (by decide), hKK]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    · simp only [Expr.val, Op.eval, Nat.cast_one]
      rw [hag 5 (by decide), hKK]; push_cast; ring
  · rintro k σ' - hk ⟨h10, hag, hD'⟩
    have hb' : KBase σ' N := KBase.agree hb hag (by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
    refine Ends.mono (cellStep hok hW hp σ' mem0 _ t e k hb' (by rw [hag 1 (by decide), hm])
      (by rw [hag 2 (by decide), hR]) (by rw [hag 5 (by decide), hKK]) (by rw [hag 8 (by decide), ht])
      (by rw [hag 9 (by decide), he]) h10 hD' hK0 hG0 hS0 htR hem (by omega)) le_rfl ?_
    rintro σ'' ⟨hag'', hD''⟩
    refine ⟨by rw [hag'' 10 (by decide), h10], ?_⟩
    simp only [I]
    refine ⟨by simp, Agree.setv _ (by simp) (Agree.trans hag hag'' (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega)), ?_⟩
    simp only [State.setv_mem]
    exact DPMem_congr hD'' (fun a => tierSet_stepK K R N hW B t e k hem (by omega) a)
  · simp only [Expr.cost, forOv]; unfold cKL; norm_num
  · rintro σ' ⟨-, hag, hD'⟩
    exact ⟨hag, DPMem_congr hD' (fun a => tierSet_endK K R N B t e a)⟩
theorem eLoop {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp : P[52]? = some pushBody) (σ : State) (mem0 : ℕ → ℤ) (B : ℕ → Prop) (t : ℕ)
    (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (ht : σ.loc 8 = t)
    (hD : DPMem N mem0 σ.mem B)
    (hK0 : KArrIs mem0 N (KKIND2 N) K)
    (hG0 : ∀ v (hv : v < m), mem0 (gcell N t v) = Gval K N t ⟨v, hv⟩)
    (hS0 : mem0 (KSS N + t + 1) = S0 K t) (htR : t < R) :
    Ends lim P d (forL 9 (Light.k 0) (Light.v 1 +' Light.k 1)
      (forL 10 (Light.k 0) (Light.v 5 +' Light.k 1) cellB)) σ (cEL N) (fun σ' =>
      Agree σ σ' [9, 10, 12] ∧ DPMem N mem0 σ'.mem (TierSet K R N B t (fun e0 _ => e0 < m + 1))) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hnw : ((m + 1 : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h2 : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    push_cast; linarith
  let I : ℕ → State → Prop := fun e σ' => σ'.loc 9 = e ∧ Agree σ σ' [9, 10, 12] ∧
    DPMem N mem0 σ'.mem (TierSet K R N B t (fun e0 _ => e0 < e))
  refine forGL' (I := I) 0 (m + 1) (cKL N) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, Agree.setv _ (by simp) (Agree.refl _ _), ?_⟩
    exact DPMem_congr hD (fun a => (tierSet_zero K R N B t a).symm)
  · rintro j σ' - - ⟨h9, hag, -⟩
    refine ⟨h9, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval]
      rw [hag 1 (by decide), hm]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    · simp only [Expr.val, Op.eval, Nat.cast_one]
      rw [hag 1 (by decide), hm]; push_cast; ring
  · rintro e σ' - he ⟨h9, hag, hD'⟩
    have hb' : KBase σ' N := KBase.agree hb hag (by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
    refine Ends.mono (kLoop hok hW hp σ' mem0 B t e hb' (by rw [hag 1 (by decide), hm])
      (by rw [hag 2 (by decide), hR]) (by rw [hag 5 (by decide), hKK]) (by rw [hag 8 (by decide), ht])
      h9 hD' hK0 hG0 hS0 htR (by omega)) le_rfl ?_
    rintro σ'' ⟨hag'', hD''⟩
    refine ⟨by rw [hag'' 9 (by decide), h9], ?_⟩
    simp only [I]
    refine ⟨by simp, Agree.setv _ (by simp) (Agree.trans hag hag'' (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega)), ?_⟩
    simpa only [State.setv_mem] using hD''
  · simp only [Expr.cost, forOv]; unfold cEL; norm_num
  · rintro σ' ⟨-, hag, hD'⟩
    exact ⟨hag, hD'⟩
theorem dp_spec {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp : P[52]? = some pushBody) (σ : State) (mem0 : ℕ → ℤ)
    (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (hD : DPMem N mem0 σ.mem (RSet K R N 0))
    (hK0 : KArrIs mem0 N (KKIND2 N) K)
    (hG0 : ∀ t v (hv : v < m), t < R → mem0 (gcell N t v) = Gval K N t ⟨v, hv⟩)
    (hS0 : ∀ t, t < R → mem0 (KSS N + t + 1) = S0 K t) :
    Ends lim P d dpB σ (cDP N) (fun σ' =>
      Agree σ σ' [8, 9, 10, 12] ∧ DPMem N mem0 σ'.mem (RSet K R N R)) := by
  have hw := okw hok
  have hRN : R ≤ N + 3 := hW.2.1
  have hS := (space_big N).1
  have hnw : ((R : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h2 : (R : ℤ) ≤ N + 3 := by exact_mod_cast hRN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    linarith
  let I : ℕ → State → Prop := fun t σ' => σ'.loc 8 = t ∧ Agree σ σ' [8, 9, 10, 12] ∧
    DPMem N mem0 σ'.mem (RSet K R N t)
  rw [dpB_eq]
  refine forGL' (I := I) 0 R (cEL N) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · exact ⟨by simp, Agree.setv _ (by simp) (Agree.refl _ _), by simpa using hD⟩
  · rintro j σ' - - ⟨h8, hag, -⟩
    refine ⟨h8, trivial, ?_⟩
    simp only [Expr.val]; rw [hag 2 (by decide), hR]
  · rintro t σ' - ht ⟨h8, hag, hD'⟩
    have hb' : KBase σ' N := KBase.agree hb hag (by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
    refine Ends.mono (eLoop hok hW hp σ' mem0 _ t hb' (by rw [hag 1 (by decide), hm])
      (by rw [hag 2 (by decide), hR]) (by rw [hag 5 (by decide), hKK]) h8 hD' hK0
      (fun v hv => hG0 t v hv ht) (hS0 t ht) ht) le_rfl ?_
    rintro σ'' ⟨hag'', hD''⟩
    refine ⟨by rw [hag'' 8 (by decide), h8], ?_⟩
    simp only [I]
    refine ⟨by simp, Agree.setv _ (by simp) (Agree.trans hag hag'' (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega)), ?_⟩
    simp only [State.setv_mem]
    exact DPMem_congr hD'' (fun a => rset_succ K R N hW (by omega) t (by omega) a)
  · simp only [Expr.cost, forOv]; unfold cDP; norm_num
    generalize cEL N = C; generalize 4 * N + 8 = L; ring_nf; omega
  · rintro σ' ⟨-, hag, hD'⟩
    exact ⟨hag, hD'⟩
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
section
variable {m : ℕ} (K : Kernel (Fin m) ℤ) (R N : ℕ)
def AccSet (Q : ℕ → ℕ → Prop) : Prop :=
  ∃ e0 k0 : ℕ, Q e0 k0 ∧ e0 ≤ m ∧ k0 ≤ KK K ∧ RSet K R N R (kcell N (R - 1) e0 k0) ∧
    AccOK K (R - 1) e0 k0
theorem accSet_step (e k : ℕ) (he : e ≤ m) (hk : k ≤ KK K) :
    (AccSet K R N (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < k)) ∨
      (RSet K R N R (kcell N (R - 1) e k) ∧ AccOK K (R - 1) e k)) ↔
      AccSet K R N (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < k + 1)) := by
  unfold AccSet
  constructor
  · rintro (⟨e0, k0, h1, h2, h3, h4, h5⟩ | ⟨h4, h5⟩)
    · exact ⟨e0, k0, by omega, h2, h3, h4, h5⟩
    · exact ⟨e, k, by omega, he, hk, h4, h5⟩
  · rintro ⟨e0, k0, h1, h2, h3, h4, h5⟩
    by_cases hh : e0 = e ∧ k0 = k
    · obtain ⟨rfl, rfl⟩ := hh; exact Or.inr ⟨h4, h5⟩
    · exact Or.inl ⟨e0, k0, by omega, h2, h3, h4, h5⟩
theorem accSet_iff (Q Q' : ℕ → ℕ → Prop) (h : ∀ e0 k0, e0 ≤ m → k0 ≤ KK K → (Q e0 k0 ↔ Q' e0 k0)) :
    AccSet K R N Q ↔ AccSet K R N Q' := by
  unfold AccSet
  constructor
  · rintro ⟨e0, k0, h1, h2, h3, h4, h5⟩; exact ⟨e0, k0, (h e0 k0 h2 h3).1 h1, h2, h3, h4, h5⟩
  · rintro ⟨e0, k0, h1, h2, h3, h4, h5⟩; exact ⟨e0, k0, (h e0 k0 h2 h3).2 h1, h2, h3, h4, h5⟩
theorem rset_cell' (hW : KWf N K R) (hR : 1 ≤ R) (T t e k : ℕ) (htT : t ≤ T) (htN : t < N + 4)
    (he : e ≤ m) (hk : k ≤ KK K) :
    RSet K R N T (kcell N t e k) ↔ KReach K R ⟨(t : ℤ), eOpt e, k⟩ := by
  have hmK := hW.1
  have hKKm := KK_le K
  have hKW := KW_eq N
  have hm : m ≤ 3 * N + 3 := hmK
  rw [← RchT_iff K R hW hR T t e k htT he]
  constructor
  · rintro ⟨t', e', k', -, h2, h3, h4, h5⟩
    obtain ⟨rfl, rfl, rfl⟩ := kcell_inj N t e k t' e' k' (by omega) (by omega) (by omega) (by omega) h4
    exact h5
  · intro h; exact ⟨t, e, k, htN, he, hk, rfl, h⟩
theorem accSet_final (hW : KWf N K R) (hR : 1 ≤ R) :
    AccSet K R N (fun e0 _ => e0 < m + 1) ↔ KAccept K R := by
  have hRN := hW.2.1
  have hc : (((R - 1 : ℕ)) : ℤ) = (R : ℤ) - 1 := by omega
  rw [KAccept_iff]
  unfold AccSet AccOK
  constructor
  · rintro ⟨e0, k0, -, h2, h3, h4, h5⟩
    rw [rset_cell' K R N hW hR R (R - 1) e0 k0 (by omega) (by omega) h2 h3, hc] at h4
    rw [hc] at h5
    exact ⟨eOpt e0, k0, h3, h4, h5⟩
  · rintro ⟨e, k0, h3, h4, h5⟩
    refine ⟨encE e, k0, by have := encE_le e; omega, encE_le e, h3, ?_, ?_⟩
    · rw [rset_cell' K R N hW hR R (R - 1) _ k0 (by omega) (by omega) (encE_le e) h3, hc, eOpt_encE]
      exact h4
    · rw [hc, eOpt_encE]; exact h5
end
theorem kss_lt_krs (N i : ℕ) (hi : i ≤ N + 4) : KSS N + i < KRS N := by
  have h1 : KRS N = KMS N + KW N + (N + 4) * KW N := rfl
  have h2 := KW_eq N
  unfold KSS; omega
def cAB (N : ℕ) : ℕ := 100 + cAcc N
def cAK (N : ℕ) : ℕ := 20 + (4 * N + 8) * (10 + cAB N)
def cAE (N : ℕ) : ℕ := 20 + (4 * N + 8) * (10 + cAK N)
def accB : Stmt :=
  .call 53 [Light.v 0, Light.v 1, Light.v 2, Light.v 2 -' Light.k 1, Light.v 9, Light.v 10, Light.v 5] 12 ;;
  .set 14 (M (Light.v 37 +' (Light.v 2 -' Light.k 1) *' Light.v 38 +' Light.v 9 *' Light.v 36 +' Light.v 10)) ;;
  .set 15 (Light.v 14 *' Light.v 12) ;;
  .set 11 (Light.v 11 +' Light.v 15 -' Light.v 11 *' Light.v 15)
theorem acB_eq : acB = forL 9 (Light.k 0) (Light.v 1 +' Light.k 1)
    (forL 10 (Light.k 0) (Light.v 5 +' Light.k 1) accB) := rfl
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem accB_spec {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp : P[53]? = some accBody) (σ : State) (mem0 : ℕ → ℤ) (Q : ℕ → ℕ → Prop) (e k : ℕ)
    (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (he : σ.loc 9 = e) (hk : σ.loc 10 = k)
    (h11 : σ.loc 11 = if AccSet K R N Q then 1 else 0)
    (hD : DPMem N mem0 σ.mem (RSet K R N R)) (hK0 : KArrIs mem0 N (KKIND2 N) K)
    (hS0 : mem0 (KSS N + (R - 1) + 1) = S0 K ((R - 1 : ℕ) : ℤ)) (hR1 : 1 ≤ R)
    (hem : e ≤ m) (hkK : k ≤ KK K) :
    Ends lim P d accB σ (cAB N) (fun σ' => σ'.mem = σ.mem ∧ Agree σ σ' [11, 12, 14, 15] ∧
      σ'.loc 11 = if (AccSet K R N Q ∨ (RSet K R N R (kcell N (R - 1) e k) ∧ AccOK K (R - 1) e k))
        then 1 else 0) := by
  have hw := okw hok
  have hsp := hok.space
  have hdep := hok.depth
  obtain ⟨hmK, hRN, hr, hc⟩ := hW
  have hW : KWf N K R := ⟨hmK, hRN, hr, hc⟩
  have hmN : m ≤ 3 * N + 3 := hmK
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb
  have hKKm := KK_le K
  have hcr := kcell_range N (R - 1) e k (by omega) (by rw [KW_eq]; omega) (by rw [KW_eq]; omega)
  have hS := (space_big N).1
  have hsp2 := (space_big N).2.1
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hsp' : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have FS : (((KRS N + (N + 4) * KWW N : ℕ)) : ℤ) ≤ SPACE N := by exact_mod_cast hsp2
  push_cast at FS
  have hRc : (R : ℤ) - 1 = ((R - 1 : ℕ) : ℤ) := by omega
  have FT1 : (0 : ℤ) ≤ ((R - 1 : ℕ) : ℤ) * ((KWW N : ℕ) : ℤ) := by positivity
  have FT2 : ((R - 1 : ℕ) : ℤ) * ((KWW N : ℕ) : ℤ) ≤ ((N : ℤ) + 4) * ((KWW N : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have FE1 : (0 : ℤ) ≤ (e : ℤ) * ((KW N : ℕ) : ℤ) := by positivity
  have FE2 : (e : ℤ) * ((KW N : ℕ) : ℤ) ≤ ((KWW N : ℕ) : ℤ) := by
    have : e * KW N ≤ KWW N := Nat.mul_le_mul_right _ (by rw [KW_eq]; omega)
    exact_mod_cast this
  have FWW : (0 : ℤ) ≤ ((N : ℤ) + 4) * ((KWW N : ℕ) : ℤ) - ((KWW N : ℕ) : ℤ) := by
    have : (0 : ℤ) ≤ ((N : ℤ) + 3) * ((KWW N : ℕ) : ℤ) := by positivity
    linarith
  have FK0 : (0 : ℤ) ≤ ((KRS N : ℕ) : ℤ) := by positivity
  have hcell : ((KRS N : ℕ) : ℤ) + ((R - 1 : ℕ) : ℤ) * ((KWW N : ℕ) : ℤ) + (e : ℤ) * ((KW N : ℕ) : ℤ) +
      (k : ℤ) = ((kcell N (R - 1) e k : ℕ) : ℤ) := by unfold kcell; push_cast; ring
  have FC1' : ((KRS N : ℕ) : ℤ) ≤ ((kcell N (R - 1) e k : ℕ) : ℤ) := by exact_mod_cast hcr.1
  have FC2' : ((kcell N (R - 1) e k : ℕ) : ℤ) < ((KRS N : ℕ) : ℤ) + ((N : ℤ) + 4) * ((KWW N : ℕ) : ℤ) := by
    have := hcr.2; zify at this; push_cast at this; exact this
  have hval := hD.2 _ hcr.1 hcr.2
  have hKA : KArrIs σ.mem N (KKIND2 N) K :=
    karr_low hK0 hmK (fun a ha => hD.1 a (Or.inl (by
      have : KRS N = KMS N + KW N + (N + 4) * KW N := rfl
      omega)))
  have hS0' : σ.mem (KSS N + (R - 1) + 1) = S0 K ((R - 1 : ℕ) : ℤ) := by
    rw [hD.1 (KSS N + (R - 1) + 1) (Or.inl (by have := kss_lt_krs N (R - 1 + 1) (by omega); omega))]
    exact hS0
  unfold accB
  refine Ends.callB (T₁ := cAcc N) (fun x hx => ?_) hp (by omega) (by simp; unfold cAB; omega)
    (Ends.mono (acc_spec (d := d + 1) ⟨hok.word, hok.space, by omega⟩ (h0 := 0) hW _ (R - 1) e k
      (by simp [hb0]) (by simp [hm]) (by simp [hR]; omega) (by simp [he]) (by simp [hk]) (by simp [hKK])
      hKA hS0' (by omega) hem hkK) le_rfl ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hR] <;>
      (rw [abs_le]; constructor <;> omega)
  rintro σ' ⟨h0', hm'⟩
  refine wpL (by simp only [scost, Expr.cost, List.map, List.sum_cons, List.sum_nil]; unfold cAB; omega) ?_
  simp only [wp, Expr.Safe, Expr.val, Op.eval, State.setv_loc, State.setv_mem, Function.update_apply,
    Nat.reduceEqDiff, ↓reduceIte, hm', hb37, hb38, hb36, hR, he, hk, h11, h0', Nat.cast_one, hRc, hcell,
    Int.toNat_natCast, hval, b01_mul, b01_or', Limits.Addr]
  and_intros
  all_goals first
    | exact True.intro
    | (rw [abs_le]; constructor <;> omega)
    | (rw [abs_le]; constructor <;> split_ifs <;> omega)
    | omega
    | (rw [abs_le]; constructor <;> linarith only [FT1, FT2, FS, FK0, hw, hN0, hSz, FWW])
    | (rw [abs_le]; constructor <;> linarith only [FT1, FT2, FE1, FE2, FS, FK0, hw, hN0, hSz, FWW])
    | (rw [abs_le]; constructor <;> linarith only [FS, hw, hN0, hSz, FC1', FC2', FK0])
    | linarith only [FS, hsp', FC1', FC2', FK0]
    | skip
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  obtain ⟨i1, i2, i3, i4⟩ := hi
  simp only [State.setv_loc, Function.update_apply, i1, i2, i3, i4, ↓reduceIte]
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem acK {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp : P[53]? = some accBody) (σ : State) (mem0 : ℕ → ℤ) (e : ℕ)
    (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (he : σ.loc 9 = e) (h11 : σ.loc 11 = if AccSet K R N (fun e0 _ => e0 < e) then 1 else 0)
    (hD : DPMem N mem0 σ.mem (RSet K R N R)) (hK0 : KArrIs mem0 N (KKIND2 N) K)
    (hS0 : mem0 (KSS N + (R - 1) + 1) = S0 K ((R - 1 : ℕ) : ℤ)) (hR1 : 1 ≤ R) (hem : e ≤ m) :
    Ends lim P d (forL 10 (Light.k 0) (Light.v 5 +' Light.k 1) accB) σ (cAK N) (fun σ' =>
      σ'.mem = σ.mem ∧ Agree σ σ' [10, 11, 12, 14, 15] ∧
      σ'.loc 11 = if AccSet K R N (fun e0 _ => e0 < e + 1) then 1 else 0) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hKKm := KK_le K
  have hnw : ((KK K + 1 : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h1 : ((KK K + 1 : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast (by omega : KK K + 1 ≤ m + 1)
    have h2 : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    linarith
  let I : ℕ → State → Prop := fun k σ' => σ'.loc 10 = k ∧ σ'.mem = σ.mem ∧
    Agree σ σ' [10, 11, 12, 14, 15] ∧
    σ'.loc 11 = if AccSet K R N (fun e0 k0 => e0 < e ∨ (e0 = e ∧ k0 < k)) then 1 else 0
  refine forGL' (I := I) 0 (KK K + 1) (cAB N) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, by simp, Agree.setv _ (by simp) (Agree.refl _ _), ?_⟩
    simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h11]
    exact b01_congr _ _ (accSet_iff K R N _ _ (fun e0 k0 _ _ => by omega))
  · rintro j σ' - - ⟨h10, -, hag, -⟩
    refine ⟨h10, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval]
      rw [hag 5 (by decide), hKK]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    · simp only [Expr.val, Op.eval, Nat.cast_one]
      rw [hag 5 (by decide), hKK]; push_cast; ring
  · rintro k σ' - hk ⟨h10, hm', hag, h11'⟩
    have hb' : KBase σ' N := KBase.agree hb hag (by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
    refine Ends.mono (accB_spec hok hW hp σ' mem0 _ e k hb' (by rw [hag 1 (by decide), hm])
      (by rw [hag 2 (by decide), hR]) (by rw [hag 5 (by decide), hKK]) (by rw [hag 9 (by decide), he])
      h10 h11' (hm' ▸ hD) hK0 hS0 hR1 hem (by omega)) le_rfl ?_
    rintro σ'' ⟨hm'', hag'', h11''⟩
    refine ⟨by rw [hag'' 10 (by decide), h10], ?_⟩
    simp only [I]
    refine ⟨by simp, by simp only [State.setv_mem, hm'', hm'], Agree.setv _ (by simp)
      (Agree.trans hag hag'' (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega)), ?_⟩
    simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h11'']
    exact b01_congr _ _ (accSet_step K R N e k hem (by omega))
  · simp only [Expr.cost, forOv]; unfold cAK; norm_num
  · rintro σ' ⟨-, hm', hag, h11'⟩
    refine ⟨hm', hag, ?_⟩
    rw [h11']
    exact b01_congr _ _ (accSet_iff K R N _ _ (fun e0 k0 _ hk0 => by omega))
theorem acB_spec {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp : P[53]? = some accBody) (σ : State) (mem0 : ℕ → ℤ)
    (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (h11 : σ.loc 11 = 0)
    (hD : DPMem N mem0 σ.mem (RSet K R N R)) (hK0 : KArrIs mem0 N (KKIND2 N) K)
    (hS0 : mem0 (KSS N + (R - 1) + 1) = S0 K ((R - 1 : ℕ) : ℤ)) (hR1 : 1 ≤ R) :
    Ends lim P d acB σ (cAE N) (fun σ' =>
      σ'.mem = σ.mem ∧ Agree σ σ' [9, 10, 11, 12, 14, 15] ∧
      σ'.loc 11 = if KAccept K R then 1 else 0) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hnw : ((m + 1 : ℕ) : ℤ) + 1 ≤ lim.word := by
    have h2 : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
    have h3 : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
    have h4 : (0 : ℤ) ≤ N := by positivity
    push_cast; linarith
  let I : ℕ → State → Prop := fun e σ' => σ'.loc 9 = e ∧ σ'.mem = σ.mem ∧
    Agree σ σ' [9, 10, 11, 12, 14, 15] ∧
    σ'.loc 11 = if AccSet K R N (fun e0 _ => e0 < e) then 1 else 0
  rw [acB_eq]
  refine forGL' (I := I) 0 (m + 1) (cAK N) (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
    hnw ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, by simp, Agree.setv _ (by simp) (Agree.refl _ _), ?_⟩
    simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h11]
    rw [if_neg]; rintro ⟨e0, k0, h, -⟩; omega
  · rintro j σ' - - ⟨h9, -, hag, -⟩
    refine ⟨h9, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval]
      rw [hag 1 (by decide), hm]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    · simp only [Expr.val, Op.eval, Nat.cast_one]
      rw [hag 1 (by decide), hm]; push_cast; ring
  · rintro e σ' - he ⟨h9, hm', hag, h11'⟩
    have hb' : KBase σ' N := KBase.agree hb hag (by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
    refine Ends.mono (acK hok hW hp σ' mem0 e hb' (by rw [hag 1 (by decide), hm])
      (by rw [hag 2 (by decide), hR]) (by rw [hag 5 (by decide), hKK]) h9 h11' (hm' ▸ hD) hK0 hS0 hR1
      (by omega)) le_rfl ?_
    rintro σ'' ⟨hm'', hag'', h11''⟩
    refine ⟨by rw [hag'' 9 (by decide), h9], ?_⟩
    simp only [I]
    refine ⟨by simp, by simp only [State.setv_mem, hm'', hm'], Agree.setv _ (by simp)
      (Agree.trans hag hag'' (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega)), ?_⟩
    simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h11'']
  · simp only [Expr.cost, forOv]; unfold cAE; norm_num
  · rintro σ' ⟨-, hm', hag, h11'⟩
    refine ⟨hm', hag, ?_⟩
    rw [h11']
    exact b01_congr _ _ (accSet_final K R N hW hR1)
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
def cTail (N : ℕ) : ℕ := 100 + cDP N + cAE N
def cRun (N : ℕ) : ℕ := 100 + cS0 N + cG N + cClr N + cTail N
theorem rset_zero {m : ℕ} (K : Kernel (Fin m) ℤ) (R N a : ℕ) :
    RSet K R N 0 a ↔ (a = KRS N ∧ 0 ≤ S0 K (-1)) := by
  unfold RSet
  constructor
  · rintro ⟨t', e', k', -, -, -, rfl, h⟩
    obtain ⟨rfl, rfl, rfl, h0⟩ := (RchT_zero K R t' e' k').1 h
    exact ⟨by simp [kcell], h0⟩
  · rintro ⟨rfl, h0⟩
    exact ⟨0, 0, 0, by omega, Nat.zero_le _, Nat.zero_le _, by simp [kcell],
      (RchT_zero K R 0 0 0).2 ⟨rfl, rfl, rfl, h0⟩⟩
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem runTail {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp52 : P[52]? = some pushBody) (hp53 : P[53]? = some accBody)
    (σ : State) (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (h11 : σ.loc 11 = 0) (hK0 : KArrIs σ.mem N (KKIND2 N) K)
    (hG0 : ∀ t v (hv : v < m), t < R → σ.mem (gcell N t v) = Gval K N t ⟨v, hv⟩)
    (hS0 : ∀ i, i < R + 1 → σ.mem (KSS N + i) = S0 K ((i : ℤ) - 1))
    (hZ : ∀ a, KRS N ≤ a → a < KRS N + (N + 4) * KWW N → σ.mem a = 0) (hR1 : 1 ≤ R) :
    Ends lim P d (flagS 13 (Light.k 0 -' Light.k 1 <' M (Light.v 34)) ;; .store (Light.v 37) (Light.v 13) ;;
      dpB ;; acB) σ (cTail N) (fun σ' =>
      σ'.loc 11 = (if KAccept K R then 1 else 0) ∧
      (∀ a, (a < KRS N ∨ KRS N + (N + 4) * KWW N ≤ a) → σ'.mem a = σ.mem a) ∧
      Agree σ σ' [8, 9, 10, 11, 12, 13, 14, 15]) := by
  have hw := okw hok
  have hsp := hok.space
  have hRN := hW.2.1
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb'
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hSb := S0_bound K (-1)
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hsp2 := (space_big N).2.1
  have hl5 : KSS N = 52 * N + 40 := KMS_eq N
  have hs00 : σ.mem (KSS N) = S0 K (-1) := by simpa using hS0 0 (by omega)
  have hKRSs : KRS N + 1 ≤ lim.space := by
    have h2 : 1 ≤ (N + 4) * KWW N := Nat.one_le_iff_ne_zero.2 (by
      unfold KWW; rw [KW_eq]; positivity)
    have := hok.space
    omega
  have hKS : KSS N + 1 ≤ lim.space := by
    have := kss_lt_krs N 0 (by omega); omega
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hKSSz : ((KSS N : ℕ) : ℤ) + 1 ≤ (lim.space : ℤ) := by exact_mod_cast hKS
  have hKRSz : ((KRS N : ℕ) : ℤ) + 1 ≤ (lim.space : ℤ) := by exact_mod_cast hKRSs
  refine flagB hw1 ?_ (by simp only [Cond.cost, Expr.cost]; unfold cTail; omega) ?_
  · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, hb34, Limits.Addr]
    and_intros
    all_goals first
      | exact True.intro
      | (rw [abs_le]; constructor <;> omega)
      | omega
  have hbf : bfl (Light.k 0 -' Light.k 1 <' M (Light.v 34)) σ = if 0 ≤ S0 K (-1) then 1 else 0 := by
    simp only [bfl_lt, Expr.val, Op.eval, hb34, Int.toNat_natCast, hs00]
    exact b01_congr _ _ (by omega)
  rw [hbf]
  refine Ends.storeB trivial trivial ?_ (by simp only [Expr.cost, Cond.cost]; unfold cTail; omega) ?_
  · simp only [Expr.val, State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, hb37,
      Limits.Addr]
    constructor <;> omega
  simp only [Expr.val, State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, hb37,
    Int.toNat_natCast]
  set σ2 := (σ.setv 13 (if 0 ≤ S0 K (-1) then 1 else 0)).setm (KRS N) (if 0 ≤ S0 K (-1) then 1 else 0)
    with hσ2
  have hag2 : Agree σ σ2 [13] := Agree.setv (x := 13) _ (by simp) (Agree.refl _ _)
  have hm2 : ∀ a, σ2.mem a = if a = KRS N then (if 0 ≤ S0 K (-1) then 1 else 0) else σ.mem a := by
    intro a; simp only [hσ2, State.setm_mem, State.setv_mem, Function.update_apply]
  have hb2 : KBase σ2 N := KBase.agree hb hag2 (by simp)
  have hD : DPMem N σ.mem σ2.mem (RSet K R N 0) := by
    refine ⟨fun a ha => ?_, fun a h1 h2 => ?_⟩
    · rw [hm2, if_neg]; intro h; subst h
      have : 1 ≤ (N + 4) * KWW N := Nat.one_le_iff_ne_zero.2 (by unfold KWW; rw [KW_eq]; positivity)
      omega
    · rw [hm2]
      by_cases h : a = KRS N
      · subst h; rw [if_pos rfl]
        by_cases h0 : 0 ≤ S0 K (-1)
        · rw [if_pos h0, if_pos ((rset_zero K R N _).2 ⟨rfl, h0⟩)]
        · rw [if_neg h0, if_neg (fun hh => h0 ((rset_zero K R N _).1 hh).2)]
      · rw [if_neg h, if_neg (fun hh => h ((rset_zero K R N _).1 hh).1), hZ a h1 h2]
  have hS0' : ∀ t, t < R → σ.mem (KSS N + t + 1) = S0 K t := by
    intro t ht
    have := hS0 (t + 1) (by omega)
    rw [show KSS N + (t + 1) = KSS N + t + 1 by ring] at this
    rw [this]; congr 1; push_cast; ring
  refine Ends.seqB (T₁ := cDP N) (by simp only [Expr.cost, Cond.cost]; unfold cTail; omega)
    (Ends.mono (dp_spec hok hW hp52 σ2 σ.mem hb2 (by rw [hag2 1 (by decide), hm])
      (by rw [hag2 2 (by decide), hR]) (by rw [hag2 5 (by decide), hKK]) hD hK0 hG0 hS0') le_rfl ?_)
  rintro σ3 ⟨hag3, hD3⟩
  have hb3 : KBase σ3 N := KBase.agree hb2 hag3 (by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
  refine Ends.mono (acB_spec hok hW hp53 σ3 σ.mem hb3 (by rw [hag3 1 (by decide), hag2 1 (by decide), hm])
    (by rw [hag3 2 (by decide), hag2 2 (by decide), hR]) (by rw [hag3 5 (by decide), hag2 5 (by decide), hKK])
    (by rw [hag3 11 (by decide), hag2 11 (by decide), h11]) hD3 hK0 (hS0' (R - 1) (by omega)) hR1)
    (by simp only [Expr.cost, Cond.cost]; unfold cTail; omega) ?_
  rintro σ4 ⟨hm4, hag4, h11'⟩
  refine ⟨h11', fun a ha => by rw [hm4]; exact hD3.1 a ha, ?_⟩
  have A1 : Agree σ σ2 [8, 9, 10, 11, 12, 13, 14, 15] := Agree.mono hag2 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega)
  refine Agree.trans (Agree.trans A1 hag3 ?_) hag4 ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega
theorem runB_spec {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp50 : P[50]? = some s0Body) (hp51 : P[51]? = some gBody) (hp52 : P[52]? = some pushBody)
    (hp53 : P[53]? = some accBody) (hp54 : P[54]? = some clrBody)
    (σ : State) (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (hKK : σ.loc 5 = KK K)
    (h11 : σ.loc 11 = 0) (hK : KArrIs σ.mem N (KKIND2 N) K) (hR1 : 1 ≤ R) :
    Ends lim P d runB σ (cRun N) (fun σ' =>
      σ'.loc 11 = (if KAccept K R then 1 else 0) ∧
      (∀ a, (a < KSS N ∨ KRS N + (N + 4) * KWW N ≤ a) → σ'.mem a = σ.mem a) ∧
      Agree σ σ' [8, 9, 10, 11, 12, 13, 14, 15]) := by
  have hdep := hok.depth
  have hmK := hW.1
  have hRN := hW.2.1
  have hb' := hb
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, hb35, hb36, hb37, hb38⟩ := hb'
  have hKRS : KRS N = KMS N + KW N + (N + 4) * KW N := rfl
  have hKGS : KGS N = KMS N + KW N := rfl
  have hKW := KW_eq N
  have hKSS : KSS N = KMS N := rfl
  unfold runB
  refine Ends.callB (T₁ := cS0 N) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> trivial)
    hp50 (by omega) (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; unfold cRun; omega)
    (Ends.mono (s0_spec (d := d + 1) hok hW _ hK (by simp [hb0]) (by simp [hm]) (by simp [hR])) le_rfl ?_)
  rintro σa ⟨hfa, hsa⟩
  have hKa : KArrIs σa.mem N (KKIND2 N) K := karr_low hK hmK (fun a ha => hfa a (Or.inl ha))
  refine Ends.callB (T₁ := cG N) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> trivial)
    hp51 (by omega) (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; unfold cRun; omega)
    (Ends.mono (g_spec (d := d + 1) hok hW _ hKa (by simp [Function.update_apply, hb0])
      (by simp [Function.update_apply, hm]) (by simp [Function.update_apply, hR]) hsa) le_rfl ?_)
  rintro σb ⟨hfb, hgb⟩
  refine Ends.callB (T₁ := cClr N) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl <;> trivial)
    hp54 (by omega) (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; unfold cRun; omega)
    (Ends.mono (clr_spec (d := d + 1) hok _ (by simp [Function.update_apply, hb0])) le_rfl ?_)
  intro σc hzc
  have hcb : ∀ a, (a < KRS N ∨ KRS N + (N + 4) * KWW N ≤ a) → σc.mem a = σb.mem a := by
    intro a ha; rw [hzc a, if_neg (by omega)]
  have hca : ∀ a, (a < KGS N ∨ KRS N + (N + 4) * KWW N ≤ a) → σc.mem a = σa.mem a := by
    intro a ha; rw [hcb a (by omega), hfb a (by omega)]
  have hc0 : ∀ a, (a < KSS N ∨ KRS N + (N + 4) * KWW N ≤ a) → σc.mem a = σ.mem a := by
    intro a ha
    have h2 : 1 ≤ (N + 4) * KW N := Nat.one_le_iff_ne_zero.2 (by rw [KW_eq]; positivity)
    have h3 : (N + 4) * KW N ≤ (N + 4) * KWW N := Nat.mul_le_mul_left _ (by
      unfold KWW; rw [KW_eq]; nlinarith)
    rw [hca a (by omega), hfa a (by omega)]
  set τ : State := ⟨Function.update (Function.update (Function.update σ.loc 12 (σa.loc 0)) 12 (σb.loc 0))
    12 (σc.loc 0), σc.mem⟩ with hτ
  have hagτ : Agree σ τ [12] := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    simp [hτ, Function.update_apply, hi]
  refine Ends.mono (runTail hok hW hp52 hp53 τ (KBase.agree hb hagτ (by simp))
    (by rw [hagτ 1 (by decide), hm]) (by rw [hagτ 2 (by decide), hR]) (by rw [hagτ 5 (by decide), hKK])
    (by rw [hagτ 11 (by decide), h11])
    (karr_low hK hmK (fun a ha => hc0 a (Or.inl ha)))
    (fun t v hv ht => by
      have hr := gcell_range N t v (by omega) (by have : m ≤ KM N := hmK; rw [hKW]; unfold KM at this; omega)
      show σc.mem _ = _
      rw [hcb _ (Or.inl hr.2)]; exact hgb t v hv ht)
    (fun i hi => by
      show σc.mem _ = _
      rw [hca _ (Or.inl (by rw [hKGS, ← hKSS]; omega))]; exact hsa i hi)
    (fun a h1 h2 => by show σc.mem a = 0; rw [hzc a, if_pos ⟨h1, h2⟩]) hR1)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; unfold cRun; omega) ?_
  rintro σ' ⟨h11', hfr, hag'⟩
  refine ⟨h11', fun a ha => ?_, Agree.trans (Agree.mono hagτ (by simp)) hag' (fun i hi => hi)⟩
  rw [hfr a (by
    have : KSS N < KRS N := kss_lt_krs N 0 (by omega)
    omega)]
  exact hc0 a ha
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
def cKKP (N : ℕ) : ℕ := 100 + (4 * N + 8) * 20 + cRun N
def kkPart : Stmt :=
  .set 5 (Light.k 0) ;;
  .while (Light.k 2 *' Light.v 5 +' Light.k 2 <' Light.v 3 -' Light.v 4 +' Light.k 1)
    (.set 5 (Light.v 5 +' Light.k 1)) ;;
  .ite (Light.k 2 *' Light.v 5 =' Light.v 3 -' Light.v 4) runB .skip
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem kkPart_spec {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp50 : P[50]? = some s0Body) (hp51 : P[51]? = some gBody) (hp52 : P[52]? = some pushBody)
    (hp53 : P[53]? = some accBody) (hp54 : P[54]? = some clrBody)
    (σ : State) (hb : KBase σ N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) (h3 : σ.loc 3 = nA K)
    (h4 : σ.loc 4 = nT K) (h11 : σ.loc 11 = 0) (hK : KArrIs σ.mem N (KKIND2 N) K)
    (hle : nT K ≤ nA K) (hpos : nA K + nT K ≠ 0) :
    Ends lim P d kkPart σ (cKKP N) (fun σ' =>
      σ'.loc 11 = (if (Even (nA K - nT K) ∧ KAccept K R) then 1 else 0) ∧
      (∀ a, (a < KSS N ∨ KRS N + (N + 4) * KWW N ≤ a) → σ'.mem a = σ.mem a)) := by
  have hw := okw hok
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hnA : nA K ≤ m := by
    unfold nA
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m := by simp
  have hnT : nT K ≤ m := by
    unfold nT
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m := by simp
  have hKK : KK K = (nA K - nT K) / 2 := rfl
  have hmz : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
  have hR1 : 1 ≤ R := by
    have : 0 < m := by omega
    have := hW.2.2.1 ⟨0, this⟩
    omega
  have hsub : ((nA K : ℕ) : ℤ) - ((nT K : ℕ) : ℤ) = ((nA K - nT K : ℕ) : ℤ) := by push_cast [hle]; ring
  unfold kkPart
  refine Ends.setB (by simp only [Expr.Safe]; push_cast; linarith) (by simp only [Expr.cost]; unfold cKKP; omega) ?_
  simp only [Expr.val, Nat.cast_zero]
  set σ1 := σ.setv 5 0 with hσ1
  let I : ℕ → State → Prop := fun i σ' => σ'.loc 5 = i ∧ Agree σ σ' [5] ∧ σ'.mem = σ.mem
  refine Ends.whileB (I := I) (KK K) 6 ⟨by simp [hσ1], Agree.setv _ (by simp) (Agree.refl _ _), by simp [hσ1]⟩
    (by
      simp only [Cond.cost, Expr.cost]; unfold cKKP
      have : KK K ≤ 4 * N + 8 := by omega
      have := Nat.mul_le_mul_right 20 this
      omega) ?_ ?_
  · rintro i σ' hi ⟨h5, hag, hm'⟩
    have g3 : σ'.loc 3 = nA K := by rw [hag 3 (by decide), h3]
    have g4 : σ'.loc 4 = nT K := by rw [hag 4 (by decide), h4]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, h5, g3, g4]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    · simp only [Cond.Holds, Expr.val, Op.eval, h5, g3, g4, hsub]; omega
    · refine Ends.setL (by
          simp only [Expr.Safe, Expr.val, Op.eval, h5]
          and_intros
          all_goals first
            | exact True.intro
            | (rw [abs_le]; constructor <;> omega)
            | omega) (by simp [Expr.cost]) ?_
      refine ⟨by simp [h5], Agree.setv _ (by simp) hag, by simp [hm']⟩
  · rintro σ' ⟨h5, hag, hm'⟩
    have g3 : σ'.loc 3 = nA K := by rw [hag 3 (by decide), h3]
    have g4 : σ'.loc 4 = nT K := by rw [hag 4 (by decide), h4]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, h5, g3, g4]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    · simp only [Cond.Holds, Expr.val, Op.eval, h5, g3, g4, hsub]; omega
    have hs3 : Cond.Safe lim σ' (Light.k 2 *' Light.v 5 =' Light.v 3 -' Light.v 4) := by
      simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, h5, g3, g4]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega
    have hc3 : Cond.Holds σ' (Light.k 2 *' Light.v 5 =' Light.v 3 -' Light.v 4) ↔ Even (nA K - nT K) := by
      simp only [Cond.Holds, Expr.val, Op.eval, h5, g3, g4, hsub, Nat.even_iff]
      omega
    refine Ends.mono (Ends.ite' hs3 (T := cRun N) ?_ ?_) (by
      simp only [Cond.cost, Expr.cost]; unfold cKKP
      have : KK K ≤ 4 * N + 8 := by omega
      have := Nat.mul_le_mul_right 20 this
      omega) (fun _ h => h)
    · intro hc
      have hb' : KBase σ' N := KBase.agree hb hag (by simp)
      refine Ends.mono (runB_spec hok hW hp50 hp51 hp52 hp53 hp54 σ' hb' (by rw [hag 1 (by decide), hm])
        (by rw [hag 2 (by decide), hR]) h5 (by rw [hag 11 (by decide), h11]) (hm' ▸ hK) hR1) le_rfl ?_
      rintro σ'' ⟨h11', hfr, -⟩
      refine ⟨by rw [h11']; exact b01_congr _ _ ⟨fun h => ⟨hc3.1 hc, h⟩, fun h => h.2⟩, fun a ha => ?_⟩
      rw [hfr a ha, hm']
    · intro hc
      refine Ends.skip' ⟨?_, fun a _ => hm' ▸ rfl⟩
      rw [hag 11 (by decide), h11, if_neg (fun h => hc (hc3.2 h.1))]
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
def cMain (N : ℕ) : ℕ := 200 + cCnt N + cKKP N
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem main_spec {N m R : ℕ} (hok : OkL lim N d 1) {K : Kernel (Fin m) ℤ} (hW : KWf N K R)
    (hp50 : P[50]? = some s0Body) (hp51 : P[51]? = some gBody) (hp52 : P[52]? = some pushBody)
    (hp53 : P[53]? = some accBody) (hp54 : P[54]? = some clrBody)
    (σ : State) (hN : σ.loc 0 = N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R)
    (hK : KArrIs σ.mem N (KKIND2 N) K) :
    Ends lim P d kmandBody σ (cMain N) (fun σ' =>
      (σ'.loc 0 = 0 ∨ σ'.loc 0 = 1) ∧ (σ'.loc 0 = 1 ↔ KMandOK K R) ∧ Frame σ.mem σ'.mem [RKM N]) := by
  have hw := okw hok
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have hmN : m ≤ 3 * N + 3 := hW.1
  have hS := (space_big N).1
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hmz : (m : ℤ) ≤ 3 * N + 3 := by exact_mod_cast hmN
  have hnA : nA K ≤ m := by
    unfold nA
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m := by simp
  have hnT : nT K ≤ m := by
    unfold nT
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = m := by simp
  have hend := KRS_end N
  unfold kmandBody
  refine preB hok hN (by unfold cMain; omega) ?_
  intro σ1 hm1 hl hb1
  refine Ends.setB (by simp only [Expr.Safe]; push_cast; linarith) (by simp only [Expr.cost]; unfold cMain; omega) ?_
  refine Ends.setB (by simp only [Expr.Safe]; push_cast; linarith) (by simp only [Expr.cost]; unfold cMain; omega) ?_
  simp only [Expr.val, Nat.cast_zero]
  set σ2 := (σ1.setv 3 0).setv 4 0 with hσ2
  have hag2 : Agree σ1 σ2 [3, 4] :=
    Agree.setv (x := 4) _ (by simp) (Agree.setv (x := 3) _ (by simp) (Agree.refl _ _))
  have hb2 : KBase σ2 N := KBase.agree hb1 hag2 (by simp)
  have hmem2 : σ2.mem = σ.mem := by simp [hσ2, hm1]
  refine Ends.seqB (T₁ := cCnt N) (by simp only [Expr.cost]; unfold cMain; omega)
    (Ends.mono (cnt_spec hok hW σ2 hb2 (by rw [hag2 1 (by decide), hl 1 (by omega), hm])
      (by simp [hσ2]) (by simp [hσ2]) (hmem2 ▸ hK)) le_rfl ?_)
  rintro σ3 ⟨c3, c4, cm, cag⟩
  have hag3 : Agree σ1 σ3 [3, 4, 5, 6, 7] := Agree.trans (Agree.mono hag2 (by simp)) cag (fun i hi => hi)
  have hb3 : KBase σ3 N := KBase.agree hb1 hag3 (by simp)
  have hmem3 : σ3.mem = σ.mem := by rw [cm, hmem2]
  refine Ends.setB (by simp only [Expr.Safe]; push_cast; linarith) (by simp only [Expr.cost]; unfold cMain; omega) ?_
  simp only [Expr.val, Nat.cast_zero]
  set σ4 := σ3.setv 11 0 with hσ4
  have hag4 : Agree σ1 σ4 [3, 4, 5, 6, 7, 11] :=
    Agree.setv (x := 11) _ (by simp) (Agree.mono hag3 (by simp))
  have hb4 : KBase σ4 N := KBase.agree hb1 hag4 (by simp)
  have hmem4 : σ4.mem = σ.mem := by simp [hσ4, hmem3]
  have g3 : σ4.loc 3 = nA K := by simp [hσ4, c3]
  have g4 : σ4.loc 4 = nT K := by simp [hσ4, c4]
  have hfr : ∀ mem' : ℕ → ℤ, (∀ a, (a < KSS N ∨ KRS N + (N + 4) * KWW N ≤ a) → mem' a = σ.mem a) →
      Frame σ.mem mem' [RKM N] := by
    intro mem' h a ha
    have := ha (KMS N, KMSZ N) (by simp [RKM])
    simp only at this
    exact h a (by unfold KSS; omega)
  refine Ends.iteB (by
      simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, g3, g4]
      and_intros
      all_goals first
        | exact True.intro
        | (rw [abs_le]; constructor <;> omega)
        | omega) (by simp only [Cond.cost, Expr.cost]; unfold cMain; omega) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, g3, g4] at hc
    have hz : nA K = 0 ∧ nT K = 0 := by omega
    refine Ends.setB (by simp only [Expr.Safe]; push_cast; linarith)
      (by simp only [Expr.cost, Cond.cost]; unfold cMain; omega) ?_
    refine Ends.setL trivial (by simp only [Expr.cost, Cond.cost]; unfold cMain; omega) ?_
    simp only [Expr.val, State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff,
      ↓reduceIte, Nat.cast_one]
    refine ⟨Or.inr trivial, ⟨fun _ => Or.inl hz, fun _ => trivial⟩, hfr _ (fun a _ => by rw [hmem4])⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, g3, g4] at hc
    have hz : ¬ (nA K = 0 ∧ nT K = 0) := by omega
    refine Ends.iteB (by
        simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, g3, g4]
        and_intros
        all_goals first
          | exact True.intro
          | (rw [abs_le]; constructor <;> omega)
          | omega) (by simp only [Cond.cost, Expr.cost]; unfold cMain; omega) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, g3, g4] at hc2
      have hle : nT K ≤ nA K := by omega
      refine Ends.seqB (T₁ := cKKP N) (by simp only [Cond.cost, Expr.cost]; unfold cMain; omega)
        (Ends.mono (kkPart_spec hok hW hp50 hp51 hp52 hp53 hp54 σ4 hb4
          (by rw [hag4 1 (by decide), hl 1 (by omega), hm]) (by rw [hag4 2 (by decide), hl 2 (by omega), hR])
          g3 g4 (by simp [hσ4]) (hmem4 ▸ hK) hle (by omega)) le_rfl ?_)
      rintro σ5 ⟨h11, hfr5⟩
      refine Ends.setL trivial (by simp only [Expr.cost, Cond.cost]; unfold cMain; omega) ?_
      simp only [Expr.val, State.setv_loc, State.setv_mem, Function.update_apply, ↓reduceIte, h11]
      refine ⟨by split_ifs <;> simp, ?_, hfr _ (fun a ha => by rw [hfr5 a ha, hmem4])⟩
      unfold KMandOK
      split_ifs with h
      · exact ⟨fun _ => Or.inr ⟨hle, h.1, h.2⟩, fun _ => rfl⟩
      · refine ⟨fun h' => absurd h' (by norm_num), ?_⟩
        rintro (h' | ⟨-, h1, h2⟩)
        · exact absurd h' hz
        · exact absurd ⟨h1, h2⟩ h
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, g3, g4] at hc2
      refine Ends.skipB (Ends.setL trivial (by simp only [Expr.cost, Cond.cost]; unfold cMain; omega) ?_)
      simp only [Expr.val, State.setv_loc, State.setv_mem, Function.update_apply, ↓reduceIte, hσ4,
        Nat.reduceEqDiff]
      refine ⟨Or.inl trivial, ⟨fun h => absurd h (by norm_num), ?_⟩, hfr _ (fun a _ => by rw [hmem3])⟩
      rintro (h' | ⟨h1, -⟩)
      · exact absurd h' hz
      · omega
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem pstep (L a b C x k : ℕ) (hL : 1 ≤ L) (hx : x ≤ C * L ^ k) :
    a + L * (b + x) ≤ (a + b + C) * L ^ (k + 1) := by
  have h1 : 1 ≤ L ^ (k + 1) := Nat.one_le_pow _ _ hL
  have h2 : L ≤ L ^ (k + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (k + 1) := Nat.pow_le_pow_right hL (by omega)
  have h3 : L * x ≤ C * L ^ (k + 1) := by
    calc L * x ≤ L * (C * L ^ k) := Nat.mul_le_mul_left _ hx
      _ = C * L ^ (k + 1) := by ring
  have h4 : a ≤ a * L ^ (k + 1) := Nat.le_mul_of_pos_right _ h1
  have h5 : L * b ≤ b * L ^ (k + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h2
  nlinarith
theorem pmono (L C k j : ℕ) (hL : 1 ≤ L) (hkj : k ≤ j) : C * L ^ k ≤ C * L ^ j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hkj)
section
variable (N : ℕ)
local notation "LL" => (4 * N + 8)
theorem powge (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) : 1 ≤ L ^ k ∧ L ≤ L ^ k :=
  ⟨Nat.one_le_pow _ _ hL, by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ k := Nat.pow_le_pow_right hL hk⟩
theorem b_cJJ : cJJ N ≤ 500 * LL ^ 1 := by unfold cJJ; rw [pow_one]; omega
theorem b_cJU : cJU N ≤ 1530 * LL ^ 2 := by
  have h := pstep LL 0 30 500 (cJJ N) 1 (by omega) (b_cJJ N)
  simp only [Nat.reduceAdd, zero_add] at h
  have p := powge LL 2 (by omega) (by omega)
  unfold cJU; omega
theorem b_cPush : cPush N ≤ 3540 * LL ^ 3 := by
  have h := pstep LL 0 10 1530 (cJU N) 2 (by omega) (b_cJU N)
  simp only [Nat.reduceAdd, zero_add] at h
  have p := powge LL 3 (by omega) (by omega)
  unfold cPush; omega
theorem b_cStep : cStep N ≤ 3640 * LL ^ 3 := by
  have := b_cPush N
  have p := powge LL 3 (by omega) (by omega)
  unfold cStep; omega
theorem b_cKL : cKL N ≤ 3670 * LL ^ 4 := by
  have h := pstep LL 20 10 3640 (cStep N) 3 (by omega) (b_cStep N)
  simp only [Nat.reduceAdd] at h
  unfold cKL; omega
theorem b_cEL : cEL N ≤ 3700 * LL ^ 5 := by
  have h := pstep LL 20 10 3670 (cKL N) 4 (by omega) (b_cKL N)
  simp only [Nat.reduceAdd] at h
  unfold cEL; omega
theorem b_cDP : cDP N ≤ 3730 * LL ^ 6 := by
  have h := pstep LL 20 10 3700 (cEL N) 5 (by omega) (b_cEL N)
  simp only [Nat.reduceAdd] at h
  unfold cDP; omega
theorem b_cAB : cAB N ≤ 900 * LL ^ 1 := by unfold cAB cAcc; rw [pow_one]; omega
theorem b_cAK : cAK N ≤ 930 * LL ^ 2 := by
  have h := pstep LL 20 10 900 (cAB N) 1 (by omega) (b_cAB N)
  simp only [Nat.reduceAdd] at h
  unfold cAK; omega
theorem b_cAE : cAE N ≤ 960 * LL ^ 3 := by
  have h := pstep LL 20 10 930 (cAK N) 2 (by omega) (b_cAK N)
  simp only [Nat.reduceAdd] at h
  unfold cAE; omega
theorem b_cTail : cTail N ≤ 4790 * LL ^ 6 := by
  have h1 := b_cDP N
  have h2 := b_cAE N
  have h3 := pmono LL 960 3 6 (by omega) (by omega)
  have p := powge LL 6 (by omega) (by omega)
  unfold cTail; omega
theorem b_cS0 : cS0 N ≤ 500 * LL ^ 2 := by
  have h := pstep LL 0 100 200 (LL * 200) 1 (by omega) (by rw [pow_one]; omega)
  simp only [Nat.reduceAdd, zero_add] at h
  have p := powge LL 2 (by omega) (by omega)
  unfold cS0; omega
theorem b_cGV : cGV N ≤ 1400 * LL ^ 2 := by
  have h := pstep LL 0 300 100 (LL * 100) 1 (by omega) (by rw [pow_one]; omega)
  simp only [Nat.reduceAdd, zero_add] at h
  have p := powge LL 2 (by omega) (by omega)
  unfold cGV; omega
theorem b_cG : cG N ≤ 1560 * LL ^ 4 := by
  have e1 : LL * (20 + cGV N) = LL * 20 + LL * cGV N := by ring
  have e2 : LL * cGV N ≤ 1400 * LL ^ 3 := by
    calc LL * cGV N ≤ LL * (1400 * LL ^ 2) := Nat.mul_le_mul_left _ (b_cGV N)
      _ = 1400 * LL ^ 3 := by ring
  have p3 := powge LL 3 (by omega) (by omega)
  have h' := pstep LL 0 40 1420 (LL * (20 + cGV N)) 3 (by omega) (by omega)
  simp only [Nat.reduceAdd, zero_add] at h'
  have p := powge LL 4 (by omega) (by omega)
  unfold cG; omega
theorem b_cClr : cClr N ≤ 120 * LL ^ 3 := by
  have p := powge LL 3 (by omega) (by omega)
  unfold cClr; omega
theorem b_cMain : cMain N ≤ 8192 * LL ^ 6 := by
  have a1 := b_cTail N
  have a2 := b_cS0 N
  have a3 := b_cG N
  have a4 := b_cClr N
  have m2 := pmono LL 500 2 6 (by omega) (by omega)
  have m3 := pmono LL 1560 4 6 (by omega) (by omega)
  have m4 := pmono LL 120 3 6 (by omega) (by omega)
  have p := powge LL 6 (by omega) (by omega)
  unfold cMain cKKP cRun cCnt
  omega
theorem cMain_le : cMain N ≤ TKM N := by
  have h := b_cMain N
  have h2 : 4 * N + 8 ≤ 8 * (N + 1) := by omega
  have h3 : (4 * N + 8) ^ 6 ≤ (8 * (N + 1)) ^ 6 := Nat.pow_le_pow_left h2 6
  have h4 : (8 * (N + 1)) ^ 6 = 2 ^ 18 * (N + 1) ^ 6 := by ring
  unfold TKM
  have h5 : 8192 * (4 * N + 8) ^ 6 ≤ 8192 * (2 ^ 18 * (N + 1) ^ 6) := by
    rw [← h4]; exact Nat.mul_le_mul_left _ h3
  have h6 : 8192 * (2 ^ 18 * (N + 1) ^ 6) ≤ 2 ^ 40 * (N + 1) ^ 6 := by
    have : (1 : ℕ) ≤ (N + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  omega
end
end WSR.KMP
namespace WSR
open Light
theorem specKmand_ok (P : Program) (hb : ∀ p ∈ progKmand, P[p.1]? = some p.2) : SpecKmand P := by
  have h6 := hb (6, KMP.kmandBody) (by simp [progKmand, KMP.progKmand])
  have h50 := hb (50, KMP.s0Body) (by simp [progKmand, KMP.progKmand])
  have h51 := hb (51, KMP.gBody) (by simp [progKmand, KMP.progKmand])
  have h52 := hb (52, KMP.pushBody) (by simp [progKmand, KMP.progKmand])
  have h53 := hb (53, KMP.accBody) (by simp [progKmand, KMP.progKmand])
  have h54 := hb (54, KMP.clrBody) (by simp [progKmand, KMP.progKmand])
  refine ⟨KMP.kmandBody, h6, ?_⟩
  intro lim d N m R K mem hok hW hK
  exact Ends.mono (KMP.main_spec hok hW h50 h51 h52 h53 h54 _ (by simp) (by simp) (by simp) hK)
    (KMP.cMain_le N) (fun _ h => h)
end WSR


