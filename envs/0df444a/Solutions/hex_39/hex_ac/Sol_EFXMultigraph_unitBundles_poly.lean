-- Prove2me | solution 1 for EFXMultigraph.unitBundles_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:53:19.173503+00:00
-- url     : https://prove2.me/submissions/4ea6917a-7ec2-46cc-b53a-9ad3ba0d0c11

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_1c.hex_99.Thm_EFXMultigraph_corollary_A_7
import Theorems.hex_72.hex_b1.Thm_EFXMultigraph_corollary_A_11

set_option autoImplicit false

open Classical

namespace EFXMultigraph.UB

open EFXMultigraph

section Generic

variable {G : Type*} [DecidableEq G]

lemma modPRStep_congr {u v : Finset G → ℝ} {P P' : Finset G × Finset G}
    (h1 : u P.1 = v P.1) (h2 : u P.2 = v P.2) (h3 : ∀ x, u (P.1.erase x) = v (P.1.erase x))
    (h4 : ∀ x, u (P.2.erase x) = v (P.2.erase x)) : ModPRStep u P P' ↔ ModPRStep v P P' := by
  simp only [ModPRStep, h1, h2, h3, h4]

lemma modPR_progress {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (P : Finset G × Finset G)
    (h : ¬ ModPRTerminal v P) : ∃ P', ModPRStep v P P' := by
  simp only [ModPRTerminal, EFXFeasiblePair, StronglyEnviesBundle, not_and_or, not_not] at h
  rcases le_total (v P.1) (v P.2) with hle | hle
  · rcases h with ⟨g, hg, hlt⟩ | ⟨g, hg, hlt⟩
    · obtain ⟨g', hg', hmax⟩ := Finset.exists_max_image P.2 (fun x => v (P.2.erase x)) ⟨g, hg⟩
      exact ⟨_, Or.inl ⟨hle, g', hg', hmax, lt_of_lt_of_le hlt (hmax g hg), rfl⟩⟩
    · exfalso
      have := hmono _ _ (Finset.erase_subset g P.1)
      linarith
  · rcases h with ⟨g, hg, hlt⟩ | ⟨g, hg, hlt⟩
    · exfalso
      have := hmono _ _ (Finset.erase_subset g P.2)
      linarith
    · obtain ⟨g', hg', hmax⟩ := Finset.exists_max_image P.1 (fun x => v (P.1.erase x)) ⟨g, hg⟩
      exact ⟨_, Or.inr ⟨hle, g', hg', hmax, lt_of_lt_of_le hlt (hmax g hg), rfl⟩⟩

lemma modPRStep_part {v : Finset G → ℝ} {P P' : Finset G × Finset G} {E : Finset G}
    (h : ModPRStep v P P') (hd : Disjoint P.1 P.2) (hu : P.1 ∪ P.2 = E) :
    Disjoint P'.1 P'.2 ∧ P'.1 ∪ P'.2 = E := by
  rcases h with ⟨-, g, hg, -, -, rfl⟩ | ⟨-, g, hg, -, -, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_erase] at hx hx'
      rcases hx with rfl | hx
      · exact hx'.1 rfl
      · exact Finset.disjoint_left.1 hd hx hx'.2
    · rw [← hu]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = g
      · subst hx; tauto
      · tauto
  · refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_erase] at hx hx'
      rcases hx' with rfl | hx'
      · exact hx.1 rfl
      · exact Finset.disjoint_left.1 hd hx.2 hx'
    · rw [← hu]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = g
      · subst hx; tauto
      · tauto

end Generic

lemma loop_queries_le {n m : ℕ} {β : Type} (v : Fin n → Finset (Fin m) → ℝ)
    (step : β → OracleProg n m (Option β)) (c : ℕ) (hc : ∀ s, (step s).queries v ≤ c) :
    ∀ k s, (OracleProg.loop step k s).queries v ≤ k * c
  | 0, s => by simp [OracleProg.loop]
  | k + 1, s => by
    simp only [OracleProg.loop, OracleProg.queries_bind]
    have h1 := hc s
    have h2 : ∀ s', (OracleProg.loop step k s').queries v ≤ k * c := loop_queries_le v step c hc k
    cases (step s).eval v with
    | none => simp only [OracleProg.queries_ret]; nlinarith
    | some s' => simp only; have := h2 s'; nlinarith

/-! ## The modified PR algorithm as a program -/

variable {n m : ℕ}

def prL (a : Fin n) (P : Finset (Fin m) × Finset (Fin m)) : List (Fin n × Finset (Fin m)) :=
  [(a, P.1), (a, P.2)] ++ ((List.finRange m).map (fun x => (a, P.1.erase x)) ++
    (List.finRange m).map (fun x => (a, P.2.erase x)))

noncomputable def prStep (a : Fin n) (s : (Finset (Fin m) × Finset (Fin m)) × ℕ) :
    OracleProg n m (Option ((Finset (Fin m) × Finset (Fin m)) × ℕ)) :=
  OracleProg.bind (OracleProg.ask (prL a s.1)) (fun w =>
    if h : ∃ P', ModPRStep (w a) s.1 P' then OracleProg.ret (some (Classical.choose h, s.2 + 1))
    else OracleProg.ret none)

noncomputable def prProg (F : ℕ) (a : Fin n) (P0 : Finset (Fin m) × Finset (Fin m)) :
    OracleProg n m (Finset (Fin m) × Finset (Fin m)) :=
  OracleProg.bind (OracleProg.loop (prStep a) F (P0, 0)) (fun s => OracleProg.ret s.1)

lemma restrict_prL (v : Fin n → Finset (Fin m) → ℝ) (a : Fin n) (P : Finset (Fin m) × Finset (Fin m)) :
    OracleProg.restrictTo (prL a P) v a P.1 = v a P.1 ∧
    OracleProg.restrictTo (prL a P) v a P.2 = v a P.2 ∧
    (∀ x, OracleProg.restrictTo (prL a P) v a (P.1.erase x) = v a (P.1.erase x)) ∧
    (∀ x, OracleProg.restrictTo (prL a P) v a (P.2.erase x) = v a (P.2.erase x)) :=
  ⟨OracleProg.restrictTo_of_mem (by simp [prL]), OracleProg.restrictTo_of_mem (by simp [prL]),
    fun x => OracleProg.restrictTo_of_mem (by simp [prL]),
    fun x => OracleProg.restrictTo_of_mem (by simp [prL])⟩

lemma prStep_some (v : Fin n → Finset (Fin m) → ℝ) (a : Fin n)
    (s s' : (Finset (Fin m) × Finset (Fin m)) × ℕ) (h : (prStep a s).eval v = some s') :
    ModPRStep (v a) s.1 s'.1 ∧ s'.2 = s.2 + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := restrict_prL v a s.1
  simp only [prStep, OracleProg.eval_bind, OracleProg.eval_ask] at h
  split_ifs at h with hc
  · simp only [OracleProg.eval_ret, Option.some.injEq] at h
    subst h
    exact ⟨(modPRStep_congr h1 h2 h3 h4).1 (Classical.choose_spec hc), rfl⟩
  · simp at h

lemma prStep_none (v : Fin n → Finset (Fin m) → ℝ) (a : Fin n)
    (s : (Finset (Fin m) × Finset (Fin m)) × ℕ) (h : (prStep a s).eval v = none) :
    ¬ ∃ P', ModPRStep (v a) s.1 P' := by
  obtain ⟨h1, h2, h3, h4⟩ := restrict_prL v a s.1
  simp only [prStep, OracleProg.eval_bind, OracleProg.eval_ask] at h
  split_ifs at h with hc
  · simp at h
  · rintro ⟨P', hP'⟩
    exact hc ⟨P', (modPRStep_congr h1 h2 h3 h4).2 hP'⟩

lemma prStep_queries (v : Fin n → Finset (Fin m) → ℝ) (a : Fin n)
    (s : (Finset (Fin m) × Finset (Fin m)) × ℕ) : (prStep a s).queries v = 2 + (m + m) := by
  simp only [prStep, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.eval_ask]
  split <;> simp [prL] <;> omega

lemma prProg_queries (v : Fin n → Finset (Fin m) → ℝ) (F : ℕ) (a : Fin n)
    (P0 : Finset (Fin m) × Finset (Fin m)) : (prProg F a P0).queries v ≤ F * (2 + (m + m)) := by
  simp only [prProg, OracleProg.queries_bind, OracleProg.queries_ret, add_zero]
  exact loop_queries_le v _ _ (fun s => (prStep_queries v a s).le) F _

lemma prProg_spec (v : Fin n → Finset (Fin m) → ℝ) (a : Fin n) (hmono : IsMonotoneValuation (v a))
    (E : Finset (Fin m)) (P0 : Finset (Fin m) × Finset (Fin m)) (hd : Disjoint P0.1 P0.2)
    (hu : P0.1 ∪ P0.2 = E) (F : ℕ)
    (hF : ∀ σ len, σ 0 = P0 → ModPRExec (v a) σ len → len < F) :
    (∃ σ len, ModPRRun (v a) σ len P0 ((prProg F a P0).eval v)) ∧
      Disjoint ((prProg F a P0).eval v).1 ((prProg F a P0).eval v).2 ∧
      ((prProg F a P0).eval v).1 ∪ ((prProg F a P0).eval v).2 = E := by
  let Inv : (Finset (Fin m) × Finset (Fin m)) × ℕ → Prop := fun s =>
    Disjoint s.1.1 s.1.2 ∧ s.1.1 ∪ s.1.2 = E ∧
      ∃ σ : ℕ → Finset (Fin m) × Finset (Fin m), σ 0 = P0 ∧ σ s.2 = s.1 ∧ ModPRExec (v a) σ s.2
  let R : (Finset (Fin m) × Finset (Fin m)) × ℕ → (Finset (Fin m) × Finset (Fin m)) × ℕ → Prop :=
    fun s s' => s'.2 = s.2 + 1 ∧ Inv s'
  have hstep : ∀ s, Inv s → ∀ s', (prStep a s).eval v = some s' → R s s' ∧ Inv s' := by
    rintro ⟨P, len⟩ ⟨hd', hu', σ, h0, hσ, hex⟩ ⟨P', len'⟩ hs
    obtain ⟨hst, hl⟩ := prStep_some v a _ _ hs
    simp only at hst hl hσ hex
    have hinv : Inv (P', len') := by
      obtain ⟨d2, u2⟩ := modPRStep_part hst hd' hu'
      refine ⟨d2, u2, Function.update σ (len + 1) P', ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact h0
      · simp only [hl, Function.update_self]
      · intro s hs'
        simp only at hs'
        rw [hl] at hs'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with hs' | rfl
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hex s hs'
        · rw [Function.update_of_ne (by omega), Function.update_self, hσ]
          exact hst
    exact ⟨⟨hl, hinv⟩, hinv⟩
  have hdone : ∀ s, Inv s → (prStep a s).eval v = none → ModPRTerminal (v a) s.1 := by
    intro s _ hs
    by_contra hT
    exact prStep_none v a s hs (modPR_progress hmono s.1 hT)
  have hcost : ∀ s, Inv s → (prStep a s).queries v ≤ 2 + (m + m) :=
    fun s _ => (prStep_queries v a s).le
  have h0 : Inv (P0, 0) := ⟨hd, hu, fun _ => P0, rfl, rfl, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  have hchain : ∀ (f : ℕ → (Finset (Fin m) × Finset (Fin m)) × ℕ) (len : ℕ), f 0 = (P0, 0) →
      (∀ i < len, R (f i) (f (i + 1))) → len < F := by
    intro f len hf0 hf
    have hall : ∀ i, i ≤ len → Inv (f i) ∧ (f i).2 = i := by
      intro i
      induction i with
      | zero => intro _; rw [hf0]; exact ⟨h0, rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨_, hi2⟩ := ih (by omega)
        obtain ⟨hr1, hr2⟩ := hf i (by omega)
        exact ⟨hr2, by rw [hr1, hi2]⟩
    obtain ⟨⟨-, -, σ, hσ0, -, hex⟩, hlen⟩ := hall len le_rfl
    rw [hlen] at hex
    exact hF σ len hσ0 hex
  obtain ⟨hI, hD, -, -⟩ := OracleProg.loop_spec v (prStep a) Inv (fun s => ModPRTerminal (v a) s.1) R
    (2 + (m + m)) hstep hdone hcost F (P0, 0) h0 hchain
  obtain ⟨hd2, hu2, σ, hσ0, hσ, hex⟩ := hI
  simp only [prProg, OracleProg.eval_bind, OracleProg.eval_ret]
  exact ⟨⟨σ, _, hσ0, hσ, hex, hD⟩, hd2, hu2⟩

/-! ## Trace manipulations -/

section Trace

variable {G : Type*} [DecidableEq G]

/-- Update every per-index field of a trace at index `t1`, and set `k`. -/
def upd (T : Alg5Trace G) (k t1 : ℕ) (Z' : Finset G × Finset G) (zσ : ℕ → Finset G × Finset G)
    (zl : ℕ) (Y' : Finset G × Finset G) (yσ : ℕ → Finset G × Finset G) (yl : ℕ) : Alg5Trace G :=
  { k := k, Z := Function.update T.Z t1 Z', Y := Function.update T.Y t1 Y',
    zExec := Function.update T.zExec t1 zσ, zLen := Function.update T.zLen t1 zl,
    yExec := Function.update T.yExec t1 yσ, yLen := Function.update T.yLen t1 yl }

lemma prefix_upd {vi vj : Finset G → ℝ} {E : Finset G} {T : Alg5Trace G} {k0 : ℕ}
    (h : Alg5Prefix vi vj E T k0) (k t1 : ℕ) (Z' zσ zl Y' yσ yl) (ht1 : k0 + 1 < t1) :
    Alg5Prefix vi vj E (upd T k t1 Z' zσ zl Y' yσ yl) k0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : (1 : ℕ) ≠ t1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [upd, Function.update_of_ne e1]; exact h1
  · simp only [upd, Function.update_of_ne e1]; exact h2
  · intro t ht htk
    have a1 : t ≠ t1 := by omega
    have a2 : t + 1 ≠ t1 := by omega
    simp only [upd, Function.update_of_ne a1, Function.update_of_ne a2]
    exact h3 t ht htk

lemma prefix_succ {vi vj : Finset G → ℝ} {E : Finset G} {T : Alg5Trace G} {k0 : ℕ}
    (h : Alg5Prefix vi vj E T k0)
    (hs : imbalance vi (T.Y (k0 + 1)) < imbalance vi (T.Z (k0 + 1)) ∧
      ModPRRun vi (T.zExec (k0 + 2)) (T.zLen (k0 + 2)) (T.Y (k0 + 1)) (T.Z (k0 + 2)) ∧
      imbalance vj (T.Z (k0 + 2)) < imbalance vj (T.Y (k0 + 1)) ∧
      ModPRRun vj (T.yExec (k0 + 2)) (T.yLen (k0 + 2)) (T.Z (k0 + 2)) (T.Y (k0 + 2))) :
    Alg5Prefix vi vj E T (k0 + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun t ht htk => ?_⟩
  rcases Nat.lt_or_ge t (k0 + 1) with hlt | hge
  · exact h3 t ht (by omega)
  · have : t = k0 + 1 := by omega
    subst this
    exact hs

/-- A prefix whose loop guard fails at the next index is a complete run. -/
lemma run_of_prefix_stop {vi vj : Finset G → ℝ} {E : Finset G} {T : Alg5Trace G} {t : ℕ}
    (ht : 1 ≤ t) (h : Alg5Prefix vi vj E T (t - 1))
    (hg : ¬ imbalance vi (T.Y t) < imbalance vi (T.Z t)) :
    Alg5Run vi vj E { T with k := t - 1 } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun s hs hsk => ⟨(h3 s hs hsk).1, (h3 s hs hsk).2.1⟩,
    fun s hs hsk => ⟨(h3 s hs (by simp at hsk; omega)).2.2.1, (h3 s hs (by simp at hsk; omega)).2.2.2⟩,
    ?_, ?_⟩
  · intro hk
    simp only at hk
    have : t = 1 := by omega
    subst this
    exact hg
  · intro hk
    simp only at hk ⊢
    right
    have e : t - 1 + 1 = t := by omega
    refine ⟨(h3 (t - 1) hk le_rfl).2.2.1, (h3 (t - 1) hk le_rfl).2.2.2, ?_⟩
    rw [e]; exact hg

end Trace

/-! ## The outer loop of Algorithm 5 -/

structure OState (m : ℕ) where
  t : ℕ
  Y : Finset (Fin m) × Finset (Fin m)
  Z : Finset (Fin m) × Finset (Fin m)
  done : Bool

noncomputable def outerStep (F : ℕ) (i j : Fin n) (s : OState m) : OracleProg n m (Option (OState m)) :=
  if s.done then OracleProg.ret none else
  OracleProg.bind (OracleProg.ask [(i, s.Y.1), (i, s.Y.2), (i, s.Z.1), (i, s.Z.2)]) (fun w =>
    if imbalance (w i) s.Y < imbalance (w i) s.Z then
      OracleProg.bind (prProg F i s.Y) (fun Z' =>
        OracleProg.bind (OracleProg.ask [(j, Z'.1), (j, Z'.2), (j, s.Y.1), (j, s.Y.2)]) (fun w' =>
          if imbalance (w' j) Z' < imbalance (w' j) s.Y then
            OracleProg.bind (prProg F j Z') (fun Y' => OracleProg.ret (some ⟨s.t + 1, Y', Z', false⟩))
          else OracleProg.ret (some ⟨s.t + 1, s.Y, Z', true⟩)))
    else OracleProg.ret none)

lemma imb_restrict (v : Fin n → Finset (Fin m) → ℝ) (L : List (Fin n × Finset (Fin m))) (a : Fin n)
    (P : Finset (Fin m) × Finset (Fin m)) (h1 : (a, P.1) ∈ L) (h2 : (a, P.2) ∈ L) :
    imbalance (OracleProg.restrictTo L v a) P = imbalance (v a) P := by
  simp only [imbalance, OracleProg.restrictTo_of_mem h1, OracleProg.restrictTo_of_mem h2]

lemma outerStep_queries (v : Fin n → Finset (Fin m) → ℝ) (F : ℕ) (i j : Fin n) (s : OState m) :
    (outerStep F i j s).queries v ≤ 8 + 2 * (F * (2 + (m + m))) := by
  unfold outerStep
  split_ifs
  · simp
  · simp only [OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.eval_ask]
    split_ifs
    · simp only [OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.eval_ask]
      have h1 := prProg_queries v F i s.Y
      split_ifs
      · simp only [OracleProg.queries_bind, OracleProg.queries_ret]
        have h2 := prProg_queries v F j ((prProg F i s.Y).eval v)
        simp only [List.length_cons, List.length_nil]
        omega
      · simp only [OracleProg.queries_ret, List.length_cons, List.length_nil]
        omega
    · simp only [OracleProg.queries_ret, List.length_cons, List.length_nil]
      omega

lemma outerStep_some (v : Fin n → Finset (Fin m) → ℝ) (F : ℕ) (i j : Fin n) (s s' : OState m)
    (h : (outerStep F i j s).eval v = some s') :
    s.done = false ∧ imbalance (v i) s.Y < imbalance (v i) s.Z ∧
    ((imbalance (v j) ((prProg F i s.Y).eval v) < imbalance (v j) s.Y ∧
        s' = ⟨s.t + 1, (prProg F j ((prProg F i s.Y).eval v)).eval v, (prProg F i s.Y).eval v, false⟩) ∨
     (¬ imbalance (v j) ((prProg F i s.Y).eval v) < imbalance (v j) s.Y ∧
        s' = ⟨s.t + 1, s.Y, (prProg F i s.Y).eval v, true⟩)) := by
  unfold outerStep at h
  by_cases hd : s.done = true
  · simp [hd] at h
  · simp only [hd, Bool.false_eq_true, if_false, OracleProg.eval_bind, OracleProg.eval_ask] at h
    rw [imb_restrict _ _ _ _ (by simp) (by simp), imb_restrict _ _ _ _ (by simp) (by simp)] at h
    split_ifs at h with hg
    · simp only [OracleProg.eval_bind, OracleProg.eval_ask] at h
      rw [imb_restrict _ _ _ _ (by simp) (by simp), imb_restrict _ _ _ _ (by simp) (by simp)] at h
      refine ⟨by simpa using hd, hg, ?_⟩
      split_ifs at h with hs
      · simp only [OracleProg.eval_bind, OracleProg.eval_ret, Option.some.injEq] at h
        exact Or.inl ⟨hs, h.symm⟩
      · simp only [OracleProg.eval_ret, Option.some.injEq] at h
        exact Or.inr ⟨hs, h.symm⟩
    · simp at h

lemma outerStep_none (v : Fin n → Finset (Fin m) → ℝ) (F : ℕ) (i j : Fin n) (s : OState m)
    (h : (outerStep F i j s).eval v = none) :
    s.done = true ∨ ¬ imbalance (v i) s.Y < imbalance (v i) s.Z := by
  unfold outerStep at h
  by_cases hd : s.done = true
  · exact Or.inl hd
  · right
    simp only [hd, Bool.false_eq_true, if_false, OracleProg.eval_bind, OracleProg.eval_ask] at h
    rw [imb_restrict _ _ _ _ (by simp) (by simp), imb_restrict _ _ _ _ (by simp) (by simp)] at h
    split_ifs at h with hg
    · simp only [OracleProg.eval_bind, OracleProg.eval_ask] at h
      split_ifs at h <;> simp at h
    · exact hg

/-- Invariant of the outer loop. -/
def OInv (vi vj : Finset (Fin m) → ℝ) (E : Finset (Fin m)) (s : OState m) : Prop :=
  1 ≤ s.t ∧ Disjoint s.Y.1 s.Y.2 ∧ s.Y.1 ∪ s.Y.2 = E ∧ Disjoint s.Z.1 s.Z.2 ∧ s.Z.1 ∪ s.Z.2 = E ∧
  (s.done = false → ∃ T : Alg5Trace (Fin m), Alg5Prefix vi vj E T (s.t - 1) ∧ T.Y s.t = s.Y ∧
    T.Z s.t = s.Z) ∧
  (s.done = true → ∃ T : Alg5Trace (Fin m), Alg5Run vi vj E T ∧ T.Y (T.k + 1) = s.Y ∧
    T.Z (T.k + 1) = s.Z)

lemma outer_hstep (v : Fin n → Finset (Fin m) → ℝ) (E : Finset (Fin m)) (i j : Fin n)
    (hmi : IsMonotoneValuation (v i)) (hmj : IsMonotoneValuation (v j)) (F : ℕ)
    (hPR : ∀ a, (a = i ∨ a = j) → ∀ (P0 : Finset (Fin m) × Finset (Fin m)) σ len,
      Disjoint P0.1 P0.2 → P0.1 ∪ P0.2 = E → σ 0 = P0 → ModPRExec (v a) σ len → len < F)
    (s s' : OState m) (hs : OInv (v i) (v j) E s) (h : (outerStep F i j s).eval v = some s') :
    s.done = false ∧ s'.t = s.t + 1 ∧ OInv (v i) (v j) E s' := by
  obtain ⟨hd, hg, hrest⟩ := outerStep_some v F i j s s' h
  obtain ⟨ht1, hYd, hYu, hZd, hZu, hpre, -⟩ := hs
  obtain ⟨T, hT, hTY, hTZ⟩ := hpre hd
  set Z' := (prProg F i s.Y).eval v with hZ'
  obtain ⟨⟨zσ, zl, hzrun⟩, hZ'd, hZ'u⟩ := prProg_spec v i hmi E s.Y hYd hYu F
    (fun σ len h0 hex => hPR i (Or.inl rfl) s.Y σ len hYd hYu h0 hex)
  refine ⟨hd, ?_, ?_⟩
  · rcases hrest with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  rcases hrest with ⟨hstr, rfl⟩ | ⟨hstr, rfl⟩
  · -- continue
    obtain ⟨⟨yσ, yl, hyrun⟩, hY'd, hY'u⟩ := prProg_spec v j hmj E Z' hZ'd hZ'u F
      (fun σ len h0 hex => hPR j (Or.inr rfl) Z' σ len hZ'd hZ'u h0 hex)
    refine ⟨by simp, hY'd, hY'u, hZ'd, hZ'u, fun _ => ?_, fun h => by simp at h⟩
    refine ⟨upd T 0 (s.t + 1) Z' zσ zl ((prProg F j Z').eval v) yσ yl, ?_, ?_, ?_⟩
    · have hp := prefix_upd hT 0 (s.t + 1) Z' zσ zl ((prProg F j Z').eval v) yσ yl (by omega)
      have e : s.t - 1 + 1 = s.t := by omega
      have e2 : s.t - 1 + 2 = s.t + 1 := by omega
      have := prefix_succ hp (by
        rw [e, e2]
        have a1 : s.t ≠ s.t + 1 := by omega
        simp only [upd, Function.update_of_ne a1, Function.update_self, hTY, hTZ]
        exact ⟨hg, hzrun, hstr, hyrun⟩)
      simpa [e] using this
    · simp [upd]
    · simp [upd]
  · -- break
    refine ⟨by simp, hYd, hYu, hZ'd, hZ'u, fun h => by simp at h, fun _ => ?_⟩
    refine ⟨upd T s.t (s.t + 1) Z' zσ zl s.Y (T.yExec (s.t + 1)) (T.yLen (s.t + 1)), ?_, ?_, ?_⟩
    · have hp := prefix_upd hT s.t (s.t + 1) Z' zσ zl s.Y (T.yExec (s.t + 1)) (T.yLen (s.t + 1))
        (by omega)
      obtain ⟨h1, h2, h3⟩ := hp
      have a1 : s.t ≠ s.t + 1 := by omega
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
      · intro t ht htk
        simp only [upd] at htk
        rcases Nat.lt_or_ge t s.t with hlt | hge
        · exact ⟨(h3 t ht (by omega)).1, (h3 t ht (by omega)).2.1⟩
        · have : t = s.t := by omega
          subst this
          simp only [upd, Function.update_of_ne a1, Function.update_self, hTY, hTZ]
          exact ⟨hg, hzrun⟩
      · intro t ht htk
        simp only [upd] at htk
        exact ⟨(h3 t ht (by omega)).2.2.1, (h3 t ht (by omega)).2.2.2⟩
      · intro hk; simp only [upd] at hk; omega
      · intro _
        left
        simp only [upd, Function.update_of_ne a1, Function.update_self, hTY]
        exact ⟨le_of_not_gt hstr, by simp⟩
    · simp [upd]
    · simp [upd]

lemma outer_spec (v : Fin n → Finset (Fin m) → ℝ) (E : Finset (Fin m)) (i j : Fin n)
    (hmi : IsMonotoneValuation (v i)) (hmj : IsMonotoneValuation (v j)) (F : ℕ)
    (hPR : ∀ a, (a = i ∨ a = j) → ∀ (P0 : Finset (Fin m) × Finset (Fin m)) σ len,
      Disjoint P0.1 P0.2 → P0.1 ∪ P0.2 = E → σ 0 = P0 → ModPRExec (v a) σ len → len < F)
    (hPre : ∀ T k0, Alg5Prefix (v i) (v j) E T k0 → k0 + 2 ≤ F)
    (s0 : OState m) (hs0 : OInv (v i) (v j) E s0) (ht0 : s0.t = 1) (hd0 : s0.done = false) :
    let s := (OracleProg.loop (outerStep F i j) F s0).eval v
    Disjoint s.Y.1 s.Y.2 ∧ s.Y.1 ∪ s.Y.2 = E ∧ Disjoint s.Z.1 s.Z.2 ∧ s.Z.1 ∪ s.Z.2 = E ∧
    ∃ T : Alg5Trace (Fin m), Alg5Run (v i) (v j) E T ∧ T.Y (T.k + 1) = s.Y ∧
      T.Z (T.k + 1) = s.Z := by
  intro s
  have key := OracleProg.loop_spec v (outerStep F i j) (OInv (v i) (v j) E)
    (fun s => s.done = true ∨ ¬ imbalance (v i) s.Y < imbalance (v i) s.Z)
    (fun s s' => s.done = false ∧ s'.t = s.t + 1 ∧ OInv (v i) (v j) E s')
    (8 + 2 * (F * (2 + (m + m))))
    (fun s hs s' h => by
      have := outer_hstep v E i j hmi hmj F hPR s s' hs h
      exact ⟨this, this.2.2⟩)
    (fun s _ h => outerStep_none v F i j s h)
    (fun s _ => outerStep_queries v F i j s) F s0 hs0 (by
      intro f len hf0 hR
      have hind : ∀ k ≤ len, (f k).t = 1 + k ∧ OInv (v i) (v j) E (f k) := by
        intro k
        induction k with
        | zero => intro _; rw [hf0]; exact ⟨by omega, hs0⟩
        | succ k ih =>
          intro hk
          obtain ⟨-, h2, h3⟩ := hR k (by omega)
          obtain ⟨ih1, -⟩ := ih (by omega)
          exact ⟨by omega, h3⟩
      rcases Nat.eq_zero_or_pos len with hl | hl
      · obtain ⟨T, hT, -⟩ := hs0.2.2.2.2.2.1 hd0
        have := hPre T _ hT
        omega
      · obtain ⟨hd, -, -⟩ := hR (len - 1) (by omega)
        obtain ⟨ht, hI⟩ := hind (len - 1) (by omega)
        obtain ⟨T, hT, -⟩ := hI.2.2.2.2.2.1 hd
        have := hPre T _ hT
        omega)
  obtain ⟨hI, hD, -, -⟩ := key
  obtain ⟨ht1, hYd, hYu, hZd, hZu, hpre, hrun⟩ := hI
  refine ⟨hYd, hYu, hZd, hZu, ?_⟩
  by_cases hd : s.done = true
  · exact hrun hd
  · have hd' : s.done = false := by simpa using hd
    obtain ⟨T, hT, hTY, hTZ⟩ := hpre hd'
    have hg : ¬ imbalance (v i) s.Y < imbalance (v i) s.Z := by
      rcases hD with h | h
      · exact absurd h hd
      · exact h
    refine ⟨{ T with k := s.t - 1 }, run_of_prefix_stop ht1 hT (by rw [hTY, hTZ]; exact hg), ?_, ?_⟩
    · show T.Y (s.t - 1 + 1) = s.Y
      rw [Nat.sub_add_cancel ht1]; exact hTY
    · show T.Z (s.t - 1 + 1) = s.Z
      rw [Nat.sub_add_cancel ht1]; exact hTZ

/-- Orient a pair so that the first component is the (weakly) preferred one. -/
noncomputable def sortP (u : Finset (Fin m) → ℝ) (P : Finset (Fin m) × Finset (Fin m)) :
    Finset (Fin m) × Finset (Fin m) :=
  if u P.2 ≤ u P.1 then P else (P.2, P.1)

lemma sortP_spec (u : Finset (Fin m) → ℝ) (P : Finset (Fin m) × Finset (Fin m)) :
    (((sortP u P).1, (sortP u P).2) = P ∨ ((sortP u P).2, (sortP u P).1) = P) ∧
    u (sortP u P).2 ≤ u (sortP u P).1 ∧
    (Disjoint P.1 P.2 → Disjoint (sortP u P).1 (sortP u P).2) ∧
    (sortP u P).1 ∪ (sortP u P).2 = P.1 ∪ P.2 := by
  unfold sortP
  split_ifs with h
  · exact ⟨Or.inl rfl, h, id, rfl⟩
  · refine ⟨Or.inr rfl, by simp only; linarith [not_le.mp h], fun hd => hd.symm, Finset.union_comm _ _⟩

lemma sortP_restrict (v : Fin n → Finset (Fin m) → ℝ) (L : List (Fin n × Finset (Fin m))) (a : Fin n)
    (P : Finset (Fin m) × Finset (Fin m)) (h1 : (a, P.1) ∈ L) (h2 : (a, P.2) ∈ L) :
    sortP (OracleProg.restrictTo L v a) P = sortP (v a) P := by
  simp only [sortP, OracleProg.restrictTo_of_mem h1, OracleProg.restrictTo_of_mem h2]

abbrev Out4 (m : ℕ) := (Finset (Fin m) × Finset (Fin m)) × (Finset (Fin m) × Finset (Fin m))

/-- Algorithm 5 on the pair `(i, j)`: returns `((a_{i,j}, b_{i,j}), (a_{j,i}, b_{j,i}))`. -/
noncomputable def pairProg (F : ℕ) (Γ : Multigraph n m) (i j : Fin n) : OracleProg n m (Out4 m) :=
  OracleProg.bind (prProg F i (Γ.Eij i j, ∅)) (fun Z1 =>
  OracleProg.bind (prProg F j Z1) (fun Y1 =>
  OracleProg.bind (OracleProg.loop (outerStep F i j) F ⟨1, Y1, Z1, false⟩) (fun s =>
  OracleProg.bind (OracleProg.ask [(i, s.Y.1), (i, s.Y.2), (j, s.Z.1), (j, s.Z.2)]) (fun w =>
  OracleProg.ret (sortP (w i) s.Y, sortP (w j) s.Z)))))

lemma pairProg_queries (v : Fin n → Finset (Fin m) → ℝ) (F : ℕ) (Γ : Multigraph n m) (i j : Fin n) :
    (pairProg F Γ i j).queries v ≤
      2 * (F * (2 + (m + m))) + F * (8 + 2 * (F * (2 + (m + m)))) + 4 := by
  unfold pairProg
  simp only [OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.queries_ret,
    List.length_cons, List.length_nil]
  have h1 := prProg_queries v F i (Γ.Eij i j, ∅)
  have h2 := prProg_queries v F j ((prProg F i (Γ.Eij i j, ∅)).eval v)
  have h3 := loop_queries_le v (outerStep F i j) _ (fun s => outerStep_queries v F i j s) F
    ⟨1, (prProg F j ((prProg F i (Γ.Eij i j, ∅)).eval v)).eval v,
      (prProg F i (Γ.Eij i j, ∅)).eval v, false⟩
  omega

lemma pair_spec (v : Fin n → Finset (Fin m) → ℝ) (Γ : Multigraph n m) (i j : Fin n)
    (hmi : IsMonotoneValuation (v i)) (hmj : IsMonotoneValuation (v j)) (F : ℕ)
    (hPR : ∀ a, (a = i ∨ a = j) → ∀ (P0 : Finset (Fin m) × Finset (Fin m)) σ len,
      Disjoint P0.1 P0.2 → P0.1 ∪ P0.2 = Γ.Eij i j → σ 0 = P0 → ModPRExec (v a) σ len → len < F)
    (hPre : ∀ T k0, Alg5Prefix (v i) (v j) (Γ.Eij i j) T k0 → k0 + 2 ≤ F) :
    let o := (pairProg F Γ i j).eval v
    (∃ T, Alg5Run (v i) (v j) (Γ.Eij i j) T ∧ Alg5Output (v i) (v j) T o.1.1 o.1.2 o.2.1 o.2.2) ∧
    Disjoint o.1.1 o.1.2 ∧ o.1.1 ∪ o.1.2 = Γ.Eij i j ∧
    Disjoint o.2.1 o.2.2 ∧ o.2.1 ∪ o.2.2 = Γ.Eij i j := by
  intro o
  set E := Γ.Eij i j with hE
  set Z1 := (prProg F i (E, ∅)).eval v with hZ1
  set Y1 := (prProg F j Z1).eval v with hY1
  set s := (OracleProg.loop (outerStep F i j) F (⟨1, Y1, Z1, false⟩ : OState m)).eval v with hs
  have ho : o = (sortP (v i) s.Y, sortP (v j) s.Z) := by
    simp only [o, pairProg, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
    rw [← hE, ← hZ1, ← hY1, ← hs]
    rw [sortP_restrict _ _ _ _ (by simp) (by simp), sortP_restrict _ _ _ _ (by simp) (by simp)]
  obtain ⟨⟨σ1, l1, hr1⟩, hZd, hZu⟩ := prProg_spec v i hmi E (E, ∅) (by simp) (by simp) F
    (fun σ len h0 hex => hPR i (Or.inl rfl) (E, ∅) σ len (by simp) (by simp) h0 hex)
  obtain ⟨⟨σ2, l2, hr2⟩, hYd, hYu⟩ := prProg_spec v j hmj E Z1 hZd hZu F
    (fun σ len h0 hex => hPR j (Or.inr rfl) Z1 σ len hZd hZu h0 hex)
  have hinv : OInv (v i) (v j) E (⟨1, Y1, Z1, false⟩ : OState m) := by
    refine ⟨le_refl 1, hYd, hYu, hZd, hZu, fun _ => ?_, fun h => by simp at h⟩
    refine ⟨⟨0, fun _ => Z1, fun _ => Y1, fun _ => σ1, fun _ => l1, fun _ => σ2, fun _ => l2⟩,
      ⟨hr1, hr2, fun t h1 h2 => by simp only at h2; omega⟩, rfl, rfl⟩
  obtain ⟨hsYd, hsYu, hsZd, hsZu, T, hT, hTY, hTZ⟩ :=
    outer_spec v E i j hmi hmj F hPR hPre _ hinv rfl rfl
  rw [← hs] at hsYd hsYu hsZd hsZu hTY hTZ
  obtain ⟨a1, a2, a3, a4⟩ := sortP_spec (v i) s.Y
  obtain ⟨b1, b2, b3, b4⟩ := sortP_spec (v j) s.Z
  rw [ho]
  refine ⟨⟨T, hT, ?_, a2, ?_, b2⟩, a3 hsYd, by rw [a4, hsYu], b3 hsZd, by rw [b4, hsZu]⟩
  · rw [hTY]; exact a1
  · rw [hTZ]; exact b1

/-- Run Algorithm 5 on every listed ordered pair, collecting the outputs in a table. -/
noncomputable def runAll (F : ℕ) (Γ : Multigraph n m) :
    List (Fin n × Fin n) → OracleProg n m (Fin n → Fin n → Out4 m)
  | [] => OracleProg.ret (fun _ _ => ((∅, ∅), (∅, ∅)))
  | q :: L => OracleProg.bind (pairProg F Γ q.1 q.2) (fun o =>
      OracleProg.bind (runAll F Γ L) (fun r =>
        OracleProg.ret (fun i j => if (i, j) = q then o else r i j)))

lemma runAll_eval (v : Fin n → Finset (Fin m) → ℝ) (F : ℕ) (Γ : Multigraph n m) :
    ∀ (L : List (Fin n × Fin n)) (i j : Fin n), (i, j) ∈ L →
      (runAll F Γ L).eval v i j = (pairProg F Γ i j).eval v
  | [], i, j, h => by simp at h
  | q :: L, i, j, h => by
    simp only [runAll, OracleProg.eval_bind, OracleProg.eval_ret]
    split_ifs with hq
    · rw [← hq]
    · have : (i, j) ∈ L := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h' hq
        · exact h'
      exact runAll_eval v F Γ L i j this

lemma runAll_queries (v : Fin n → Finset (Fin m) → ℝ) (F : ℕ) (Γ : Multigraph n m) (C : ℕ)
    (hC : ∀ i j, (pairProg F Γ i j).queries v ≤ C) :
    ∀ L : List (Fin n × Fin n), (runAll F Γ L).queries v ≤ L.length * C
  | [] => by simp [runAll]
  | q :: L => by
    simp only [runAll, OracleProg.queries_bind, OracleProg.queries_ret, List.length_cons]
    have h1 := hC q.1 q.2
    have h2 := runAll_queries v F Γ C hC L
    nlinarith

noncomputable def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n) ×ˢ (List.finRange n)

lemma mem_allPairs (i j : Fin n) : (i, j) ∈ allPairs n := by
  unfold allPairs; rw [List.mem_product]; simp

lemma length_allPairs : (allPairs n).length = n * n := by
  unfold allPairs; rw [List.length_product]; simp

/-- The tables `a`, `b` from the per-pair outputs (pairs `i < j` are run once). -/
noncomputable def tables (r : Fin n → Fin n → Out4 m) :
    (Fin n → Fin n → Finset (Fin m)) × (Fin n → Fin n → Finset (Fin m)) :=
  (fun i j => if i < j then (r i j).1.1 else if j < i then (r j i).2.1 else ∅,
   fun i j => if i < j then (r i j).1.2 else if j < i then (r j i).2.2 else ∅)

noncomputable def ubProg (F : ℕ) (Γ : Multigraph n m) :
    OracleProg n m ((Fin n → Fin n → Finset (Fin m)) × (Fin n → Fin n → Finset (Fin m))) :=
  OracleProg.bind (runAll F Γ (allPairs n)) (fun r => OracleProg.ret (tables r))

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  unfold Multigraph.Eij
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h
  exact Γ.loopless g (by rw [h]; simp)

lemma Eij_symm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  unfold Multigraph.Eij
  simp only [Sym2.eq_swap]

end EFXMultigraph.UB

open EFXMultigraph EFXMultigraph.UB in
theorem solution :
    ∃ (UB : ∀ n m : ℕ, Multigraph n m →
        OracleProg n m ((Fin n → Fin n → Finset (Fin m)) × (Fin n → Fin n → Finset (Fin m))))
      (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
        (∃ U : UnitBundles I, U.a = ((UB n m I.graph).eval I.v).1 ∧
          U.b = ((UB n m I.graph).eval I.v).2) ∧
        (UB n m I.graph).queries I.v ≤ p.eval (n + m) := by
  obtain ⟨p, hp⟩ := corollary_A_11
  let q : Polynomial ℕ := p + Polynomial.C 2
  let X : Polynomial ℕ := Polynomial.X
  refine ⟨fun n m Γ => ubProg (p.eval m + 2) Γ,
    X * X * (2 * (q * (Polynomial.C 2 + (X + X))) +
      q * (Polynomial.C 8 + Polynomial.C 2 * (q * (Polynomial.C 2 + (X + X)))) + Polynomial.C 4),
    fun n m I hI => ?_⟩
  set F := p.eval m + 2 with hF
  -- per-pair correctness
  have hpair : ∀ i j : Fin n, i < j →
      let o := (pairProg F I.graph i j).eval I.v
      (EFXFeasiblePair (I.v i) o.2.1 o.2.2 ∧ EFXFeasiblePair (I.v j) o.1.1 o.1.2 ∧
        (max (I.v i o.2.1) (I.v i o.2.2) ≤ I.v i o.1.1 ∧
          min (I.v i o.2.1) (I.v i o.2.2) ≤ max (I.v i o.2.1) (I.v i o.2.2) ∧
          I.v i o.1.2 ≤ min (I.v i o.2.1) (I.v i o.2.2)) ∧
        (max (I.v j o.1.1) (I.v j o.1.2) ≤ I.v j o.2.1 ∧
          min (I.v j o.1.1) (I.v j o.1.2) ≤ max (I.v j o.1.1) (I.v j o.1.2) ∧
          I.v j o.2.2 ≤ min (I.v j o.1.1) (I.v j o.1.2))) ∧
      I.v i o.1.2 ≤ I.v i o.1.1 ∧ I.v j o.2.2 ≤ I.v j o.2.1 ∧
      Disjoint o.1.1 o.1.2 ∧ o.1.1 ∪ o.1.2 = I.graph.Eij i j ∧
      Disjoint o.2.1 o.2.2 ∧ o.2.1 ∪ o.2.2 = I.graph.Eij i j := by
    intro i j hij o
    have hne : i ≠ j := ne_of_lt hij
    obtain ⟨-, hPRb, hCost⟩ := hp n m I hI i j hne
    have hPR : ∀ a, (a = i ∨ a = j) → ∀ (P0 : Finset (Fin m) × Finset (Fin m)) σ len,
        Disjoint P0.1 P0.2 → P0.1 ∪ P0.2 = I.graph.Eij i j → σ 0 = P0 →
          ModPRExec (I.v a) σ len → len < F := by
      intro a ha P0 σ len hd hu h0 hex
      have := hPRb P0.1 P0.2 σ len hd hu h0
        (ha.elim (fun h => by subst h; exact Or.inl hex) (fun h => by subst h; exact Or.inr hex))
      omega
    have hPre : ∀ T k0, Alg5Prefix (I.v i) (I.v j) (I.graph.Eij i j) T k0 → k0 + 2 ≤ F := by
      intro T k0 hT
      have := hCost T k0 hT
      unfold Alg5PrefixCost at this
      omega
    obtain ⟨⟨T, hT, hout⟩, d1, c1, d2, c2⟩ :=
      pair_spec I.v I.graph i j (I.mono i) (I.mono j) F hPR hPre
    exact ⟨corollary_A_7 I hI i j hne T hT _ _ _ _ hout, hout.2.1, hout.2.2.2, d1, c1, d2, c2⟩
  have heval : (ubProg F I.graph).eval I.v =
      tables (fun i j => (pairProg F I.graph i j).eval I.v) := by
    simp only [ubProg, OracleProg.eval_bind, OracleProg.eval_ret, tables]
    ext i j <;>
    · simp only
      split_ifs <;> simp [runAll_eval _ _ _ _ _ _ (mem_allPairs _ _)]
  refine ⟨⟨⟨(ubProg F I.graph).eval I.v |>.1, (ubProg F I.graph).eval I.v |>.2, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl⟩, ?_⟩
  · intro i j
    rw [heval]; simp only [tables]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, if_true]; exact (hpair i j h).2.2.2.1
    · simp
    · simp only [not_lt.mpr h.le, h, if_true, if_false]; exact (hpair j i h).2.2.2.2.2.1
  · intro i j
    rw [heval]; simp only [tables]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, if_true]; exact (hpair i j h).2.2.2.2.1
    · simp [Eij_self]
    · simp only [not_lt.mpr h.le, h, if_true, if_false]
      rw [Eij_symm]; exact (hpair j i h).2.2.2.2.2.2
  · intro i j
    rw [heval]; simp only [tables]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, if_true]; exact (hpair i j h).1.2.1
    · simp [EFXFeasiblePair, StronglyEnviesBundle]
    · simp only [not_lt.mpr h.le, h, if_true, if_false]; exact (hpair j i h).1.1
  · intro i j
    rw [heval]; simp only [tables]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, if_true]; exact (hpair i j h).2.1
    · simp
    · simp only [not_lt.mpr h.le, h, if_true, if_false]; exact (hpair j i h).2.2.1
  · intro i j
    rw [heval]; simp only [tables]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, not_lt.mpr h.le, if_true, if_false]
      exact ⟨(hpair i j h).1.2.2.1.1, (hpair i j h).1.2.2.1.2.2⟩
    · simp
    · simp only [not_lt.mpr h.le, h, if_true, if_false]
      exact ⟨(hpair j i h).1.2.2.2.1, (hpair j i h).1.2.2.2.2.2⟩
  · -- query bound
    have hq := runAll_queries I.v F I.graph _ (fun i j => pairProg_queries I.v F I.graph i j)
      (allPairs n)
    rw [length_allPairs] at hq
    have hQ : F ≤ q.eval (n + m) := by
      have := natPoly_eval_mono p (show m ≤ n + m by omega)
      simp only [q, Polynomial.eval_add, Polynomial.eval_C]
      omega
    simp only [ubProg, OracleProg.queries_bind, OracleProg.queries_ret, add_zero]
    simp only [X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_ofNat]
    refine hq.trans ?_
    have hm : m ≤ n + m := by omega
    have hn : n ≤ n + m := by omega
    gcongr
