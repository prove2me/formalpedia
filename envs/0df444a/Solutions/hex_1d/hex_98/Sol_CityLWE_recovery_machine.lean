-- Prove2me | solution 1 for CityLWE.recovery_machine
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T23:21:59.559818+00:00
-- url     : https://prove2.me/submissions/c2f08dea-ccb9-4bc3-a265-b86ea62d56ef

import Mathlib
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_4f.hex_e8.Def_CityLWE_RecoveryTest
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow

-- ===== Work/Bridge =====
section S_Work_Bridge
open scoped BigOperators

namespace CityLWE.BoolSim
open Turing Function OAI.MetricKMedian.Binary

section Sim
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Boolean statements over the extended state. -/
abbrev St (K Λ σ : Type) := TM2.Stmt (fun _ : K => Bool) Λ (σ × Option Bool)

/-- Push the first `n` bits of `g v`, so that bit `0` ends on top. -/
def pushAt (k : K) (g : σ × Option Bool → List Bool) : ℕ → St K Λ σ → St K Λ σ
  | 0, q => q
  | n + 1, q => .push k (fun v => (g v).getD n false) (pushAt k g n q)

theorem pushAt_spec (k : K) (g : σ × Option Bool → List Bool) (n : ℕ) (q : St K Λ σ)
    (v : σ × Option Bool) (s : K → List Bool) (hn : n ≤ (g v).length) :
    TM2.stepAux (pushAt k g n q) v s = TM2.stepAux q v (update s k ((g v).take n ++ s k)) := by
  induction n generalizing s with
  | zero => simp [pushAt]
  | succ n ih =>
      simp only [pushAt, TM2.stepAux]
      rw [ih _ (by omega)]
      have hlt : n < (g v).length := by omega
      simp only [update_self, update_idem]
      congr 2
      rw [List.getD_eq_getElem _ _ hlt, List.take_succ_eq_append_getElem hlt]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Read `n` bits from `k`, remembering them in the control flow. -/
def readTree (k : K) : ℕ → (List Bool → St K Λ σ) → St K Λ σ → St K Λ σ
  | 0, cont, _ => cont []
  | n + 1, cont, e =>
      .pop k (fun v x => (v.1, x))
        (.branch (fun v => v.2.isSome)
          (.branch (fun v => v.2 == some true)
            (readTree k n (fun l => cont (true :: l)) e)
            (readTree k n (fun l => cont (false :: l)) e))
          e)

theorem readTree_spec (k : K) (l : List Bool) (cont : List Bool → St K Λ σ) (e : St K Λ σ)
    (v : σ) (b : Option Bool) (s : K → List Bool) (rest : List Bool) (hs : s k = l ++ rest) :
    ∃ b', TM2.stepAux (readTree k l.length cont e) (v, b) s
      = TM2.stepAux (cont l) (v, b') (update s k rest) := by
  induction l generalizing cont b s with
  | nil =>
      refine ⟨b, ?_⟩
      have : update s k rest = s := by
        have : rest = s k := by simpa using hs.symm
        rw [this]; simp
      rw [this]; rfl
  | cons x l ih =>
      have hs' : s k = x :: (l ++ rest) := by simpa using hs
      cases x with
      | true =>
          obtain ⟨b', hb⟩ := ih (fun l => cont (true :: l)) (some true)
            (update s k (l ++ rest)) (by simp)
          refine ⟨b', ?_⟩
          simp only [update_idem] at hb
          simpa [List.length_cons, readTree, TM2.stepAux, hs'] using hb
      | false =>
          obtain ⟨b', hb⟩ := ih (fun l => cont (false :: l)) (some false)
            (update s k (l ++ rest)) (by simp)
          refine ⟨b', ?_⟩
          simp only [update_idem] at hb
          simpa [List.length_cons, readTree, TM2.stepAux, hs'] using hb

theorem readTree_empty (k : K) (n : ℕ) (cont : List Bool → St K Λ σ) (e : St K Λ σ)
    (v : σ) (b : Option Bool) (s : K → List Bool) (hs : s k = []) :
    TM2.stepAux (readTree k (n + 1) cont e) (v, b) s = TM2.stepAux e (v, none) s := by
  have : update s k [] = s := by rw [← hs]; simp
  simp [readTree, TM2.stepAux, hs, this]

/-- The symbols pushed by a statement. -/
def syms : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ syms q
  | .peek _ _ q => syms q
  | .pop _ _ q => syms q
  | .load _ q => syms q
  | .branch _ q r => syms q ∪ syms r
  | .goto _ => ∅
  | .halt => ∅

theorem syms_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (syms q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek k f q ih => exact ih
  | pop k f q ih => exact ih
  | load f q ih => exact ih
  | branch f q r ihq ihr => exact ihq.union ihr
  | goto f => exact Set.finite_empty
  | halt => exact Set.finite_empty

variable (w : K → ℕ) (c : ∀ k, Γ k → List Bool) (d : ∀ k, List Bool → Option (Γ k))

/-- Translate a statement to Boolean stacks. -/
def tr : TM2.Stmt Γ Λ σ → St K Λ σ
  | .push k f q => pushAt k (fun v => c k (f v.1)) (w k) (tr q)
  | .peek k f q =>
      readTree k (w k)
        (fun l => pushAt k (fun _ => l) (w k) (.load (fun v => (f v.1 (d k l), none)) (tr q)))
        (.load (fun v => (f v.1 none, none)) (tr q))
  | .pop k f q =>
      readTree k (w k)
        (fun l => .load (fun v => (f v.1 (d k l), none)) (tr q))
        (.load (fun v => (f v.1 none, none)) (tr q))
  | .load f q => .load (fun v => (f v.1, none)) (tr q)
  | .branch f q r => .branch (fun v => f v.1) (tr q) (tr r)
  | .goto f => .goto (fun v => f v.1)
  | .halt => .halt

/-- Encode the stacks. -/
def enc (s : ∀ k, List (Γ k)) : K → List Bool := fun k => (s k).flatMap (c k)

/-- Encode a configuration. -/
def ecfg (a : TM2.Cfg Γ Λ σ) : TM2.Cfg (fun _ : K => Bool) Λ (σ × Option Bool) :=
  ⟨a.l, (a.var, none), enc c a.stk⟩

theorem enc_update (s : ∀ k, List (Γ k)) (k : K) (t : List (Γ k)) :
    enc c (update s k t) = update (enc c s) k (t.flatMap (c k)) := by
  funext j
  by_cases h : j = k
  · subst h; simp [enc]
  · simp [enc, update_of_ne h]

variable (T : Set (Σ k, Γ k))

theorem inv_update {s : ∀ k, List (Γ k)} (hs : ∀ k x, x ∈ s k → (⟨k, x⟩ : Σ k, Γ k) ∈ T)
    {k : K} {t : List (Γ k)} (ht : ∀ x ∈ t, (⟨k, x⟩ : Σ k, Γ k) ∈ T) :
    ∀ j x, x ∈ update s k t j → (⟨j, x⟩ : Σ k, Γ k) ∈ T := by
  intro j x hx
  by_cases h : j = k
  · subst h
    simp only [update_self] at hx
    exact ht x hx
  · rw [update_of_ne h] at hx
    exact hs j x hx

variable (hw : ∀ k, 0 < w k)
  (hlen : ∀ k x, (⟨k, x⟩ : Σ k, Γ k) ∈ T → (c k x).length = w k)
  (hd : ∀ k x, (⟨k, x⟩ : Σ k, Γ k) ∈ T → d k (c k x) = some x)

include hw hlen hd in
theorem tr_spec (q : TM2.Stmt Γ Λ σ) (hq : syms q ⊆ T) (v : σ) (s : ∀ k, List (Γ k))
    (hs : ∀ k x, x ∈ s k → (⟨k, x⟩ : Σ k, Γ k) ∈ T) :
    TM2.stepAux (tr w c d q) (v, none) (enc c s) = ecfg c (TM2.stepAux q v s) ∧
      (∀ k x, x ∈ (TM2.stepAux q v s).stk k → (⟨k, x⟩ : Σ k, Γ k) ∈ T) := by
  induction q generalizing v s with
  | push k f q ih =>
      have hfv : (⟨k, f v⟩ : Σ k, Γ k) ∈ T := hq (Or.inl ⟨v, rfl⟩)
      have hs' := inv_update T hs (k := k) (t := f v :: s k) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hfv
        · exact hs k x hx)
      have ih' := ih (fun _ hx => hq (Or.inr hx)) v _ hs'
      simp only [tr, TM2.stepAux]
      refine ⟨?_, ih'.2⟩
      rw [pushAt_spec _ _ _ _ _ _ (by simp [hlen k _ hfv]), ← ih'.1, enc_update]
      congr 2
      rw [List.take_of_length_le (by simp [hlen k _ hfv])]
      simp [enc]
  | peek k f q ih =>
      have hq' : syms q ⊆ T := hq
      simp only [tr, TM2.stepAux]
      cases hsk : s k with
      | nil =>
          have ih' := ih hq' (f v none) s hs
          refine ⟨?_, ih'.2⟩
          obtain ⟨n, hn⟩ : ∃ n, w k = n + 1 := Nat.exists_eq_succ_of_ne_zero (hw k).ne'
          rw [hn, readTree_empty _ _ _ _ _ _ _ (by simp [enc, hsk])]
          simpa [TM2.stepAux] using ih'.1
      | cons x t =>
          have hx : (⟨k, x⟩ : Σ k, Γ k) ∈ T := hs k x (by simp [hsk])
          have ih' := ih hq' (f v (some x)) s hs
          refine ⟨?_, ih'.2⟩
          obtain ⟨b', hb⟩ := readTree_spec (Λ := Λ) k (c k x)
            (fun l => pushAt k (fun _ => l) (w k) (.load (fun v => (f v.1 (d k l), none))
              (tr w c d q)))
            (.load (fun v => (f v.1 none, none)) (tr w c d q)) v none (enc c s)
            (t.flatMap (c k)) (by simp [enc, hsk])
          rw [hlen k x hx] at hb
          simp only [List.head?_cons]
          rw [hb]
          rw [pushAt_spec _ _ _ _ _ _ (by simp [hlen k _ hx]),
            List.take_of_length_le (by simp [hlen k _ hx])]
          simp only [TM2.stepAux, hd k x hx, update_idem, update_self]
          have : update (enc c s) k (c k x ++ t.flatMap (c k)) = enc c s := by
            have : c k x ++ t.flatMap (c k) = enc c s k := by simp [enc, hsk]
            rw [this]; simp
          rw [this]
          exact ih'.1
  | pop k f q ih =>
      have hq' : syms q ⊆ T := hq
      simp only [tr, TM2.stepAux]
      cases hsk : s k with
      | nil =>
          have hup : update s k [] = s := by rw [← hsk]; simp
          have ih' := ih hq' (f v none) s hs
          simp only [List.tail_nil, List.head?_nil, hup]
          refine ⟨?_, ih'.2⟩
          obtain ⟨n, hn⟩ : ∃ n, w k = n + 1 := Nat.exists_eq_succ_of_ne_zero (hw k).ne'
          rw [hn, readTree_empty _ _ _ _ _ _ _ (by simp [enc, hsk])]
          simpa [TM2.stepAux] using ih'.1
      | cons x t =>
          have hx : (⟨k, x⟩ : Σ k, Γ k) ∈ T := hs k x (by simp [hsk])
          have hs' := inv_update T hs (k := k) (t := t) (by
            intro y hy
            exact hs k y (by simp [hsk, hy]))
          have ih' := ih hq' (f v (some x)) _ hs'
          simp only [List.tail_cons, List.head?_cons]
          refine ⟨?_, ih'.2⟩
          obtain ⟨b', hb⟩ := readTree_spec (Λ := Λ) k (c k x)
            (fun l => .load (fun v => (f v.1 (d k l), none)) (tr w c d q))
            (.load (fun v => (f v.1 none, none)) (tr w c d q)) v none (enc c s)
            (t.flatMap (c k)) (by simp [enc, hsk])
          rw [hlen k x hx] at hb
          rw [hb]
          simp only [TM2.stepAux, hd k x hx]
          rw [← enc_update]
          exact ih'.1
  | load f q ih =>
      have ih' := ih hq (f v) s hs
      simp only [tr, TM2.stepAux]
      exact ih'
  | branch f q r ihq ihr =>
      have hq' : syms q ⊆ T := fun _ hx => hq (Or.inl hx)
      have hr' : syms r ⊆ T := fun _ hx => hq (Or.inr hx)
      simp only [tr, TM2.stepAux]
      cases hf : f v with
      | false => simpa using ihr hr' v s hs
      | true => simpa using ihq hq' v s hs
  | goto f =>
      exact ⟨rfl, hs⟩
  | halt =>
      exact ⟨rfl, hs⟩

include hw hlen hd in
theorem sim_trace (m : Λ → TM2.Stmt Γ Λ σ) (hm : ∀ l, syms (m l) ⊆ T)
    {n : ℕ} {a b : TM2.Cfg Γ Λ σ} (h : Trace (TM2.step m) n a b)
    (ha : ∀ k x, x ∈ a.stk k → (⟨k, x⟩ : Σ k, Γ k) ∈ T) :
    Trace (TM2.step (fun l => tr w c d (m l))) n (ecfg c a) (ecfg c b) := by
  induction h with
  | refl => exact Trace.refl _
  | @cons n a b e hab _ ih =>
      rcases a with ⟨l, v, s⟩
      cases l with
      | none => cases hab
      | some l =>
          have hb : b = TM2.stepAux (m l) v s := (Option.some.inj hab).symm
          subst b
          have hspec := tr_spec w c d T hw hlen hd (m l) (hm l) v s ha
          refine Trace.cons ?_ (ih hspec.2)
          exact congrArg some hspec.1

end Sim

theorem exists_block (A : Type) (S : Set A) (hS : S.Finite) :
    ∃ (w : ℕ) (c : A → List Bool), 0 < w ∧ (∀ x ∈ S, (c x).length = w) ∧ Set.InjOn c S := by
  classical
  haveI : Finite S := hS
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let i : A → ℕ := fun x => if h : x ∈ S then (e ⟨x, h⟩).val else 0
  refine ⟨n + 1, fun x => List.ofFn (fun j : Fin (n + 1) => decide (j.val = i x)),
    Nat.succ_pos _, fun x _ => by simp, ?_⟩
  intro x hx y hy hxy
  have hxy' := List.ofFn_injective hxy
  have hix : i x < n + 1 := by
    have : i x = (e ⟨x, hx⟩).val := by simp [i, hx]
    have := (e ⟨x, hx⟩).isLt
    omega
  have h1 := congrFun hxy' ⟨i x, hix⟩
  simp only [decide_true] at h1
  have h2 : i x = i y := by simpa using h1.symm
  have h3 : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
    apply Fin.ext
    simpa [i, hx, hy] using h2
  simpa using e.injective h3

/-- The Boolean machine simulating a bundled machine. -/
abbrev simMachine (tm : FinTM2) (w : tm.K → ℕ) (c : ∀ k, tm.Γ k → List Bool)
    (d : ∀ k, List Bool → Option (tm.Γ k)) : Machine :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  { K := tm.K
    input := tm.k₀
    output := tm.k₁
    Label := tm.Λ
    main := tm.main
    State := tm.σ × Option Bool
    initial := (tm.initialState, none)
    code := fun l => tr w c d (tm.m l) }

theorem simulate (tm : FinTM2) (e₀ : tm.Γ tm.k₀ ≃ Bool) (e₁ : tm.Γ tm.k₁ ≃ Bool) :
    ∃ (M : Machine) (τ : Bool ≃ Bool), ∀ (s t : List Bool) (n : ℕ),
      TM2OutputsInTime tm (s.map e₀.symm) (some (t.map e₁.symm)) n →
        Nonempty (TM2OutputsInTime M.tm s (some (t.map τ)) n) := by
  classical
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  let T : Set (Σ k, tm.Γ k) :=
    (⋃ l, syms (tm.m l)) ∪ Set.range (fun x : tm.Γ tm.k₀ => (⟨tm.k₀, x⟩ : Σ k, tm.Γ k))
  haveI : Finite (tm.Γ tm.k₀) := Finite.of_equiv Bool e₀.symm
  have hT : T.Finite :=
    (Set.finite_iUnion fun l => syms_finite (tm.m l)).union (Set.finite_range _)
  have key : ∀ k, ∃ (w : ℕ) (c : tm.Γ k → List Bool), 0 < w ∧
      (∀ x, (⟨k, x⟩ : Σ k, tm.Γ k) ∈ T → (c x).length = w) ∧
      (∀ x y, (⟨k, x⟩ : Σ k, tm.Γ k) ∈ T → (⟨k, y⟩ : Σ k, tm.Γ k) ∈ T → c x = c y → x = y) ∧
      (∀ h : k = tm.k₀, ∀ x, c x = [e₀ (h ▸ x)]) ∧
      (k ≠ tm.k₀ → ∀ h : k = tm.k₁, ∀ x, c x = [e₁ (h ▸ x)]) := by
    intro k
    by_cases h0 : k = tm.k₀
    · subst h0
      refine ⟨1, fun x => [e₀ x], one_pos, fun _ _ => rfl, ?_, fun _ _ => rfl, fun h => absurd rfl h⟩
      intro x y _ _ hxy
      exact e₀.injective (by simpa using hxy)
    · by_cases h1 : k = tm.k₁
      · subst h1
        refine ⟨1, fun x => [e₁ x], one_pos, fun _ _ => rfl, ?_, fun h => absurd h h0,
          fun _ _ _ => rfl⟩
        intro x y _ _ hxy
        exact e₁.injective (by simpa using hxy)
      · have hS : {x : tm.Γ k | (⟨k, x⟩ : Σ k, tm.Γ k) ∈ T}.Finite :=
          hT.preimage (f := fun x : tm.Γ k => (⟨k, x⟩ : Σ k, tm.Γ k))
            (sigma_mk_injective.injOn)
        obtain ⟨w, c, hw, hl, hi⟩ := exists_block _ _ hS
        exact ⟨w, c, hw, hl, fun x y hx hy h => hi hx hy h, fun h => absurd h h0,
          fun _ h => absurd h h1⟩
  choose w c hw hlen hinj hc0 hc1 using key
  let d : ∀ k, List Bool → Option (tm.Γ k) := fun k l =>
    if h : ∃ x, (⟨k, x⟩ : Σ k, tm.Γ k) ∈ T ∧ c k x = l then some h.choose else none
  have hd : ∀ k x, (⟨k, x⟩ : Σ k, tm.Γ k) ∈ T → d k (c k x) = some x := by
    intro k x hx
    have h : ∃ y, (⟨k, y⟩ : Σ k, tm.Γ k) ∈ T ∧ c k y = c k x := ⟨x, hx, rfl⟩
    have hspec := h.choose_spec
    simp only [d, dif_pos h]
    exact congrArg some (hinj k _ _ hspec.1 hx hspec.2)
  have hc0' : ∀ x, c tm.k₀ x = [e₀ x] := fun x => hc0 tm.k₀ rfl x
  obtain ⟨τ, hτ⟩ : ∃ τ : Bool ≃ Bool, ∀ x, c tm.k₁ x = [τ (e₁ x)] := by
    by_cases h : tm.k₁ = tm.k₀
    · have aux : ∀ k (_ : k = tm.k₀) (e : tm.Γ k ≃ Bool),
          ∃ τ : Bool ≃ Bool, ∀ x, c k x = [τ (e x)] := by
        intro k hk e
        subst hk
        exact ⟨e.symm.trans e₀, fun x => by simp [hc0']⟩
      exact aux _ h e₁
    · exact ⟨Equiv.refl _, fun x => hc1 tm.k₁ h rfl x⟩
  have hin : ∀ s : List Bool, (s.map e₀.symm).flatMap (c tm.k₀) = s := by
    intro s
    induction s with
    | nil => rfl
    | cons b s ih => simpa [hc0'] using ih
  have hout : ∀ t : List Bool, (t.map e₁.symm).flatMap (c tm.k₁) = t.map τ := by
    intro t
    induction t with
    | nil => rfl
    | cons b t ih => simpa [hτ] using ih
  refine ⟨simMachine tm w c d, τ, ?_⟩
  intro s t n h
  have htr : Trace (TM2.step tm.m) h.steps _ _ := Trace.of_iterate (f := tm.step) h.evals_in_steps
  have hsim := sim_trace w c d T hw hlen hd tm.m
    (fun l x hx => Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩)) htr (by
      intro k x hx
      by_cases hk : k = tm.k₀
      · subst hk
        exact Or.inr ⟨_, rfl⟩
      · simp [initList, hk] at hx)
  have hinit : ecfg c (initList tm (s.map e₀.symm)) = (simMachine tm w c d).initialCfg s := by
    refine congrArg (TM2.Cfg.mk _ _) ?_
    funext k
    by_cases hk : k = tm.k₀
    · subst hk
      simpa [enc, initList, Machine.initialCfg] using hin s
    · simp [enc, initList, Machine.initialCfg, hk]
  have hhalt : ecfg c (haltList tm (t.map e₁.symm)) = (simMachine tm w c d).finalCfg (t.map τ) := by
    refine congrArg (TM2.Cfg.mk _ _) ?_
    funext k
    by_cases hk : k = tm.k₁
    · subst hk
      simpa [enc, haltList, Machine.finalCfg] using hout t
    · simp [enc, haltList, Machine.finalCfg, hk]
  rw [hinit, hhalt] at hsim
  exact ⟨⟨⟨_, hsim.iterate_eq⟩, h.steps_le_m⟩⟩

/-- A letterwise transducer. -/
def mapT (τ : Bool → Bool) : Transducer where
  Q := Unit
  initial := ()
  next _ b := ((), [τ b])
  finish _ := []

theorem mapT_run (τ : Bool → Bool) (xs : List Bool) : (mapT τ).run () xs = xs.map τ := by
  induction xs with
  | nil => rfl
  | cons b xs ih => change τ b :: (mapT τ).run () xs = τ b :: xs.map τ; rw [ih]

end CityLWE.BoolSim

theorem CityLWE.BoolSim.polyProgram_of_tm2 {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (f : α → β) (h : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) :
    Nonempty (OAI.MetricKMedian.Binary.PolyProgram ea eb f) := by
  obtain ⟨H⟩ := h
  obtain ⟨M, τ, hM⟩ := CityLWE.BoolSim.simulate H.tm H.inputAlphabet H.outputAlphabet
  let P : OAI.MetricKMedian.Binary.PolyProgram ea (fun b => (eb b).map τ) f :=
    ⟨M, H.time, fun a => (hM _ _ _ (H.outputsFun a)).some⟩
  let Q : OAI.MetricKMedian.Binary.PolyProgram (fun b => (eb b).map τ) eb id :=
    (CityLWE.BoolSim.mapT τ.symm).program.recode
      (fun b => (eb b).map τ) (fun _ => rfl) (fun b => by
        change (CityLWE.BoolSim.mapT τ.symm).run () _ = _
        rw [CityLWE.BoolSim.mapT_run]
        simp)
  exact ⟨(P.comp Q).congr f (fun _ => rfl)⟩

end S_Work_Bridge

-- ===== Work/Mask =====
section S_Work_Mask

set_option autoImplicit false
open Finset QAlgorithms.Complexity PPSLattice

namespace CityLWE.Agree

lemma bitsVal_cons (b : Bool) (l : List Bool) : bitsVal (b :: l) = b.toNat + 2 * bitsVal l := rfl

lemma bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
      rw [bitsVal_cons, List.length_cons, pow_succ]
      have : b.toNat ≤ 1 := Bool.toNat_le b
      omega

lemma bitsVal_inj : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
    bitsVal l₁ = bitsVal l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hl, hv => by
      rw [bitsVal_cons, bitsVal_cons] at hv
      have hl' : l.length = l'.length := by simpa using hl
      have hb : b = b' ∧ bitsVal l = bitsVal l' := by
        cases b <;> cases b' <;> simp at hv ⊢ <;> omega
      rw [hb.1, bitsVal_inj l l' hl' hb.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Equal base-`q` digits `0, …, n-1` give equal residues modulo `q ^ n`. -/
lemma mod_pow_of_digits (q : ℕ) : ∀ (n v₁ v₂ : ℕ),
    (∀ i : Fin n, ((v₁ / q ^ (i : ℕ) : ℕ) : ZMod q) = ((v₂ / q ^ (i : ℕ) : ℕ) : ZMod q)) →
    v₁ % q ^ n = v₂ % q ^ n
  | 0, v₁, v₂, _ => by simp [Nat.mod_one]
  | n + 1, v₁, v₂, h => by
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
      have ih := mod_pow_of_digits q n v₁ v₂ fun i => h (Fin.castSucc i)
      have hn := h (Fin.last n)
      simp only [Fin.val_last] at hn
      rw [ZMod.natCast_eq_natCast_iff'] at hn
      rw [ih, hn]

lemma mask_count (q n L : ℕ) (hq : 0 < q) (x : Fin n → ZMod q) :
    (univ.filter fun R : Fin L → Bool => maskOf q n (List.ofFn R) = x).card ≤
      2 ^ L / q ^ n + 1 := by
  have hN : 0 < q ^ n := pow_pos hq n
  calc (univ.filter fun R : Fin L → Bool => maskOf q n (List.ofFn R) = x).card
      ≤ (Finset.range (2 ^ L / q ^ n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun R => bitsVal (List.ofFn R) / q ^ n) ?_ ?_
        · intro R _
          simp only [Finset.coe_range, Set.mem_Iio]
          have hlt := bitsVal_lt (List.ofFn R)
          rw [List.length_ofFn] at hlt
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
        · intro R₁ h₁ R₂ h₂ hdiv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
          have hmod : bitsVal (List.ofFn R₁) % q ^ n = bitsVal (List.ofFn R₂) % q ^ n := by
            refine mod_pow_of_digits q n _ _ fun i => ?_
            have e₁ := congrFun h₁ i
            have e₂ := congrFun h₂ i
            simp only [maskOf] at e₁ e₂
            rw [e₁, e₂]
          have hv : bitsVal (List.ofFn R₁) = bitsVal (List.ofFn R₂) := by
            simp only at hdiv
            rw [← Nat.div_add_mod (bitsVal (List.ofFn R₁)) (q ^ n),
              ← Nat.div_add_mod (bitsVal (List.ofFn R₂)) (q ^ n), hdiv, hmod]
          exact List.ofFn_injective (bitsVal_inj _ _ (by simp) hv)
    _ = 2 ^ L / q ^ n + 1 := Finset.card_range _

/-- The mask has point masses at most `1/q^n + 2^{-L}`. -/
lemma mask_mass (q n L : ℕ) (hq : 0 < q) (x : Fin n → ZMod q) :
    ∑ R : Fin L → Bool, ((2 : ℝ) ^ L)⁻¹ * (if maskOf q n (List.ofFn R) = x then 1 else 0) ≤
      1 / (q : ℝ) ^ n + 1 / (2 : ℝ) ^ L := by
  rw [← Finset.mul_sum, Finset.sum_boole]
  have hc := mask_count q n L hq x
  have hc' : ((univ.filter fun R : Fin L → Bool => maskOf q n (List.ofFn R) = x).card : ℝ) ≤
      (2 : ℝ) ^ L / (q : ℝ) ^ n + 1 := by
    have h1 : ((2 ^ L / q ^ n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (q : ℝ) ^ n + 1 := by
      push_cast
      have := Nat.cast_div_le (α := ℝ) (m := 2 ^ L) (n := q ^ n)
      push_cast at this
      linarith
    exact le_trans (by exact_mod_cast hc) h1
  have h2 : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  calc ((2 : ℝ) ^ L)⁻¹ * ((univ.filter fun R : Fin L → Bool => maskOf q n (List.ofFn R) = x).card : ℝ)
      ≤ ((2 : ℝ) ^ L)⁻¹ * ((2 : ℝ) ^ L / (q : ℝ) ^ n + 1) :=
        mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = 1 / (q : ℝ) ^ n + 1 / (2 : ℝ) ^ L := by field_simp

/-! ### Decoding -/

lemma fixedBits_succ (w x : ℕ) :
    AvoidPlast.fixedBits (w + 1) x = Nat.testBit x 0 :: AvoidPlast.fixedBits w (x / 2) := by
  simp only [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.testBit_succ]

lemma fixedBits_length (w x : ℕ) : (AvoidPlast.fixedBits w x).length = w := by
  simp [AvoidPlast.fixedBits]

lemma bitsVal_fixedBits : ∀ (w x : ℕ), x < 2 ^ w → bitsVal (AvoidPlast.fixedBits w x) = x
  | 0, x, h => by simp [AvoidPlast.fixedBits, bitsVal] at h ⊢; omega
  | w + 1, x, h => by
      rw [fixedBits_succ, bitsVal_cons, bitsVal_fixedBits w (x / 2) (by rw [pow_succ] at h; omega)]
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> simp [h2] <;> omega

lemma chunk_take_drop (w : ℕ) : ∀ (L : List (List Bool)) (j : ℕ), (∀ l ∈ L, l.length = w) →
    (hj : j < L.length) → ((L.flatten).drop (j * w)).take w = L[j]
  | [], j, _, hj => by simp at hj
  | l :: L, 0, hL, _ => by
      simp only [List.flatten_cons, zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hL l (by simp)]), List.take_of_length_le
        (by rw [hL l (by simp)])]
  | l :: L, j + 1, hL, hj => by
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hl : l.length = w := hL l (by simp)
      rw [show (j + 1) * w = l.length + j * w by rw [hl]; ring, List.drop_append]
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append]
      simp only [Nat.add_sub_cancel_left]
      exact chunk_take_drop w L j (fun l' h' => hL l' (by simp [h'])) (by simpa using hj)

lemma decodeVec_encVec (q n : ℕ) [NeZero q] (v : Fin n → ZMod q) :
    decodeVec q n (encVec q v) = v := by
  funext j
  simp only [decodeVec, encVec]
  rw [chunk_take_drop (Nat.clog 2 q) _ j (by simp [fixedBits_length]) (by simp)]
  simp only [List.getElem_ofFn]
  rw [bitsVal_fixedBits]
  · exact ZMod.natCast_zmod_val (v j)
  · exact lt_of_lt_of_le (ZMod.val_lt (v j)) (Nat.le_pow_clog (by norm_num) q)

end CityLWE.Agree

end S_Work_Mask

-- ===== Mach/Kit =====
section S_Mach_Kit

set_option autoImplicit false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace CityLWE.Mach

variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

@[fun_prop] theorem poly_take [Inhabited α] : Poly (fun x : List α × ℕ => x.1.take x.2) :=
  ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem poly_drop [Inhabited α] : Poly (fun x : List α × ℕ => x.1.drop x.2) :=
  ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem poly_take_comp [Inhabited β] {xs : α → List β} {k : α → ℕ}
    (h1 : Poly xs) (h2 : Poly k) : Poly (fun a => (xs a).take (k a)) :=
  Poly.comp poly_take (Poly.pair h1 h2)
@[fun_prop] theorem poly_drop_comp [Inhabited β] {xs : α → List β} {k : α → ℕ}
    (h1 : Poly xs) (h2 : Poly k) : Poly (fun a => (xs a).drop (k a)) :=
  Poly.comp poly_drop (Poly.pair h1 h2)
@[fun_prop] theorem poly_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem poly_div_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a / g a) := Poly.comp poly_div (Poly.pair hf hg)
@[fun_prop] theorem poly_mod_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a % g a) := Poly.comp poly_mod (Poly.pair hf hg)
@[fun_prop] theorem poly_add_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a + g a) := Poly.comp Poly.nat_add (Poly.pair hf hg)
@[fun_prop] theorem poly_mul_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a * g a) := Poly.comp Poly.nat_mul (Poly.pair hf hg)
@[fun_prop] theorem poly_sub_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a - g a) := Poly.comp Poly.nat_sub (Poly.pair hf hg)
@[fun_prop] theorem poly_size : Poly Nat.size := ⟨PolyProgram.natSize⟩
@[fun_prop] theorem poly_bits : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
@[fun_prop] theorem poly_value : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem poly_flatten [Inhabited α] : Poly (List.flatten : List (List α) → List α) :=
  ⟨PolyProgram.listFlatten enc default⟩
@[fun_prop] theorem poly_all [Inhabited β] {f : α → β → Bool} {as : α → List β}
    (hf : Poly (fun x : α × β => f x.1 x.2)) (ha : Poly as) :
    Poly (fun x => (as x).all (f x)) :=
  ⟨((PolyProgram.identity enc).fanout ha.program).comp (hf.program.listAllWith default)⟩

example : Poly (fun xs : List Bool => (xs.take 3).length + Word.value (xs.drop 2)) := by fun_prop
example : Poly (fun x : List ℕ × ℕ => (x.1.map (fun y => (y + x.2) % x.2)).take x.2) := by fun_prop

end CityLWE.Mach

end S_Mach_Kit

-- ===== Mach/Untup =====
section S_Mach_Untup

set_option autoImplicit false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace CityLWE.Mach
open BeyondDS

variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

@[fun_prop] theorem poly_reverse [Inhabited β] : Poly (List.reverse : List β → List β) :=
  ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem poly_beq : Poly (fun x : Bool × Bool => x.1 == x.2) :=
  ⟨PolyProgram.boolEq.congr _ (fun x => by cases x.1 <;> cases x.2 <;> rfl)⟩
@[fun_prop] theorem poly_range_len [Inhabited β] {xs : α → List β} (h : Poly xs) :
    Poly (fun a => List.range (xs a).length) :=
  Automatic.Poly.comp (f := fun ys : List β => List.range ys.length) Automatic.Poly.list_indices h

lemma enc_list_bool (xs : List Bool) : (enc xs).length = 3 * xs.length :=
  BooleanLists.length xs

/-- Consecutive pairs of bits. -/
def pairs : List Bool → List (Bool × Bool)
  | b :: c :: rest => (b, c) :: pairs rest
  | _ => []

/-- One step of the `tup` parser. -/
def ustep (s : List Bool × List (List Bool)) (p : Bool × Bool) : List Bool × List (List Bool) :=
  if p.1 == p.2 then (p.1 :: s.1, s.2)
  else if p.2 then ([], s.1.reverse :: s.2) else s

theorem fold_untupAux : ∀ (w cur : List Bool) (out : List (List Bool)),
    ((pairs w).foldl ustep (cur, out)).2 = (untupAux cur w).reverse ++ out
  | [], cur, out => by simp [pairs, untupAux]
  | [b], cur, out => by simp [pairs, untupAux]
  | b :: c :: rest, cur, out => by
      simp only [pairs, List.foldl_cons]
      by_cases h : b = c
      · subst h
        simp only [ustep, beq_self_eq_true, if_true, untupAux, if_true]
        exact fold_untupAux rest (b :: cur) out
      · have hb : (b == c) = false := by simpa using h
        cases c with
        | true =>
            simp only [ustep, hb, Bool.false_eq_true, if_false, if_true, untupAux, if_neg h]
            rw [fold_untupAux rest [] (cur.reverse :: out)]
            simp
        | false =>
            simp only [ustep, hb, Bool.false_eq_true, if_false, untupAux, if_neg h]
            exact fold_untupAux rest cur out

theorem untup_eq_fold (w : List Bool) :
    untup w = ((pairs w).foldl ustep ([], [])).2.reverse := by
  rw [fold_untupAux, untup]; simp

theorem pairs_eq : ∀ w : List Bool, pairs w =
    (List.range (w.take (w.length / 2)).length).map
      (fun i => (w[2 * i]?.getD false, w[2 * i + 1]?.getD false))
  | [] => by simp [pairs]
  | [b] => by simp [pairs]
  | b :: c :: rest => by
      rw [pairs, pairs_eq rest]
      have hl : ((b :: c :: rest).take ((b :: c :: rest).length / 2)).length =
          (rest.take (rest.length / 2)).length + 1 := by
        simp only [List.length_take, List.length_cons]; omega
      rw [hl, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1

theorem poly_pairs : Poly pairs := by
  have : pairs = fun w : List Bool => (List.range (w.take (w.length / 2)).length).map
      (fun i => (w[2 * i]?.getD false, w[2 * i + 1]?.getD false)) := funext pairs_eq
  rw [this]
  fun_prop

theorem poly_ustep : Poly (fun p : List Bool × ((List Bool × List (List Bool)) × (Bool × Bool)) =>
    ustep p.2.1 p.2.2) := by
  unfold ustep
  fun_prop

theorem poly_untup : Poly untup := by
  have h := FptBridge.poly_foldl_grow (α := List Bool) (β := Bool × Bool)
    (γ := List Bool × List (List Bool)) (op := fun _ g b => ustep g b) (xs := pairs)
    (g0 := fun _ => ([], [])) poly_ustep poly_pairs (Automatic.Poly.const _) 1 0 (by
      intro a g b
      obtain ⟨cur, out⟩ := g
      obtain ⟨x, y⟩ := b
      have e1 : ∀ (u : List Bool) (v : List (List Bool)), (enc (u, v)).length =
          2 * (3 * u.length) + 1 + (enc v).length := fun u v => by
        show (encodePair enc enc (u, v)).length = _
        rw [encodePair_length, enc_list_bool]
      have e2 : ∀ (u : List Bool) (v : List (List Bool)), (enc (u :: v)).length =
          2 * (3 * u.length) + 1 + (enc v).length := fun u v => by
        show (encodeList enc (u :: v)).length = _
        rw [EncodedList.cons_length]; rw [enc_list_bool]; rfl
      have e3 : (enc (x, y)).length = 4 := rfl
      simp only [ustep]
      split_ifs
      · rw [e1, e1, e3]; simp only [List.length_cons]; simp; omega
      · rw [e1, e1, e2, e3]; simp only [List.length_reverse, List.length_nil]; simp; omega
      · rw [e3]; simp)
  have : untup = fun w => ((pairs w).foldl (fun g b => ustep g b) ([], [])).2.reverse :=
    funext untup_eq_fold
  rw [this]
  fun_prop

end CityLWE.Mach

end S_Mach_Untup

-- ===== Mach/Defs =====
section S_Mach_Defs

set_option autoImplicit false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

namespace CityLWE.Mach
open BeyondDS QAlgorithms.Complexity

/-- The leading run of `true` bits. -/
def ones (w : List Bool) : List Bool := w.take (w.findIdx (fun b => !b))

/-- The first `|cl|` blocks of `s` bits. -/
def chunkL (cl : List Bool) (s : ℕ) (xs : List Bool) : List (List Bool) :=
  (List.range cl.length).map (fun j => (xs.drop (j * s)).take s)

/-- The `|kl|`-bit binary code of `x`, least significant bit first. -/
def fixedBits' (kl : List Bool) (x : ℕ) : List Bool :=
  (List.range kl.length).map (fun i => (Nat.bits x)[i]?.getD false)

/-- Base-`Q` digits of the value of `R`, one per entry of `ns`. -/
def digits (Q : ℕ) (ns : List Bool) (R : List Bool) : List ℕ :=
  (ns.foldl (fun s _ => (s.1 / Q, s.2 ++ [s.1 % Q])) (Word.value R, ([] : List ℕ))).2

/-- One row update of the shifted labels, modulo `Q₁ + 1`. -/
def labStep (Q1 : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) : List ℕ :=
  (acc.zip p.2).map (fun uv => (uv.1 + p.1 * uv.2) % (Q1 + 1))

/-- The shifted labels `b + Aᵀ r` modulo `Q₁ + 1`. -/
def labels (Q1 : ℕ) (rs : List ℕ) (rows : List (List ℕ)) (b : List ℕ) : List ℕ :=
  (rs.zip rows).foldl (labStep Q1) (b.map (· % (Q1 + 1)))

/-- One block of the agreement test: decoded reply and mask digits. -/
def blockGuess (Sf : Str → Str) (Q P : ℕ) (kl ns ml : List Bool) (rows : List (List Bool))
    (b : List ℕ) (R c : List Bool) : List ℕ × List ℕ :=
  let r := digits Q ns R
  let lab := labels (Q - 1) r (rows.map (fun row => (chunkL ml kl.length row).map Word.value)) b
  let inp := tup [ns ++ [false], [], tup [rows.flatten, lab.flatMap (fixedBits' kl)], c]
  let reply := ((untup (Sf inp)).getD 1 []).take P
  ((List.range ns.length).map
    (fun j => Word.value ((reply.drop (j * kl.length)).take kl.length)), r)

/-- The agreement test as one deterministic function of the activation input. -/
def bitOf (Sf Mq Mm : Str → Str) (pS pL : ℕ[X]) (w : List Bool) : Bool :=
  let fs := untup w
  let ns := ones (fs.getD 0 [])
  let qv := (ones (Mq (ns ++ [false]))).length
  let Q := if qv ≤ 1 then 2 else qv
  let mo := ones (Mm (ns ++ [false]))
  let mv := mo.length
  let kl := Nat.bits (Q - 1)
  let P := pS.eval ns.length
  let L := pL.eval ns.length
  let inner := untup (fs.getD 2 [])
  let rowsA := chunkL ns ((mv + mv) * kl.length) (inner.getD 0 [])
  let bv := (chunkL (mo ++ mo) kl.length (inner.getD 1 [])).map Word.value
  let coins := fs.getD 3 []
  let g1 := blockGuess Sf Q P kl ns mo (rowsA.map (fun row => row.take (mv * kl.length)))
    (bv.take mv) ((coins.drop (2 * P)).take L) (coins.take P)
  let g2 := blockGuess Sf Q P kl ns mo (rowsA.map (fun row => row.drop (mv * kl.length)))
    (bv.drop mv) ((coins.drop (2 * P + L)).take L) ((coins.drop P).take P)
  ((g1.1.zip g2.2).zip (g2.1.zip g1.2)).all
    (fun x => (x.1.1 + x.1.2) % Q == (x.2.1 + x.2.2) % Q)

/-- The distinguisher's step function. -/
def Dfun (Sf Mq Mm : Str → Str) (pS pL : ℕ[X]) (w : List Bool) : List Bool :=
  tup [[], [bitOf Sf Mq Mm pS pL w]]

/-! ### Polynomial time -/

variable {α β : Type} [Coding α] [Coding β]

@[fun_prop] theorem poly_ones : Poly ones := by
  unfold ones
  fun_prop

@[fun_prop] theorem poly_chunkL :
    Poly (fun x : List Bool × ℕ × List Bool => chunkL x.1 x.2.1 x.2.2) := by
  unfold chunkL
  fun_prop

@[fun_prop] theorem poly_fixedBits' : Poly (fun x : List Bool × ℕ => fixedBits' x.1 x.2) := by
  unfold fixedBits'
  fun_prop

@[fun_prop] theorem poly_eval (p : ℕ[X]) : Poly (fun n : ℕ => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add]
      exact poly_add_comp hp hq
  | monomial k c =>
      simp only [Polynomial.eval_monomial]
      have hpow : Poly (fun n : ℕ => n ^ k) := by
        induction k with
        | zero => simp only [pow_zero]; exact Automatic.Poly.const _
        | succ k ih => simp only [pow_succ]; exact poly_mul_comp ih Automatic.Poly.identity
      exact poly_mul_comp (Automatic.Poly.const c) hpow

lemma enc_nat_len (x : ℕ) : (enc x).length = x.size := Nat.size_eq_bits_len x

lemma enc_listnat_append (l : List ℕ) (x : ℕ) :
    (enc (l ++ [x])).length = (enc l).length + 2 * x.size + 1 := by
  show (encodeList enc (l ++ [x])).length = (encodeList enc l).length + 2 * x.size + 1
  rw [EncodedList.append, List.length_append, EncodedList.cons_length, EncodedList.nil]
  simp only [List.length_nil, add_zero]
  rw [show (enc x).length = x.size from enc_nat_len x]
  omega

theorem poly_digits : Poly (fun x : ℕ × (List Bool × List Bool) => digits x.1 x.2.1 x.2.2) := by
  have h := FptBridge.poly_foldl_grow (α := ℕ × (List Bool × List Bool)) (β := Bool)
    (γ := ℕ × List ℕ) (op := fun a g _ => (g.1 / a.1, g.2 ++ [g.1 % a.1]))
    (xs := fun a => a.2.1) (g0 := fun a => (Word.value a.2.2, []))
    (by fun_prop) (by fun_prop) (by fun_prop) 0 (2 * X + 2) (by
      intro a g _
      obtain ⟨Q, ns, R⟩ := a
      obtain ⟨x, l⟩ := g
      have e : ∀ (y : ℕ) (l' : List ℕ), (enc (y, l')).length = 2 * y.size + 1 + (enc l').length :=
        fun y l' => by
          show (encodePair enc enc (y, l')).length = _
          rw [encodePair_length, enc_nat_len]
      have eQ : (enc (Q, ns, R)).length = 2 * Q.size + 1 + (enc (ns, R)).length := by
        show (encodePair enc enc (Q, (ns, R))).length = _
        rw [encodePair_length, enc_nat_len]
      simp only [e, enc_listnat_append, eQ, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat, zero_mul, add_zero]
      rcases Nat.eq_zero_or_pos Q with rfl | hQ
      · simp only [Nat.div_zero, Nat.mod_zero, Nat.size_zero]
        omega
      · have h1 : (x / Q).size ≤ x.size := Nat.size_le_size (Nat.div_le_self x Q)
        have h2 : (x % Q).size ≤ Q.size := Nat.size_le_size (Nat.mod_lt x hQ).le
        omega)
  unfold digits
  exact Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd h


lemma enc_listnat_le (M : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ M) →
    (enc l).length ≤ l.length * (2 * M.size + 1)
  | [], _ => by simp [enc, Coding.encode, encodeList]
  | x :: l, h => by
      have ih := enc_listnat_le M l (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx : x.size ≤ M.size := Nat.size_le_size (h x List.mem_cons_self)
      show (encodeList enc (x :: l)).length ≤ _
      rw [EncodedList.cons_length]
      have : (encodeList enc l).length = (enc l).length := rfl
      rw [this, show (enc x).length = x.size from enc_nat_len x, List.length_cons]
      nlinarith

lemma labStep_inv (Q1 ℓ : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) (hl : acc.length ≤ ℓ) :
    (labStep Q1 acc p).length ≤ ℓ ∧ ∀ x ∈ labStep Q1 acc p, x ≤ Q1 := by
  refine ⟨?_, ?_⟩
  · simp only [labStep, List.length_map, List.length_zip]; omega
  · intro x hx
    simp only [labStep, List.mem_map] at hx
    obtain ⟨uv, _, rfl⟩ := hx
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))

lemma labFold_inv (Q1 ℓ : ℕ) : ∀ (pre : List (ℕ × List ℕ)) (acc : List ℕ),
    acc.length ≤ ℓ → (∀ x ∈ acc, x ≤ Q1) →
    (pre.foldl (labStep Q1) acc).length ≤ ℓ ∧ ∀ x ∈ pre.foldl (labStep Q1) acc, x ≤ Q1
  | [], acc, hl, hx => ⟨hl, hx⟩
  | p :: pre, acc, hl, _ => by
      obtain ⟨h1, h2⟩ := labStep_inv Q1 ℓ acc p hl
      exact labFold_inv Q1 ℓ pre _ h1 h2

theorem poly_labFold : Poly (fun x : ℕ × (List (ℕ × List ℕ) × List ℕ) =>
    x.2.1.foldl (labStep x.1) (x.2.2.map (· % (x.1 + 1)))) := by
  refine FptBridge.poly_foldl (α := ℕ × (List (ℕ × List ℕ) × List ℕ)) (β := ℕ × List ℕ)
    (γ := List ℕ) (op := fun a g p => labStep a.1 g p) (xs := fun a => a.2.1)
    (g0 := fun a => a.2.2.map (· % (a.1 + 1))) (by unfold labStep; fun_prop) (by fun_prop)
    (by fun_prop) (X * (2 * X + 1)) ?_
  intro a pre suf _
  obtain ⟨Q1, ps, b⟩ := a
  obtain ⟨h1, h2⟩ := labFold_inv Q1 b.length pre (b.map (· % (Q1 + 1))) (by simp)
    (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _)))
  have hb := enc_listnat_le Q1 _ h2
  have eA : (enc (Q1, ps, b)).length = 2 * Q1.size + 1 + (2 * (enc ps).length + 1 + (enc b).length) := by
    show (encodePair enc (encodePair enc enc) (Q1, (ps, b))).length = _
    rw [encodePair_length, encodePair_length, enc_nat_len]
  have hbl : b.length ≤ (enc b).length := EncodedList.length_le _ b
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, eA]
  have h3 : (List.foldl (fun g p => labStep Q1 g p) (List.map (· % (Q1 + 1)) b) pre) =
      pre.foldl (labStep Q1) (b.map (· % (Q1 + 1))) := rfl
  rw [h3]
  calc _ ≤ _ := hb
    _ ≤ _ := Nat.mul_le_mul (le_trans h1 (by omega)) (by omega)

theorem poly_labels : Poly (fun x : ℕ × (List ℕ × (List (List ℕ) × List ℕ)) =>
    labels x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold labels
  exact Automatic.Poly.comp
    (f := fun x : ℕ × (List (ℕ × List ℕ) × List ℕ) =>
      x.2.1.foldl (labStep x.1) (x.2.2.map (· % (x.1 + 1))))
    (g := fun x : ℕ × (List ℕ × (List (List ℕ) × List ℕ)) =>
      (x.1, (x.2.1.zip x.2.2.1, x.2.2.2))) poly_labFold (by fun_prop)

end CityLWE.Mach

end S_Mach_Defs

-- ===== Mach/PolyAll =====
section S_Mach_PolyAll

set_option autoImplicit false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

namespace CityLWE.Mach
open BeyondDS QAlgorithms.Complexity

variable {α : Type} [Coding α]

@[fun_prop] theorem poly_tup : Poly tup := by
  unfold tup selfDelim
  fun_prop

@[fun_prop] theorem poly_untup_comp {f : α → List Bool} (hf : Poly f) : Poly (fun a => untup (f a)) :=
  Automatic.Poly.comp poly_untup hf
@[fun_prop] theorem poly_tup_comp {f : α → List (List Bool)} (hf : Poly f) : Poly (fun a => tup (f a)) :=
  Automatic.Poly.comp poly_tup hf
@[fun_prop] theorem poly_ones_comp {f : α → List Bool} (hf : Poly f) : Poly (fun a => ones (f a)) :=
  Automatic.Poly.comp poly_ones hf
@[fun_prop] theorem poly_chunkL_comp {cl : α → List Bool} {s : α → ℕ} {f : α → List Bool}
    (hc : Poly cl) (hs : Poly s) (hf : Poly f) :
    Poly (fun a => chunkL (cl a) (s a) (f a)) :=
  Automatic.Poly.comp (f := fun x : List Bool × ℕ × List Bool => chunkL x.1 x.2.1 x.2.2)
    (g := fun a => (cl a, s a, f a)) poly_chunkL (by fun_prop)
@[fun_prop] theorem poly_fixedBits'_comp {s : α → List Bool} {f : α → ℕ} (hs : Poly s) (hf : Poly f) :
    Poly (fun a => fixedBits' (s a) (f a)) :=
  Automatic.Poly.comp poly_fixedBits' (Automatic.Poly.pair hs hf)
@[fun_prop] theorem poly_digits_comp {Q : α → ℕ} {f g : α → List Bool} (hQ : Poly Q) (hf : Poly f)
    (hg : Poly g) : Poly (fun a => digits (Q a) (f a) (g a)) :=
  Automatic.Poly.comp (f := fun x : ℕ × (List Bool × List Bool) => digits x.1 x.2.1 x.2.2)
    (g := fun a => (Q a, (f a, g a))) poly_digits
    (Automatic.Poly.pair hQ (Automatic.Poly.pair hf hg))
@[fun_prop] theorem poly_labels_comp {Q : α → ℕ} {r : α → List ℕ} {rows : α → List (List ℕ)}
    {b : α → List ℕ} (hQ : Poly Q) (hr : Poly r) (hrows : Poly rows) (hb : Poly b) :
    Poly (fun a => labels (Q a) (r a) (rows a) (b a)) :=
  Automatic.Poly.comp
    (f := fun x : ℕ × (List ℕ × (List (List ℕ) × List ℕ)) => labels x.1 x.2.1 x.2.2.1 x.2.2.2)
    (g := fun a => (Q a, (r a, (rows a, b a)))) poly_labels
    (Automatic.Poly.pair hQ (Automatic.Poly.pair hr (Automatic.Poly.pair hrows hb)))
@[fun_prop] theorem poly_getD {β : Type} [Coding β] (d : β) {xs : α → List β} {i : α → ℕ}
    (hx : Poly xs) (hi : Poly i) : Poly (fun a => (xs a).getD (i a) d) := by
  simp only [List.getD_eq_getElem?_getD]
  exact Automatic.Poly.list_getD_comp d hx hi
@[fun_prop] theorem poly_eval_comp (p : ℕ[X]) {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => p.eval (f a)) := Automatic.Poly.comp (poly_eval p) hf
@[fun_prop] theorem poly_ext_comp {F : List Bool → List Bool} (hF : Poly F) {f : α → List Bool}
    (hf : Poly f) : Poly (fun a => F (f a)) := Automatic.Poly.comp hF hf

theorem poly_blockGuess (Sf : Str → Str) (hSf : Poly Sf) :
    Poly (fun x : ℕ × ℕ × List Bool × List Bool × List Bool × List (List Bool) × List ℕ ×
        List Bool × List Bool => blockGuess Sf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2) := by
  unfold blockGuess
  fun_prop

@[fun_prop] theorem poly_blockGuess_comp (Sf : Str → Str) (hSf : Poly Sf)
    {Q P : α → ℕ} {kl ns ml : α → List Bool} {rows : α → List (List Bool)} {b : α → List ℕ}
    {R c : α → List Bool} (h1 : Poly Q) (h2 : Poly P) (h3 : Poly kl) (h4 : Poly ns)
    (h4' : Poly ml) (h5 : Poly rows) (h6 : Poly b) (h7 : Poly R) (h8 : Poly c) :
    Poly (fun a => blockGuess Sf (Q a) (P a) (kl a) (ns a) (ml a) (rows a) (b a) (R a) (c a)) :=
  Automatic.Poly.comp
    (f := fun x : ℕ × ℕ × List Bool × List Bool × List Bool × List (List Bool) × List ℕ ×
        List Bool × List Bool => blockGuess Sf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)
    (g := fun a => (Q a, P a, kl a, ns a, ml a, rows a, b a, R a, c a)) (poly_blockGuess Sf hSf)
    (by fun_prop)

@[fun_prop] theorem poly_nat_beq : Poly (fun x : ℕ × ℕ => x.1 == x.2) :=
  ⟨PolyProgram.natEQ.congr _ (fun x => by by_cases h : x.1 = x.2 <;> simp [h])⟩

theorem poly_bitOf (Sf Mq Mm : Str → Str) (hSf : Poly Sf) (hMq : Poly Mq) (hMm : Poly Mm)
    (pS pL : ℕ[X]) : Poly (bitOf Sf Mq Mm pS pL) := by
  unfold bitOf
  fun_prop

theorem poly_Dfun (Sf Mq Mm : Str → Str) (hSf : Poly Sf) (hMq : Poly Mq) (hMm : Poly Mm)
    (pS pL : ℕ[X]) : Poly (Dfun Sf Mq Mm pS pL) := by
  have := poly_bitOf Sf Mq Mm hSf hMq hMm pS pL
  unfold Dfun
  fun_prop

end CityLWE.Mach

end S_Mach_PolyAll

-- ===== Mach/Correct1 =====
section S_Mach_Correct1

set_option autoImplicit false
open OAI.MetricKMedian.Binary

namespace CityLWE.Mach
open BeyondDS QAlgorithms.Complexity PPSLattice CityLWE CityLWE.Agree

lemma untupAux_selfDelim (w rest cur : List Bool) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
      have h : selfDelim (b :: w) ++ rest = b :: b :: (selfDelim w ++ rest) := by
        simp [selfDelim]
      rw [h, untupAux, if_pos rfl, ih]
      simp

lemma untup_tup : ∀ ws : List (List Bool), untup (tup ws) = ws
  | [] => by simp [untup, tup, untupAux]
  | w :: ws => by
      have h : tup (w :: ws) = selfDelim w ++ tup ws := by simp [tup]
      rw [untup, h, untupAux_selfDelim]
      simp only [List.reverse_nil, List.nil_append]
      rw [← untup, untup_tup ws]

lemma findIdx_encNat : ∀ x : ℕ, (encNat x).findIdx (fun b => !b) = x
  | 0 => by simp [encNat]
  | x + 1 => by
      have h : encNat (x + 1) = true :: encNat x := by simp [encNat, List.replicate_succ]
      rw [h, List.findIdx_cons]
      simp [findIdx_encNat x]

lemma ones_encNat (x : ℕ) : ones (encNat x) = List.replicate x true := by
  rw [ones, findIdx_encNat, encNat, List.take_left' (by simp)]

lemma value_eq_bitsVal : ∀ w : List Bool, Word.value w = bitsVal w
  | [] => rfl
  | b :: w => by rw [Word.value_cons, bitsVal_cons, value_eq_bitsVal w]

lemma clog_eq_size (q : ℕ) (hq : 1 ≤ q) : Nat.clog 2 q = (q - 1).size := by
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
    have := Nat.lt_size_self (q - 1)
    omega
  · apply Nat.size_le.mpr
    have := Nat.le_pow_clog (by norm_num : 1 < 2) q
    omega

lemma testBit_eq_bits (x : ℕ) : ∀ i : ℕ, x.testBit i = (x.bits)[i]?.getD false := by
  induction x using Nat.binaryRec' with
  | zero => intro i; simp
  | bit b x hx ih =>
      intro i
      rw [Nat.bits_append_bit x b hx]
      cases i with
      | zero => simp
      | succ i => simp [Nat.testBit_bit_succ, ih]

lemma fixedBits'_eq (kl : List Bool) (w x : ℕ) (h : kl.length = w) :
    fixedBits' kl x = AvoidPlast.fixedBits w x := by
  simp only [fixedBits', AvoidPlast.fixedBits, h]
  exact List.map_congr_left fun i _ => (testBit_eq_bits x i).symm

lemma chunkL_flatten (w : ℕ) (cl : List Bool) (L : List (List Bool)) (h : cl.length = L.length)
    (hL : ∀ l ∈ L, l.length = w) : chunkL cl w L.flatten = L := by
  apply List.ext_getElem
  · simp [chunkL, h]
  · intro j h1 h2
    simp only [chunkL, List.getElem_map, List.getElem_range]
    exact chunk_take_drop w L j hL h2

lemma zip_ofFn {α β : Type} {k : ℕ} (f : Fin k → α) (g : Fin k → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp

lemma encVec_length (q : ℕ) {k : ℕ} (v : Fin k → ZMod q) :
    (encVec q v).length = k * Nat.clog 2 q := by
  simp [encVec, fixedBits_length, List.sum_ofFn]

lemma chunk_encVec (q : ℕ) [NeZero q] {k : ℕ} (v : Fin k → ZMod q) (cl : List Bool)
    (h : cl.length = k) :
    (chunkL cl (Nat.clog 2 q) (encVec q v)).map Word.value = List.ofFn (fun j => (v j).val) := by
  rw [encVec, chunkL_flatten _ cl _ (by simp [h]) (by simp [fixedBits_length]), List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply, value_eq_bitsVal]
  exact bitsVal_fixedBits _ _ (lt_of_lt_of_le (ZMod.val_lt _) (Nat.le_pow_clog (by norm_num) q))

lemma chunk_encMat (q : ℕ) {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod q)) (cl : List Bool)
    (h : cl.length = n) :
    chunkL cl (k * Nat.clog 2 q) (encMat q A) = List.ofFn (fun i => encVec q (A i)) := by
  rw [encMat, chunkL_flatten _ cl _ (by simp [h]) (by simp [encVec_length])]

lemma encVec_split (q m : ℕ) (v : Fin (m + m) → ZMod q) :
    encVec q v = encVec q (fun j => v (Fin.castAdd m j)) ++ encVec q (fun j => v (Fin.natAdd m j)) := by
  simp only [encVec, List.ofFn_add, List.flatten_append]
  rfl

lemma digits_fold (Q : ℕ) : ∀ (ns : List Bool) (x : ℕ) (acc : List ℕ),
    (ns.foldl (fun s _ => (s.1 / Q, s.2 ++ [s.1 % Q])) (x, acc)).2 =
      acc ++ (List.range ns.length).map (fun i => x / Q ^ i % Q)
  | [], x, acc => by simp
  | _ :: ns, x, acc => by
      rw [List.foldl_cons, digits_fold Q ns (x / Q) (acc ++ [x % Q])]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        pow_zero, Nat.div_one, List.append_assoc, List.singleton_append]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]

lemma digits_spec (q n : ℕ) [NeZero q] (R : List Bool) :
    digits q (List.replicate n true) R = List.ofFn (fun i => (maskOf q n R i).val) := by
  rw [digits, digits_fold]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [maskOf, ZMod.val_natCast, value_eq_bitsVal]

lemma labStep_ofFn (q : ℕ) [NeZero q] {m : ℕ} (u a : Fin m → ZMod q) (r : ZMod q) :
    labStep (q - 1) (List.ofFn fun j => (u j).val) (r.val, List.ofFn fun j => (a j).val) =
      List.ofFn (fun j => (u j + r * a j).val) := by
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [labStep, zip_ofFn, List.map_ofFn, hq]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]

lemma labFold_spec (q : ℕ) [NeZero q] {m : ℕ} : ∀ (n : ℕ) (r : Fin n → ZMod q)
    (A : Fin n → Fin m → ZMod q) (u : Fin m → ZMod q),
    (List.ofFn (fun i => ((r i).val, List.ofFn fun j => (A i j).val))).foldl (labStep (q - 1))
        (List.ofFn fun j => (u j).val) =
      List.ofFn (fun j => (u j + ∑ i, r i * A i j).val)
  | 0, r, A, u => by simp
  | n + 1, r, A, u => by
      rw [List.ofFn_succ, List.foldl_cons, labStep_ofFn,
        labFold_spec q n (fun i => r i.succ) (fun i => A i.succ) (fun j => u j + r 0 * A 0 j)]
      congr 1
      funext j
      rw [Fin.sum_univ_succ, add_assoc]

lemma labels_spec (q : ℕ) [NeZero q] {n m : ℕ} (r : Vec q n) (A : Mat q n m) (u : Vec q m) :
    labels (q - 1) (List.ofFn fun i => (r i).val) (List.ofFn fun i => List.ofFn fun j => (A i j).val)
        (List.ofFn fun j => (u j).val) =
      List.ofFn (fun j => (rhs A r u j).val) := by
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne q))
  have hb : (List.ofFn fun j => (u j).val).map (· % (q - 1 + 1)) = List.ofFn fun j => (u j).val := by
    rw [List.map_ofFn, hq]
    congr 1
    funext j
    exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  rw [labels, hb, zip_ofFn]
  refine (labFold_spec q n r (fun i j => A i j) u).trans ?_
  congr 1
  funext j
  rw [rhs, add_comm]

end CityLWE.Mach

end S_Mach_Correct1

-- ===== Mach/Correct2 =====
section S_Mach_Correct2

set_option autoImplicit false
open OAI.MetricKMedian.Binary

namespace CityLWE.Mach
open BeyondDS QAlgorithms.Complexity PPSLattice CityLWE CityLWE.Agree

lemma bits_len (q : ℕ) (hq : 1 ≤ q) : (Nat.bits (q - 1)).length = Nat.clog 2 q := by
  rw [Nat.size_eq_bits_len, clog_eq_size q hq]

/-- The solver's truncated reply in one block. -/
def replyOf (Sf : Str → Str) (q n m P : ℕ) (A' : Mat q n m) (b' : Vec q m) (r : Vec q n)
    (c : List Bool) : Str :=
  ((untup (Sf (tup [encNat n, [], tup [encMat q A', encVec q (rhs A' r b')], c]))).getD 1 []).take P

lemma maskedGuess_replyOf (Sf : Str → Str) (q n m P : ℕ) (A' : Mat q n m) (b' : Vec q m)
    (r : Vec q n) (c : List Bool) :
    maskedGuess q n m P Sf A' b' r c =
      (fun j : Fin n => ((bitsVal (((replyOf Sf q n m P A' b' r c).drop
        ((j : ℕ) * Nat.clog 2 q)).take (Nat.clog 2 q)) : ℕ) : ZMod q)) - r := rfl

lemma blockGuess_spec (Sf : Str → Str) (q n m P : ℕ) (hq : 2 ≤ q) (A' : Mat q n m) (b' : Vec q m)
    (R c ml : List Bool) (hml : ml.length = m) :
    blockGuess Sf q P (Nat.bits (q - 1)) (List.replicate n true) ml
        (List.ofFn fun i => encVec q (A' i)) (List.ofFn fun j => (b' j).val) R c =
      (List.ofFn (fun j : Fin n => bitsVal (((replyOf Sf q n m P A' b' (maskOf q n R) c).drop
            ((j : ℕ) * Nat.clog 2 q)).take (Nat.clog 2 q))),
        List.ofFn fun i => (maskOf q n R i).val) := by
  haveI : NeZero q := ⟨by omega⟩
  have hk := bits_len q (by omega)
  have hrows : (List.ofFn fun i => encVec q (A' i)).map
      (fun row => (chunkL ml (Nat.bits (q - 1)).length row).map Word.value) =
      List.ofFn fun i => List.ofFn fun j => (A' i j).val := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, hk]
    exact chunk_encVec q (A' i) ml hml
  have hlab : (List.ofFn fun j => (rhs A' (maskOf q n R) b' j).val).flatMap
      (fixedBits' (Nat.bits (q - 1))) = encVec q (rhs A' (maskOf q n R) b') := by
    rw [List.flatMap_def, List.map_ofFn, encVec]
    congr 2
    funext j
    exact fixedBits'_eq _ _ _ hk
  unfold blockGuess
  simp only []
  rw [digits_spec, hrows, labels_spec, hlab]
  refine Prod.ext ?_ rfl
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, value_eq_bitsVal, hk]
    rfl

lemma all_spec (q n : ℕ) [NeZero q] (D1 D2 : Fin n → ℕ) (r1 r2 : Vec q n) :
    (((List.ofFn D1).zip (List.ofFn fun i => (r2 i).val)).zip
        ((List.ofFn D2).zip (List.ofFn fun i => (r1 i).val))).all
        (fun x => (x.1.1 + x.1.2) % q == (x.2.1 + x.2.2) % q) =
      decide ((fun j => ((D1 j : ℕ) : ZMod q)) - r1 = (fun j => ((D2 j : ℕ) : ZMod q)) - r2) := by
  rw [zip_ofFn, zip_ofFn, zip_ofFn]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, funext_iff]
  simp only [List.mem_ofFn, beq_iff_eq, Pi.sub_apply]
  constructor
  · intro h j
    have hj := h _ ⟨j, rfl⟩
    simp only at hj
    rw [sub_eq_sub_iff_add_eq_add]
    have := (ZMod.natCast_eq_natCast_iff' (D1 j + (r2 j).val) (D2 j + (r1 j).val) q).mpr hj
    push_cast [ZMod.natCast_zmod_val] at this
    exact this
  · rintro h x ⟨j, rfl⟩
    have hj := h j
    rw [sub_eq_sub_iff_add_eq_add] at hj
    apply (ZMod.natCast_eq_natCast_iff' _ _ q).mp
    push_cast [ZMod.natCast_zmod_val]
    exact hj

end CityLWE.Mach

end S_Mach_Correct2

-- ===== Mach/Correct3 =====
section S_Mach_Correct3

set_option autoImplicit false
open OAI.MetricKMedian.Binary
open Polynomial

namespace CityLWE.Mach
open BeyondDS QAlgorithms.Complexity PPSLattice CityLWE CityLWE.Agree

lemma rows_take (q n m : ℕ) (A : Mat q n (m + m)) :
    (List.ofFn fun i => encVec q (A i)).map (fun row => row.take (m * Nat.clog 2 q)) =
      List.ofFn fun i => encVec q (colL A i) := by
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [encVec_split, List.take_left' (by rw [encVec_length])]
  rfl

lemma rows_drop (q n m : ℕ) (A : Mat q n (m + m)) :
    (List.ofFn fun i => encVec q (A i)).map (fun row => row.drop (m * Nat.clog 2 q)) =
      List.ofFn fun i => encVec q (colR A i) := by
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [encVec_split, List.drop_left' (by rw [encVec_length])]
  rfl

lemma vals_take (q m : ℕ) (b : Vec q (m + m)) :
    (List.ofFn fun j => (b j).val).take m = List.ofFn fun j => (vecL b j).val := by
  rw [List.ofFn_add, List.take_left' (by simp)]
  rfl

lemma vals_drop (q m : ℕ) (b : Vec q (m + m)) :
    (List.ofFn fun j => (b j).val).drop m = List.ofFn fun j => (vecR b j).val := by
  rw [List.ofFn_add, List.drop_left' (by simp)]
  rfl

theorem bitOf_spec (Sf Mq Mm : Str → Str) (pS pL : ℕ[X]) (q n m : ℕ) (hq : 2 ≤ q)
    (hMq : Mq (encNat n) = encNat q) (hMm : Mm (encNat n) = encNat m)
    (A : Mat q n (m + m)) (b : Vec q (m + m)) (c : List Bool) :
    bitOf Sf Mq Mm pS pL (tup [encNat n, [], tup [encMat q A, encVec q b], c]) =
      agreeBit q n m (pS.eval n) (pL.eval n) Sf A b c := by
  haveI : NeZero q := ⟨by omega⟩
  have hk := bits_len q (by omega)
  have hen : List.replicate n true ++ [false] = encNat n := rfl
  unfold bitOf
  simp only [untup_tup, List.getD_cons_zero, List.getD_cons_succ, ones_encNat, hen, hMq, hMm,
    List.length_replicate, show ¬ q ≤ 1 by omega, if_false, hk]
  rw [chunk_encMat q A _ (by simp), chunk_encVec q b _ (by simp), rows_take, rows_drop,
    vals_take, vals_drop]
  rw [blockGuess_spec Sf q n m _ hq (colL A) (vecL b) _ _ _ (by simp),
    blockGuess_spec Sf q n m _ hq (colR A) (vecR b) _ _ _ (by simp)]
  simp only []
  rw [all_spec, agreeBit, maskedGuess_replyOf, maskedGuess_replyOf]

end CityLWE.Mach

end S_Mach_Correct3

-- ===== Mach/Final =====
section S_Mach_Final

set_option autoImplicit false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

namespace CityLWE.Mach
open BeyondDS QAlgorithms.Complexity PPSLattice CityLWE

theorem toPoly (F : Str → Str) (h : PolyTimeComputable F) : Automatic.Poly F := by
  obtain ⟨P⟩ := CityLWE.BoolSim.polyProgram_of_tm2 id id F h
  exact ⟨((BooleanLists.unpackProgram.comp P).comp BooleanLists.packProgram).congr F
    (fun _ => rfl)⟩

theorem ofPoly (F : Str → Str) (h : Automatic.Poly F) : PolyTimeComputable F :=
  ⟨(((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).congr F
    (fun _ => rfl)).stock⟩

lemma encNat_add (x y : ℕ) :
    ones (encNat x) ++ ones (encNat y) ++ [false] = encNat (x + y) := by
  rw [ones_encNat, ones_encNat, encNat, List.replicate_add]

lemma map_uniform_eq {E K' : ℕ} (h : E = K') [Nonempty (Fin E → Bool)]
    (F : ℕ → List Bool → Bool) (G : List Bool → Bool) (hFG : ∀ w, F E w = G w) :
    (PMF.uniformOfFintype (Fin E → Bool)).map (fun c => F E (List.ofFn c)) =
      (PMF.uniformOfFintype (Fin K' → Bool)).map (G ∘ List.ofFn) := by
  subst h
  congr 1
  funext c
  exact hFG _

theorem agreement_machine (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (m : ℕ → ℕ) (hm : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n)))
    (S : RestrictedDec.Adversary) (hS : S.Valid) :
    PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n + m n)) ∧
    ∃ L : ℕ → ℕ, (∀ n, q n ^ n * 2 ^ n ≤ 2 ^ L n) ∧
    ∃ D : RestrictedDec.Adversary, D.Valid ∧
      ∀ n (views : PMF (Transcript (q n) n (m n + m n))),
        decisionAccept (q n) n (m n + m n) n D views =
          agreeAccept (q n) n (m n) (S.p.eval n) (L n) S.f views := by
  obtain ⟨Mq, hMqP, hMq⟩ := hq_time
  obtain ⟨Mm, hMmP, hMm⟩ := hm
  obtain ⟨c, k, hck⟩ := hq_poly
  have pMq := toPoly Mq hMqP
  have pMm := toPoly Mm hMmP
  have pSf := toPoly S.f hS
  refine ⟨⟨fun w => ones (Mm w) ++ ones (Mm w) ++ [false], ofPoly _ (by fun_prop), fun n => ?_⟩,
    ?_⟩
  · simp only [hMm n]
    exact encNat_add (m n) (m n)
  let pL : ℕ[X] := X * (C c * (X + 1) ^ k + 1) + 1
  have hpL : ∀ n, pL.eval n = n * (c * (n + 1) ^ k + 1) + 1 := fun n => by
    simp [pL]
  refine ⟨fun n => pL.eval n, fun n => ?_, ?_⟩
  · show q n ^ n * 2 ^ n ≤ 2 ^ (pL.eval n)
    rw [hpL]
    have h1 : q n ≤ 2 ^ (c * (n + 1) ^ k) :=
      le_trans (hck n) (Nat.lt_two_pow_self).le
    calc q n ^ n * 2 ^ n ≤ (2 ^ (c * (n + 1) ^ k)) ^ n * 2 ^ n :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 n)
      _ = 2 ^ (n * (c * (n + 1) ^ k + 1)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (n * (c * (n + 1) ^ k + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨⟨Dfun S.f Mq Mm S.p pL, 2 * S.p + 2 * pL⟩,
    ofPoly _ (poly_Dfun S.f Mq Mm pSf pMq pMm S.p pL), fun n views => ?_⟩
  have hK : (2 * S.p + 2 * pL).eval n = 2 * S.p.eval n + 2 * pL.eval n := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  have hK1 : 1 ≤ 2 * S.p.eval n + 2 * pL.eval n := by rw [hpL]; omega
  unfold decisionAccept agreeAccept
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg views.bind (funext fun ab => ?_))
  show _ = PMF.map (agreeBit (q n) n (m n) (eval n S.p) (pL.eval n) S.f ab.1 ab.2)
    (coinLaw (2 * eval n S.p + 2 * pL.eval n))
  simp only [RestrictedDec.Adversary.activate, coinLaw, PMF.map_comp]
  refine map_uniform_eq hK (fun E w => (((untup (Dfun S.f Mq Mm S.p pL
    (tup [encNat n, [], tup [encMat (q n) ab.1, encVec (q n) ab.2], w]))).getD 1 []).take E).headD
      false) _ (fun w => ?_)
  simp only [Dfun, untup_tup, List.getD_cons_succ, List.getD_cons_zero]
  rw [hK, List.take_of_length_le (by simp; omega), List.headD_cons,
    bitOf_spec S.f Mq Mm S.p pL (q n) n (m n) (hq_prime n).two_le (hMq n) (hMm n)]

end CityLWE.Mach

end S_Mach_Final

-- ===== RMach/Defs =====
section S_RMach_Defs

set_option autoImplicit false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

namespace CityLWE.RMach
open BeyondDS QAlgorithms.Complexity CityLWE.Mach

/-! ### Unary strings of polynomial length -/

/-- A unary string of length `p(|u|)`. -/
def unaryP (p : ℕ[X]) (u : List Bool) : List Bool := List.replicate (p.eval u.length) true

lemma flatMap_const_replicate {β : Type} (l : List β) (a : ℕ) :
    (l.flatMap fun _ => List.replicate a true) = List.replicate (l.length * a) true := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.flatMap_cons, ih, ← List.replicate_add, List.length_cons]
      congr 1; ring

lemma poly_unary_pow (k : ℕ) :
    Poly (fun u : List Bool => List.replicate (u.length ^ k) true) := by
  induction k with
  | zero =>
      simp only [pow_zero]
      exact Automatic.Poly.const _
  | succ k ih =>
      have h : (fun u : List Bool => List.replicate (u.length ^ (k + 1)) true) =
          fun u => u.flatMap (fun _ => List.replicate (u.length ^ k) true) := by
        funext u
        rw [flatMap_const_replicate, pow_succ', ]
      rw [h]
      exact Automatic.Poly.list_flatMap (f := fun (u : List Bool) (_ : Bool) => List.replicate (u.length ^ k) true)
        (Automatic.Poly.comp ih Automatic.Poly.fst) Automatic.Poly.identity

theorem poly_unaryP (p : ℕ[X]) : Poly (unaryP p) := by
  unfold unaryP
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
      have h : (fun u : List Bool => List.replicate ((p + r).eval u.length) true) =
          fun u => List.replicate (p.eval u.length) true ++ List.replicate (r.eval u.length) true := by
        funext u; rw [Polynomial.eval_add, List.replicate_add]
      rw [h]
      exact Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair hp hr)
  | monomial k c =>
      have h : (fun u : List Bool => List.replicate ((monomial k c).eval u.length) true) =
          fun u : List Bool => (List.range c).flatMap (fun _ => List.replicate (u.length ^ k) true) := by
        funext u
        rw [flatMap_const_replicate, Polynomial.eval_monomial, List.length_range]
      rw [h]
      exact Automatic.Poly.list_flatMap (f := fun (u : List Bool) (_ : ℕ) => List.replicate (u.length ^ k) true)
        (Automatic.Poly.comp (poly_unary_pow k) Automatic.Poly.fst) (Automatic.Poly.const _)

@[fun_prop] theorem poly_unaryP_comp {α : Type} [Coding α] (p : ℕ[X]) {f : α → List Bool}
    (hf : Poly f) : Poly (fun a => unaryP p (f a)) := Automatic.Poly.comp (poly_unaryP p) hf

/-! ### The recovery algorithm on decoded data -/

/-- The shift residues of one run, read from blocks of `Lb` bits of its coins. -/
def shiftRes (Q Lb : ℕ) (mo rc : List Bool) : List ℕ :=
  (List.range mo.length).map (fun c => Word.value ((rc.drop (c * Lb)).take Lb) % Q)

/-- Rows after planting: row `i` gets `l` added modulo `Q` (no row when `i ≥ #rows`). -/
def trRows (Q i : ℕ) (rows : List (List ℕ)) (l : List ℕ) : List (List ℕ) :=
  ((List.range rows.length).zip rows).map (fun p =>
    if p.1 = i then (p.2.zip l).map (fun x => (x.1 + x.2) % Q) else p.2)

/-- Labels after planting: `b + l·k` modulo `Q`. -/
def trLabels (Q k : ℕ) (b l : List ℕ) : List ℕ :=
  (b.zip l).map (fun x => (x.1 + x.2 * k) % Q)

/-- Encoding rows of residues as `encMat` does. -/
def encRows (kl : List Bool) (rows : List (List ℕ)) : List Bool :=
  (rows.map (fun row => row.flatMap (fixedBits' kl))).flatten

/-- Encoding residues as `encVec` does. -/
def encLab (kl : List Bool) (b : List ℕ) : List Bool := b.flatMap (fixedBits' kl)

/-- The coins of run `r` with `R` coins per run. -/
def runC (R r : ℕ) (coins : List Bool) : List Bool := (coins.drop (r * R)).take R

/-- The bit returned by one activation of `D` on an input. -/
def distOut (Df : Str → Str) (P : ℕ) (inp : List Bool) : Bool :=
  (((untup (Df inp)).getD 1 []).take P).head?.getD false

/-- The input of `D` for one run. -/
def runInput (Q Lb i k j : ℕ) (ns kl mo : List Bool) (rowsV : List (List ℕ)) (bv : List ℕ)
    (rc : List Bool) : List Bool :=
  tup [ns ++ [false], [],
    tup [encRows kl (trRows Q i (rowsV.map (fun row => (row.drop (j * mo.length)).take mo.length))
        (shiftRes Q Lb mo rc)),
      encLab kl (trLabels Q k ((bv.drop (j * mo.length)).take mo.length) (shiftRes Q Lb mo rc))],
    rc.drop (mo.length * Lb)]

/-- One run of test `u` (planting into row `i` with factor `k`): the bit `D` returns. -/
def runBitM (Df : Str → Str) (P Q Lb T i k u j : ℕ) (ns kl mo : List Bool)
    (rowsV : List (List ℕ)) (bv : List ℕ) (coins : List Bool) : Bool :=
  distOut Df P (runInput Q Lb i k j ns kl mo rowsV bv
    (runC (mo.length * Lb + P) (u * T + j) coins))

/-- The number of accepting runs of test `u`. -/
def countM (Df : Str → Str) (P Q Lb i k u : ℕ) (TU ns kl mo : List Bool)
    (rowsV : List (List ℕ)) (bv : List ℕ) (coins : List Bool) : ℕ :=
  ((List.range TU.length).filter (fun j =>
    runBitM Df P Q Lb TU.length i k u j ns kl mo rowsV bv coins)).length

/-- `|a - b|` on naturals. -/
def absd (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- The step function of the recovery adversary. -/
def recOut (Df Mq Mm : Str → Str) (pD pT pLb pQs pW : ℕ[X]) (w : List Bool) : List Bool :=
  let fs := untup w
  let ns := ones (fs.getD 0 [])
  let qo := ones (Mq (ns ++ [false]))
  let QU := if qo.length ≤ 1 then [true, true] else qo
  let Q := QU.length
  let mo := ones (Mm (ns ++ [false]))
  let kl := Nat.bits (Q - 1)
  let TU := unaryP pT ns
  let TMU := TU.flatMap (fun _ => mo)
  let Lb := pLb.eval ns.length
  let Qs := pQs.eval ns.length
  let P := pD.eval ns.length
  let W := pW.eval ns.length
  let inner := untup (fs.getD 2 [])
  let rowsV := (chunkL ns (TMU.length * kl.length) (inner.getD 0 [])).map
    (fun row => (chunkL TMU kl.length row).map Word.value)
  let bv := (chunkL TMU kl.length (inner.getD 1 [])).map Word.value
  let coins := fs.getD 3 []
  let cref := countM Df P Q Lb ns.length 1 (ns.length * Qs) TU ns kl mo rowsV bv coins
  ((List.range ns.length).map (fun i => (List.range QU.length).findIdx (fun k =>
      decide (TU.length < 4 * W *
        absd (countM Df P Q Lb i k (i * Qs + k) TU ns kl mo rowsV bv coins) cref)) % Q)).flatMap
    (fixedBits' kl)

/-- The step function: no state, and the recovered secret as the move. -/
def recStep (Df Mq Mm : Str → Str) (pD pT pLb pQs pW : ℕ[X]) (w : List Bool) : List Bool :=
  tup [[], recOut Df Mq Mm pD pT pLb pQs pW w]

/-! ### Polynomial time -/

variable {α : Type} [Coding α]

@[fun_prop] theorem poly_shiftRes :
    Poly (fun x : ℕ × ℕ × List Bool × List Bool => shiftRes x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold shiftRes; fun_prop

@[fun_prop] theorem poly_shiftRes_comp {Q Lb : α → ℕ} {mo rc : α → List Bool} (h1 : Poly Q)
    (h2 : Poly Lb) (h3 : Poly mo) (h4 : Poly rc) :
    Poly (fun a => shiftRes (Q a) (Lb a) (mo a) (rc a)) :=
  Automatic.Poly.comp (f := fun x : ℕ × ℕ × List Bool × List Bool => shiftRes x.1 x.2.1 x.2.2.1 x.2.2.2)
    (g := fun a => (Q a, Lb a, mo a, rc a)) poly_shiftRes (by fun_prop)

@[fun_prop] theorem poly_trRows :
    Poly (fun x : ℕ × ℕ × List (List ℕ) × List ℕ => trRows x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold trRows; fun_prop

@[fun_prop] theorem poly_trRows_comp {Q i : α → ℕ} {rows : α → List (List ℕ)} {l : α → List ℕ}
    (h1 : Poly Q) (h2 : Poly i) (h3 : Poly rows) (h4 : Poly l) :
    Poly (fun a => trRows (Q a) (i a) (rows a) (l a)) :=
  Automatic.Poly.comp (f := fun x : ℕ × ℕ × List (List ℕ) × List ℕ => trRows x.1 x.2.1 x.2.2.1 x.2.2.2)
    (g := fun a => (Q a, i a, rows a, l a)) poly_trRows (by fun_prop)

@[fun_prop] theorem poly_trLabels :
    Poly (fun x : ℕ × ℕ × List ℕ × List ℕ => trLabels x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold trLabels; fun_prop

@[fun_prop] theorem poly_trLabels_comp {Q k : α → ℕ} {b l : α → List ℕ}
    (h1 : Poly Q) (h2 : Poly k) (h3 : Poly b) (h4 : Poly l) :
    Poly (fun a => trLabels (Q a) (k a) (b a) (l a)) :=
  Automatic.Poly.comp (f := fun x : ℕ × ℕ × List ℕ × List ℕ => trLabels x.1 x.2.1 x.2.2.1 x.2.2.2)
    (g := fun a => (Q a, k a, b a, l a)) poly_trLabels (by fun_prop)

@[fun_prop] theorem poly_encRows : Poly (fun x : List Bool × List (List ℕ) => encRows x.1 x.2) := by
  unfold encRows; fun_prop

@[fun_prop] theorem poly_encRows_comp {kl : α → List Bool} {rows : α → List (List ℕ)}
    (h1 : Poly kl) (h2 : Poly rows) : Poly (fun a => encRows (kl a) (rows a)) :=
  Automatic.Poly.comp (f := fun x : List Bool × List (List ℕ) => encRows x.1 x.2)
    (g := fun a => (kl a, rows a)) poly_encRows (Automatic.Poly.pair h1 h2)

@[fun_prop] theorem poly_encLab : Poly (fun x : List Bool × List ℕ => encLab x.1 x.2) := by
  unfold encLab; fun_prop

@[fun_prop] theorem poly_encLab_comp {kl : α → List Bool} {b : α → List ℕ}
    (h1 : Poly kl) (h2 : Poly b) : Poly (fun a => encLab (kl a) (b a)) :=
  Automatic.Poly.comp (f := fun x : List Bool × List ℕ => encLab x.1 x.2)
    (g := fun a => (kl a, b a)) poly_encLab (Automatic.Poly.pair h1 h2)

@[fun_prop] theorem poly_absd : Poly (fun x : ℕ × ℕ => absd x.1 x.2) := by
  unfold absd; fun_prop

@[fun_prop] theorem poly_absd_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => absd (f a) (g a)) :=
  Automatic.Poly.comp (f := fun x : ℕ × ℕ => absd x.1 x.2) (g := fun a => (f a, g a)) poly_absd
    (Automatic.Poly.pair hf hg)

theorem poly_runBitM (Df : Str → Str) (hDf : Poly Df) :
    Poly (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool × List Bool × List Bool ×
        List (List ℕ) × List ℕ × List Bool =>
      runBitM Df x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
  unfold runBitM distOut runInput runC
  fun_prop

@[fun_prop] theorem poly_runBitM_comp (Df : Str → Str) (hDf : Poly Df)
    {P Q Lb T i k u j : α → ℕ} {ns kl mo : α → List Bool} {rowsV : α → List (List ℕ)}
    {bv : α → List ℕ} {coins : α → List Bool}
    (h1 : Poly P) (h2 : Poly Q) (h3 : Poly Lb) (h4 : Poly T) (h5 : Poly i) (h6 : Poly k)
    (h7 : Poly u) (h8 : Poly j) (h9 : Poly ns) (h10 : Poly kl) (h11 : Poly mo) (h12 : Poly rowsV)
    (h13 : Poly bv) (h14 : Poly coins) :
    Poly (fun a => runBitM Df (P a) (Q a) (Lb a) (T a) (i a) (k a) (u a) (j a) (ns a) (kl a)
      (mo a) (rowsV a) (bv a) (coins a)) :=
  Automatic.Poly.comp
    (f := fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool × List Bool × List Bool ×
        List (List ℕ) × List ℕ × List Bool =>
      runBitM Df x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (g := fun a => (P a, Q a, Lb a, T a, i a, k a, u a, j a, ns a, kl a, mo a, rowsV a, bv a,
      coins a)) (poly_runBitM Df hDf) (by fun_prop)

theorem poly_countM (Df : Str → Str) (hDf : Poly Df) :
    Poly (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ×
        List (List ℕ) × List ℕ × List Bool =>
      countM Df x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2) := by
  unfold countM
  fun_prop

@[fun_prop] theorem poly_countM_comp (Df : Str → Str) (hDf : Poly Df)
    {P Q Lb i k u : α → ℕ} {TU ns kl mo : α → List Bool} {rowsV : α → List (List ℕ)}
    {bv : α → List ℕ} {coins : α → List Bool}
    (h1 : Poly P) (h2 : Poly Q) (h3 : Poly Lb) (h5 : Poly i) (h6 : Poly k)
    (h7 : Poly u) (h8 : Poly TU) (h9 : Poly ns) (h10 : Poly kl) (h11 : Poly mo) (h12 : Poly rowsV)
    (h13 : Poly bv) (h14 : Poly coins) :
    Poly (fun a => countM Df (P a) (Q a) (Lb a) (i a) (k a) (u a) (TU a) (ns a) (kl a)
      (mo a) (rowsV a) (bv a) (coins a)) :=
  Automatic.Poly.comp
    (f := fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ×
        List (List ℕ) × List ℕ × List Bool =>
      countM Df x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2)
    (g := fun a => (P a, Q a, Lb a, i a, k a, u a, TU a, ns a, kl a, mo a, rowsV a, bv a,
      coins a)) (poly_countM Df hDf) (by fun_prop)

theorem poly_recStep (Df Mq Mm : Str → Str) (hDf : Poly Df) (hMq : Poly Mq) (hMm : Poly Mm)
    (pD pT pLb pQs pW : ℕ[X]) : Poly (recStep Df Mq Mm pD pT pLb pQs pW) := by
  unfold recStep recOut
  fun_prop

end CityLWE.RMach

end S_RMach_Defs

-- ===== RMach/Spec =====
section S_RMach_Spec

set_option autoImplicit false
open OAI.MetricKMedian.Binary
open Polynomial

namespace CityLWE.RMach
open BeyondDS QAlgorithms.Complexity PPSLattice CityLWE CityLWE.Mach CityLWE.Agree

/-! ### List lemmas -/

lemma range_map_ofFn {β : Type} (k : ℕ) (g : ℕ → β) :
    (List.range k).map g = List.ofFn (fun i : Fin k => g i) := by
  apply List.ext_getElem <;> simp

lemma range_eq_ofFn (k : ℕ) : List.range k = List.ofFn (fun i : Fin k => (i : ℕ)) := by
  apply List.ext_getElem <;> simp

lemma block_ofFn {β : Type} (T m : ℕ) (f : Fin (T * m) → β) (j : Fin T) :
    ((List.ofFn f).drop ((j : ℕ) * m)).take m = List.ofFn (fun c : Fin m => f (finProdFinEquiv (j, c))) := by
  have hj := j.isLt
  have hle : (j : ℕ) * m + m ≤ T * m := by
    have : (j : ℕ) * m + m = (j + 1) * m := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hj
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]; omega
  · intro c h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    ext
    simp [finProdFinEquiv]
    ring

lemma filter_range_length (T : ℕ) (p : ℕ → Bool) :
    ((List.range T).filter p).length = (Finset.univ.filter fun j : Fin T => p j = true).card := by
  rw [Finset.card_filter]
  induction T with
  | zero => simp
  | succ T ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      congr 1
      by_cases h : p T <;> simp [h]

lemma findIdx_mod (q : ℕ) (P : ℕ → Bool) :
    (List.range q).findIdx P % q = ((List.range q).find? P).getD 0 % q := by
  rw [List.find?_eq_getElem?_findIdx]
  have hle : (List.range q).findIdx P ≤ q := by
    simpa using (List.findIdx_le_length (p := P) (xs := List.range q))
  by_cases h : (List.range q).findIdx P < q
  · rw [List.getElem?_range h]; simp
  · have h' : (List.range q).findIdx P = q := by omega
    rw [List.getElem?_eq_none (by simp; omega), h']
    simp

lemma absd_eq (a b : ℕ) : absd a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  unfold absd; omega

/-! ### Decoding and encoding -/

lemma value_mod_eq (q : ℕ) (w : List Bool) : Word.value w % q = (bitsZq q w).val := by
  rw [bitsZq, ZMod.val_natCast, value_eq_bitsVal]

lemma shiftRes_spec (q m Lb : ℕ) (rc : List Bool) :
    shiftRes q Lb (List.replicate m true) rc = List.ofFn (fun c => (runShift q m Lb rc c).val) := by
  rw [shiftRes, List.length_replicate, range_map_ofFn]
  congr 1
  funext c
  rw [value_mod_eq]
  rfl

lemma trLabels_spec (q : ℕ) [NeZero q] (m k : ℕ) (b l : Vec q m) :
    trLabels q k (List.ofFn fun c => (b c).val) (List.ofFn fun c => (l c).val) =
      List.ofFn fun c => (b c + l c * (k : ZMod q)).val := by
  rw [trLabels, zip_ofFn, List.map_ofFn]
  congr 1
  funext c
  simp only [Function.comp_apply]
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod, Nat.add_mod_mod]

lemma trRows_spec (q : ℕ) [NeZero q] (n m i : ℕ) (B : Mat q n m) (l : Vec q m) :
    trRows q i (List.ofFn fun i' => List.ofFn fun c => (B i' c).val) (List.ofFn fun c => (l c).val) =
      List.ofFn fun i' : Fin n => List.ofFn fun c =>
        (B i' c + if (i' : ℕ) = i then l c else 0).val := by
  rw [trRows, List.length_ofFn, range_eq_ofFn, zip_ofFn, List.map_ofFn]
  congr 1
  funext i'
  simp only [Function.comp_apply]
  by_cases h : (i' : ℕ) = i
  · rw [if_pos h, zip_ofFn, List.map_ofFn]
    congr 1
    funext c
    simp only [Function.comp_apply, if_pos h]
    rw [ZMod.val_add]
  · rw [if_neg h]
    congr 1
    funext c
    simp [h]

lemma encLab_spec (q : ℕ) (m : ℕ) (v : Vec q m) :
    encLab (Nat.bits (q - 1)) (List.ofFn fun c => (v c).val) = encVec q v := by
  rw [encLab, encVec, List.flatMap_def, List.map_ofFn]
  congr 2
  funext c
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp [Nat.bits, fixedBits', AvoidPlast.fixedBits]
  · exact fixedBits'_eq _ _ _ (bits_len q hq)

lemma encRows_spec (q : ℕ) (n m : ℕ) (M : Mat q n m) :
    encRows (Nat.bits (q - 1)) (List.ofFn fun i => List.ofFn fun c => (M i c).val) = encMat q M := by
  rw [encRows, encMat, List.map_ofFn]
  congr 2
  funext i
  exact encLab_spec q m (M i)

end CityLWE.RMach

end S_RMach_Spec

-- ===== RMach/Spec2 =====
section S_RMach_Spec2

set_option autoImplicit false
open OAI.MetricKMedian.Binary
open Polynomial

namespace CityLWE.RMach
open BeyondDS QAlgorithms.Complexity PPSLattice CityLWE CityLWE.Mach CityLWE.Agree

section Runs
variable (q : ℕ) [NeZero q] (n m T Lb : ℕ) (D : RestrictedDec.Adversary)
  (A : Mat q n (T * m)) (b : Vec q (T * m)) (c : List Bool)

lemma rows_block (j : Fin T) :
    (List.ofFn fun i => List.ofFn fun c => (A i c).val).map
        (fun row => (row.drop ((j : ℕ) * m)).take m) =
      List.ofFn fun i => List.ofFn fun c => (blockA A j i c).val := by
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [block_ofFn T m (fun c => (A i c).val) j]
  rfl

lemma vals_block (j : Fin T) :
    ((List.ofFn fun c => (b c).val).drop ((j : ℕ) * m)).take m =
      List.ofFn fun c => (blockB b j c).val := by
  rw [block_ofFn T m (fun c => (b c).val) j]
  rfl

lemma distOut_eq (A' : Mat q n m) (b' : Vec q m) (dc : List Bool) :
    distOut D.f (D.p.eval n) (tup [List.replicate n true ++ [false], [],
      tup [encMat q A', encVec q b'], dc]) = distBit q n D A' b' dc := by
  rw [distOut, distBit, List.headD_eq_head?_getD]
  rfl

lemma runBitM_plant (i : Fin n) (k u : ℕ) (j : Fin T) :
    runBitM D.f (D.p.eval n) q Lb T i k u j (List.replicate n true) (Nat.bits (q - 1))
        (List.replicate m true) (List.ofFn fun i => List.ofFn fun c => (A i c).val)
        (List.ofFn fun c => (b c).val) c =
      runBit q n m Lb D (plant i (k : ZMod q)) (blockA A j) (blockB b j)
        (runCoins (m * Lb + D.p.eval n) (u * T + (j : ℕ)) c) := by
  set rc := runCoins (m * Lb + D.p.eval n) (u * T + (j : ℕ)) c with hrc
  have hrc' : runC ((List.replicate m true).length * Lb + D.p.eval n) (u * T + (j : ℕ)) c = rc := by
    rw [List.length_replicate]; rfl
  set l := runShift q m Lb rc with hl
  unfold runBitM runInput
  rw [hrc', List.length_replicate, rows_block, vals_block, shiftRes_spec, ← hl, trRows_spec,
    trLabels_spec]
  have hA : (List.ofFn fun i' : Fin n => List.ofFn fun c =>
      (blockA A j i' c + if (i' : ℕ) = (i : ℕ) then l c else 0).val) =
      List.ofFn fun i' => List.ofFn fun c => ((plant i (k : ZMod q) l (blockA A j) (blockB b j)).1 i' c).val := by
    congr 1; funext i'; congr 1; funext c
    simp only [plant, Matrix.of_apply, Fin.val_inj]
  have hb : (List.ofFn fun c => (blockB b j c + l c * (k : ZMod q)).val) =
      List.ofFn fun c => ((plant i (k : ZMod q) l (blockA A j) (blockB b j)).2 c).val := rfl
  rw [hA, hb, encRows_spec, encLab_spec, distOut_eq]
  rfl

lemma runBitM_smear (u : ℕ) (j : Fin T) :
    runBitM D.f (D.p.eval n) q Lb T n 1 u j (List.replicate n true) (Nat.bits (q - 1))
        (List.replicate m true) (List.ofFn fun i => List.ofFn fun c => (A i c).val)
        (List.ofFn fun c => (b c).val) c =
      runBit q n m Lb D smear (blockA A j) (blockB b j)
        (runCoins (m * Lb + D.p.eval n) (u * T + (j : ℕ)) c) := by
  set rc := runCoins (m * Lb + D.p.eval n) (u * T + (j : ℕ)) c with hrc
  have hrc' : runC ((List.replicate m true).length * Lb + D.p.eval n) (u * T + (j : ℕ)) c = rc := by
    rw [List.length_replicate]; rfl
  set l := runShift q m Lb rc with hl
  unfold runBitM runInput
  rw [hrc', List.length_replicate, rows_block, vals_block, shiftRes_spec, ← hl, trRows_spec,
    trLabels_spec]
  have hA : (List.ofFn fun i' : Fin n => List.ofFn fun c =>
      (blockA A j i' c + if (i' : ℕ) = n then l c else 0).val) =
      List.ofFn fun i' => List.ofFn fun c => ((smear l (blockA A j) (blockB b j)).1 i' c).val := by
    congr 1; funext i'; congr 1; funext c
    have : (i' : ℕ) ≠ n := ne_of_lt i'.isLt
    simp only [smear, if_neg this, add_zero]
  have hb : (List.ofFn fun c => (blockB b j c + l c * ((1 : ℕ) : ZMod q)).val) =
      List.ofFn fun c => ((smear l (blockA A j) (blockB b j)).2 c).val := by
    congr 1; funext c; simp [smear]
  rw [hA, hb, encRows_spec, encLab_spec, distOut_eq]
  rfl

lemma countM_plant (i : Fin n) (k u : ℕ) :
    countM D.f (D.p.eval n) q Lb i k u (List.replicate T true) (List.replicate n true)
        (Nat.bits (q - 1)) (List.replicate m true) (List.ofFn fun i => List.ofFn fun c => (A i c).val)
        (List.ofFn fun c => (b c).val) c =
      testCount q n m T Lb D (plant i (k : ZMod q)) u A b c := by
  unfold countM testCount
  rw [List.length_replicate, filter_range_length]
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  rw [runBitM_plant]

lemma countM_smear (u : ℕ) :
    countM D.f (D.p.eval n) q Lb n 1 u (List.replicate T true) (List.replicate n true)
        (Nat.bits (q - 1)) (List.replicate m true) (List.ofFn fun i => List.ofFn fun c => (A i c).val)
        (List.ofFn fun c => (b c).val) c =
      testCount q n m T Lb D smear u A b c := by
  unfold countM testCount
  rw [List.length_replicate, filter_range_length]
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  rw [runBitM_smear]

end Runs

/-- **Correctness of the step function.** -/
theorem recOut_spec (Mq Mm : Str → Str) (pT pLb pQs pW : ℕ[X]) (q n m : ℕ) (hq : 2 ≤ q)
    (D : RestrictedDec.Adversary)
    (hMq : Mq (encNat n) = encNat q) (hMm : Mm (encNat n) = encNat m)
    (A : Mat q n (pT.eval n * m)) (b : Vec q (pT.eval n * m)) (c : List Bool) :
    recOut D.f Mq Mm D.p pT pLb pQs pW (tup [encNat n, [], tup [encMat q A, encVec q b], c]) =
      encVec q (recoverGuess q n m (pT.eval n) (pLb.eval n) (pQs.eval n) (pW.eval n) D A b c) := by
  haveI : NeZero q := ⟨by omega⟩
  have hk := bits_len q (by omega)
  have hen : List.replicate n true ++ [false] = encNat n := rfl
  have hTU : unaryP pT (List.replicate n true) = List.replicate (pT.eval n) true := by
    rw [unaryP, List.length_replicate]
  have hTMU : ((List.replicate (pT.eval n) true).flatMap fun _ => List.replicate m true) =
      List.replicate (pT.eval n * m) true := by
    rw [flatMap_const_replicate, List.length_replicate]
  unfold recOut
  simp only [untup_tup, List.getD_cons_zero, List.getD_cons_succ, ones_encNat, hen, hMq, hMm,
    List.length_replicate, show ¬ q ≤ 1 by omega, if_false, hTU, hTMU, hk]
  rw [chunk_encMat q A _ (by simp), chunk_encVec q b _ (by simp), List.map_ofFn]
  have hrows : ((fun row => (chunkL (List.replicate (pT.eval n * m) true) (Nat.clog 2 q) row).map
      Word.value) ∘ fun i => encVec q (A i)) = fun i => List.ofFn fun c => (A i c).val := by
    funext i
    simp only [Function.comp_apply]
    exact chunk_encVec q (A i) _ (by simp)
  rw [hrows, countM_smear, range_map_ofFn]
  simp only [countM_plant, ← absd_eq]
  rw [← encLab_spec, encLab]
  congr 1
  congr 1
  funext i
  unfold recoverGuess
  rw [ZMod.val_natCast, ← findIdx_mod]
  simp only [absd_eq]

end CityLWE.RMach

end S_RMach_Spec2

-- ===== RMach/Final =====
section S_RMach_Final

set_option autoImplicit false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

namespace CityLWE.RMach
open BeyondDS QAlgorithms.Complexity PPSLattice CityLWE CityLWE.Mach CityLWE.Agree

lemma encNat_length (x : ℕ) : (encNat x).length = x + 1 := by
  simp [encNat]

lemma clog_le_self (q : ℕ) : Nat.clog 2 q ≤ q :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

lemma encVec_inj (q n : ℕ) [NeZero q] (u v : Vec q n) : encVec q u = encVec q v ↔ u = v := by
  constructor
  · intro h
    have := congrArg (decodeVec q n) h
    rwa [decodeVec_encVec, decodeVec_encVec] at this
  · intro h; rw [h]

theorem recovery_machine_main (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (m : ℕ → ℕ) (hm : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n)))
    (D : RestrictedDec.Adversary) (hD : D.Valid) (a : ℕ) :
    ∃ T Lb Qs Ptot : ℕ → ℕ,
      PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (T n * m n)) ∧
      (∀ n, q n ≤ Qs n ∧ 16 * n ^ a * m n * q n ≤ 2 ^ Lb n ∧
        128 * (n * q n + 1) * (n ^ a) ^ 2 ≤ T n ∧
        (n * Qs n + 1) * T n * (m n * Lb n + D.p.eval n) ≤ Ptot n) ∧
      ∃ S : RestrictedDec.Adversary, S.Valid ∧
        ∀ n (χ : PMF (ZMod (q n))),
          searchProb (q n) n (T n * m n) n χ S =
            recoverProb (q n) n (m n) (T n) (Lb n) (Qs n) (n ^ a) D (Ptot n) χ := by
  obtain ⟨Mq, hMqP, hMq⟩ := hq_time
  obtain ⟨Mm, hMmP, hMm⟩ := hm
  obtain ⟨c, k, hck⟩ := hq_poly
  have pMq := toPoly Mq hMqP
  have pMm := toPoly Mm hMmP
  have pDf := toPoly D.f hD
  -- a polynomial bound on the sample schedule
  obtain ⟨PP⟩ := CityLWE.BoolSim.polyProgram_of_tm2 id id Mm hMmP
  let pM : ℕ[X] := PP.sizeBound.comp (X + 1)
  have hmM : ∀ n, m n ≤ pM.eval n := by
    intro n
    have h := PP.length_bound (encNat n)
    simp only [id, hMm n, encNat_length] at h
    simp only [pM, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  -- the parameters
  let pQs : ℕ[X] := C c * (X + 1) ^ k
  let pW : ℕ[X] := X ^ a
  let pT : ℕ[X] := C 128 * (X * pQs + 1) * (X ^ a) ^ 2
  let pLb : ℕ[X] := C 16 * X ^ a * pM * pQs
  let pP : ℕ[X] := (X * pQs + 1) * pT * (pM * pLb + D.p) + X * pQs
  have eQs : ∀ n, pQs.eval n = c * (n + 1) ^ k := fun n => by simp [pQs]
  have eW : ∀ n, pW.eval n = n ^ a := fun n => by simp [pW]
  have eT : ∀ n, pT.eval n = 128 * (n * (c * (n + 1) ^ k) + 1) * (n ^ a) ^ 2 := fun n => by
    simp [pT, pQs]
  have eLb : ∀ n, pLb.eval n = 16 * n ^ a * pM.eval n * (c * (n + 1) ^ k) := fun n => by
    simp [pLb, pQs]
  have eP : ∀ n, pP.eval n = (n * (c * (n + 1) ^ k) + 1) * pT.eval n *
      (pM.eval n * pLb.eval n + D.p.eval n) + n * (c * (n + 1) ^ k) := fun n => by
    simp only [pP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, eQs]
  refine ⟨fun n => pT.eval n, fun n => pLb.eval n, fun n => pQs.eval n, fun n => pP.eval n,
    ?_, ?_, ?_⟩
  · -- the number of samples is unary polynomial-time
    refine ⟨fun w => (unaryP pT (ones w)).flatMap (fun _ => ones (Mm w)) ++ [false],
      ofPoly _ (by fun_prop), fun n => ?_⟩
    show (unaryP pT (ones (encNat n))).flatMap (fun _ => ones (Mm (encNat n))) ++ [false] =
      encNat (pT.eval n * m n)
    rw [hMm n, ones_encNat, ones_encNat, unaryP, List.length_replicate, flatMap_const_replicate,
      List.length_replicate]
    rfl
  · intro n
    have hq := hck n
    have hm' := hmM n
    refine ⟨by show q n ≤ pQs.eval n; rw [eQs]; exact hq, ?_, ?_, ?_⟩
    · show 16 * n ^ a * m n * q n ≤ 2 ^ (pLb.eval n)
      refine le_trans ?_ (Nat.lt_two_pow_self).le
      rw [eLb]
      gcongr
    · show 128 * (n * q n + 1) * (n ^ a) ^ 2 ≤ pT.eval n
      rw [eT]
      gcongr
    · show (n * pQs.eval n + 1) * pT.eval n * (m n * pLb.eval n + D.p.eval n) ≤ pP.eval n
      rw [eP, eQs]
      refine le_trans ?_ (Nat.le_add_right _ _)
      gcongr
  · refine ⟨⟨recStep D.f Mq Mm D.p pT pLb pQs pW, pP⟩,
      ofPoly _ (poly_recStep D.f Mq Mm pDf pMq pMm D.p pT pLb pQs pW), fun n χ => ?_⟩
    have hq2 : 2 ≤ q n := (hq_prime n).two_le
    haveI : NeZero (q n) := ⟨by omega⟩
    unfold searchProb recoverProb
    refine congrArg (fun p : PMF Bool => (p true).toReal)
      (congrArg (joint (q n) n (pT.eval n * m n) χ).bind (funext fun w => ?_))
    simp only [RestrictedDec.Adversary.activate, coinLaw, PMF.map_comp]
    congr 1
    funext cc
    simp only [Function.comp_apply, recStep, untup_tup, List.getD_cons_succ, List.getD_cons_zero]
    have hspec := recOut_spec Mq Mm pT pLb pQs pW (q n) n (m n) hq2 D (hMq n) (hMm n)
      w.2.1 w.2.2 (List.ofFn cc)
    rw [eW] at hspec
    rw [hspec]
    have hlen : (encVec (q n) (recoverGuess (q n) n (m n) (pT.eval n) (pLb.eval n) (pQs.eval n)
        (n ^ a) D w.2.1 w.2.2 (List.ofFn cc))).length ≤ pP.eval n := by
      rw [encVec_length, eP]
      refine le_trans ?_ (Nat.le_add_left _ _)
      exact Nat.mul_le_mul_left _ (le_trans (clog_le_self _) (hck n))
    rw [List.take_of_length_le hlen]
    simp only [encVec_inj]

end CityLWE.RMach

end S_RMach_Final

open QAlgorithms.Complexity PPSLattice CityLWE

theorem solution (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (m : ℕ → ℕ) (hm : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n)))
    (D : RestrictedDec.Adversary) (hD : D.Valid) (a : ℕ) :
    ∃ T Lb Qs Ptot : ℕ → ℕ,
      PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (T n * m n)) ∧
      (∀ n, q n ≤ Qs n ∧ 16 * n ^ a * m n * q n ≤ 2 ^ Lb n ∧
        128 * (n * q n + 1) * (n ^ a) ^ 2 ≤ T n ∧
        (n * Qs n + 1) * T n * (m n * Lb n + D.p.eval n) ≤ Ptot n) ∧
      ∃ S : RestrictedDec.Adversary, S.Valid ∧
        ∀ n (χ : PMF (ZMod (q n))),
          searchProb (q n) n (T n * m n) n χ S =
            recoverProb (q n) n (m n) (T n) (Lb n) (Qs n) (n ^ a) D (Ptot n) χ :=
  CityLWE.RMach.recovery_machine_main q hq_time hq_prime hq_poly m hm D hD a
