-- Prove2me | Definitions.hex_a8.hex_13.Def_EvenCycleListing723_RAM_Q_Rounds
-- name    : EvenCycleListing723_RAM_Q_Rounds
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:59:43.636825+00:00
-- url     : https://prove2.me/theorems/a8139d0d-c909-5b29-bc4a-28c34a94dc35
-- title:
--   Proof: the rounds loop
-- statement:
--   The loop over max-degree roots outputs every cycle copy exactly once, with cost summed over the mission's rounds.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_72.hex_f5.Def_EvenCycleListing723_RAM_Q_Process
import Definitions.hex_3b.hex_b9.Def_EvenCycleListing723_RAM_M_GlobalRounds

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

variable (c : Ctx) (G : SimpleGraph (Fin c.n))

/-- Cost of all rounds. -/
noncomputable def roundsCost (F : ℕ → ℕ → ℕ) : ℕ :=
  ((rounds G).map fun au => processCost c G F au.1 au.2 + 2 * K * (c.n + 1) + 1000).sum +
    K * (c.n + 1) + 1000

/-- 7. the rounds loop. -/
def S_rounds (F : ℕ → ℕ → ℕ) : Prop :=
  SpecP c (sC c.kk + 8) roundsB []
    (fun m => InputOK G m ∧ AdjOK G m Finset.univ ∧ Clean c.n m ∧ FamOK c.n m (NFof c.kk c.n) F ∧
      (∀ ci v, F ci v < sC c.kk) ∧ Perfect c.kk (NFof c.kk c.n) F (n := c.n) ∧
      ar c.n m 13 1 = NFof c.kk c.n ∧ OutOK m c.kk ([] : List (List (Fin c.n))) ∧
      RoomOK c ([] : List (List (Fin c.n))) (cycAll G c.kk).card)
    (fun _ => roundsCost c G F)
    (fun _ m' _ => ∃ O : List (List (Fin c.n)), OutOK m' c.kk O ∧
      Multiset.ofList O = (cycAll G c.kk).val)

theorem rootVal_le {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : rootVal G A ≤ n := by
  unfold rootVal
  split
  · split
    · rename_i u _ _; exact u.isLt.le
    · exact le_rfl
  · exact le_rfl

theorem rootVal_lt {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (h : rootVal G A < n) :
    (⟨rootVal G A, h⟩ : Fin n) ∈ A := by
  have key : ∃ u, chooseRoot G A = some u ∧ rootVal G A = u.val := by
    unfold rootVal at h ⊢
    split at h
    · rename_i u hu
      split at h
      · exact ⟨u, hu, by simp [hu, *]⟩
      · omega
    · omega
  obtain ⟨u, hu, hv⟩ := key
  have := (glb_chooseRoot_spec G A u hu).1
  convert this using 1
  exact Fin.ext hv

theorem rootVal_empty {n : ℕ} (G : SimpleGraph (Fin n)) : rootVal G ∅ = n := by
  have : chooseRoot G (∅ : Finset (Fin n)) = none := by simp [chooseRoot]
  simp [rootVal, this]

theorem roundsFrom_succ {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ) (A : Finset (Fin n)) :
    roundsFrom G (f + 1) A = if h : rootVal G A < n then
      (A, ⟨rootVal G A, h⟩) :: roundsFrom G f (A.erase ⟨rootVal G A, h⟩) else [] := rfl

end ECL

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

theorem sum_range_getElem? {α : Type} (L : List α) (g : α → ℕ) (z : ℕ) :
    ∑ i ∈ Finset.range (L.length + 1), (L[i]?).elim z g =
      (L.map g).sum + z := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [ih]; simp only [Option.elim]; ring

theorem take_succ_sum {α M : Type} [AddCommMonoid M] (L : List α) (g : α → M) (i : ℕ) (h : i < L.length) :
    ((L.take (i + 1)).map g).sum = ((L.take i).map g).sum + g L[i] := by
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp

theorem rounds_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ)
    (hfind : ∀ A, S_findRoot c G A) (hproc : ∀ A u O, S_process c G F A u O)
    (hdel : ∀ A u, S_delete c G A u) (hround : T_round G c.kk) : S_rounds c G F := by
  intro _ d m hd hstd hpre
  obtain ⟨hIn, hAdj, hCl, hFam, hFs, hPerf, hNF, hout, hroom⟩ := hpre
  have hk := c.hk
  have hB0 := c.B_nonneg
  have hRL : rounds G = roundsFrom G c.n Finset.univ := T_roundsEq_ok G
  set Rl := rounds G with hRl
  set R := Rl.length with hR
  have hpart := T_partition_ok G c.kk hk
  set NF := NFof c.kk c.n with hNFd
  let g : Finset (Fin c.n) × Fin c.n → Multiset (List (Fin c.n)) := fun au => (cycR G c.kk au.1 au.2).val
  let LB : State → Prop := fun σ => ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B
  let I : ℕ → State → Prop := fun i σ =>
    (i ≤ R ∧ σ.loc 1 = 1 ∧ LB σ ∧ Std c σ.mem ∧ ∃ A : Finset (Fin c.n),
      Rl.drop i = roundsFrom G (c.n - i) A ∧ A.card + i = c.n ∧ InputOK G σ.mem ∧ AdjOK G σ.mem A ∧
      Clean c.n σ.mem ∧ FamOK c.n σ.mem NF F ∧ ar c.n σ.mem 13 1 = NF ∧
      ∃ O : List (List (Fin c.n)), OutOK σ.mem c.kk O ∧ Multiset.ofList O = ((Rl.take i).map g).sum) ∨
    (i = R + 1 ∧ σ.loc 1 = 0 ∧ LB σ ∧ Std c σ.mem ∧ ∃ O : List (List (Fin c.n)), OutOK σ.mem c.kk O ∧
      Multiset.ofList O = (cycAll G c.kk).val)
  let bcost : ℕ → ℕ := fun i => (Rl[i]?).elim (K * (c.n + 1) + 50)
    (fun au => processCost c G F au.1 au.2 + 2 * K * (c.n + 1) + 50)
  have hTsum : 2 + (∑ i ∈ Finset.range (R + 1), (3 + 1 + bcost i) + (3 + 1)) ≤ roundsCost c G F := by
    have e1 : ∑ i ∈ Finset.range (R + 1), (3 + 1 + bcost i) =
        4 * (R + 1) + ∑ i ∈ Finset.range (R + 1), bcost i := by
      rw [Finset.sum_add_distrib]; simp; ring
    have e2 := sum_range_getElem? Rl (fun au => processCost c G F au.1 au.2 + 2 * K * (c.n + 1) + 50)
      (K * (c.n + 1) + 50)
    have e3 : (Rl.map fun au => processCost c G F au.1 au.2 + 2 * K * (c.n + 1) + 50).sum + 950 * R ≤
        (Rl.map fun au => processCost c G F au.1 au.2 + 2 * K * (c.n + 1) + 1000).sum := by
      have := List.sum_map_add (l := Rl) (f := fun au => processCost c G F au.1 au.2 + 2 * K * (c.n + 1))
        (g := fun _ => 50)
      have h2 := List.sum_map_add (l := Rl) (f := fun au => processCost c G F au.1 au.2 + 2 * K * (c.n + 1))
        (g := fun _ => 1000)
      simp only [List.map_const', List.sum_replicate, smul_eq_mul] at this h2
      rw [this, h2, hR]; omega
    unfold roundsCost
    rw [← hRl]
    rw [← hR] at e2
    simp only [bcost] at e1 ⊢
    rw [e1, e2]
    omega
  unfold roundsB
  refine Ends.seq' 2 _ (Ends.set' (by simp [C, Expr.Safe]; have := c.B4; have := c.B_ge; omega)
    (by simp [C, Expr.cost]) ?_) hTsum
  refine Ends.while' I (R + 1) bcost ?_ ?_ ?_ (by simp [V, C, Expr.cost, Cond.cost])
  · -- initial state
    left
    refine ⟨Nat.zero_le _, by simp, locs_update (fun x => by simp [frame_zero, hB0]) 1 (by norm_num)
      (by simp only [C, Expr.val]; have := c.B_ge; push_cast; omega), hstd, Finset.univ, by simpa using hRL, by simp, hIn, hAdj, hCl, hFam, hNF,
      [], by simpa using hout, by simp⟩
  · intro i σ hi hI
    rcases hI with ⟨hiR, h1, hLB, hst, A, hdrop, hcard, hIn', hAdj', hCl', hFam', hNF', O, hO, hO'⟩ |
      ⟨hiR, _⟩
    swap
    · omega
    refine ⟨⟨trivial, by simp [C, Expr.Safe]; have := c.B4; have := c.B_ge; omega⟩,
      by simp [V, C, Expr.val, h1], ?_⟩
    have hOlen : O.length = (((Rl.take i).map g).sum).card := by
      rw [← hO']; simp
    have hcardAll : (cycAll G c.kk).card = ((Rl.map g).sum).card := by
      rw [← hRl] at hpart; rw [hpart]; simp
    by_cases hiR' : i < R
    · -- a real round
      have hdrop' : Rl.drop i = Rl[i] :: Rl.drop (i + 1) := List.drop_eq_getElem_cons hiR'
      obtain ⟨f, hf⟩ : ∃ f, c.n - i = f + 1 := by
        rcases h : c.n - i with _ | f
        · exfalso; rw [h, hdrop'] at hdrop; exact List.cons_ne_nil _ _ hdrop
        · exact ⟨f, rfl⟩
      rw [hf, roundsFrom_succ, hdrop'] at hdrop
      by_cases hlt : rootVal G A < c.n
      swap
      · rw [dif_neg hlt] at hdrop; exact absurd hdrop (List.cons_ne_nil _ _)
      rw [dif_pos hlt] at hdrop
      set u : Fin c.n := ⟨rootVal G A, hlt⟩ with hu
      have huA : u ∈ A := rootVal_lt G A hlt
      simp only [List.cons.injEq] at hdrop
      obtain ⟨hRi, hrest⟩ := hdrop
      have hb : bcost i = processCost c G F A u + 2 * K * (c.n + 1) + 50 := by
        simp only [bcost, List.getElem?_eq_getElem hiR', hRi, Option.elim]
      refine Ends.seq' (3 + K * (c.n + 1)) (4 + 1 + ((4 + processCost c G F A u) + (4 + K * (c.n + 1))))
        ?_ (by rw [hb]; simp only [K]; omega)
      refine SpecP.call (hfind A) (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hst hAdj' ?_
        (by simp)
      rintro m' r hst' hr0 hrB ⟨rfl, rfl⟩
      have hLB' := locs_update hLB 2 hr0 hrB
      have hPB : PB c.B ⟨Function.update σ.loc 2 (rootVal G A : ℤ), σ.mem⟩ := ⟨hLB', hst'.1⟩
      refine Ends.ite' ((4 + processCost c G F A u) + (4 + K * (c.n + 1)))
        (Cond.safe hPB c.hl _ rfl ⟨trivial, by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))⟩) (fun _ => ?_) (fun h => ?_)
        (by simp [V, nE, C, Expr.cost, Cond.cost])
      swap
      · exfalso; apply h
        simp [Cond.Holds, V, nE, C, Expr.val, hst'.2]; exact hlt
      -- room
      have hroomP : RoomOK c O (∑ ci ∈ Finset.range NF, (emCol G c.kk F ci A u).card) := by
        have hsumc : ∑ ci ∈ Finset.range NF, (emCol G c.kk F ci A u).card = (cycR G c.kk A u).card := by
          have := congrArg Multiset.card (hround NF F hk hFs hPerf A u huA)
          simpa [Multiset.card_sum] using this
        rw [hsumc]
        unfold RoomOK at hroom ⊢
        have h1 : ((Rl.take (i + 1)).map g).sum.card ≤ ((Rl.map g).sum).card := by
          rw [List.map_take]
          conv_rhs => rw [← List.sum_take_add_sum_drop (List.map g Rl) (i + 1)]
          rw [Multiset.card_add]; omega
        rw [take_succ_sum Rl g i hiR', Multiset.card_add, hRi] at h1
        have h2 : (O.length + (cycR G c.kk A u).card : ℕ) ≤ (cycAll G c.kk).card := by
          rw [hOlen, hcardAll]; exact h1
        have hk0 : (0:ℤ) ≤ 2 * c.kk := by positivity
        simp only [List.length_nil, zero_add] at hroom
        have : ((O.length + (cycR G c.kk A u).card : ℕ) : ℤ) ≤ ((cycAll G c.kk).card : ℤ) := by
          exact_mod_cast h2
        nlinarith
      have hu0 : (0:ℤ) ≤ (u.val : ℤ) ∧ (u.val : ℤ) ≤ c.B := ⟨by positivity, by
        have := c.n_le; have := u.isLt; push_cast; omega⟩
      refine Ends.seq' (4 + processCost c G F A u) _ ?_ le_rfl
      refine SpecP.call (hproc A u O) (by rfl) (by omega) (by omega) (by simp [V, Expr.Safe])
        (by simp [V, Expr.val, hu]) (by simpa using hu0) hst'
        ⟨hIn', hAdj', huA, hCl', hFam', hFs, hNF', hO, hroomP⟩ ?_ (by simp [V, Expr.cost])
      intro m2 r2 hst2 hr20 hr2B ⟨hsame2, hscal2, hCl2, O', hO2, hO2'⟩
      refine SpecP.call (hdel A u) (by rfl) (by omega) (by omega) (by simp [V, Expr.Safe])
        (by simp [V, Expr.val, hu]) (by simpa using hu0) hst2
        ⟨hIn'.of_same hsame2, hAdj'.of_same hsame2 (by simp) (by simp) (by simp) (by simp), huA⟩ ?_
        (by simp [V, Expr.cost])
      intro m3 r3 hst3 hr30 hr3B ⟨hsame3, hAdj3⟩
      left
      refine ⟨by omega, by simp [h1], ?_, hst3, A.erase u, ?_, ?_, ?_, hAdj3, ?_, ?_, ?_, O ++ O', ?_, ?_⟩
      · exact locs_update (locs_update hLB' 0 hr20 hr2B) 0 hr30 hr3B
      · rw [hrest]; congr 1; omega
      · rw [Finset.card_erase_of_mem huA]; omega
      · exact (hIn'.of_same hsame2).of_same hsame3
      · intro v hv
        obtain ⟨a1, a2, a3, a4⟩ := hCl2 v hv
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hsame3.ar (by norm_num) (by simp)]
        exacts [a1, a2, a3, a4]
      · exact (hFam'.of_same hsame2 (by simp)).of_same hsame3 (by simp)
      · rw [hsame3.ar (by norm_num) (by simp), hscal2 1 (by norm_num)]; exact hNF'
      · exact hO2.of_same hsame3 (by simp) (by simp)
      · rw [← Multiset.coe_add, hO', hO2', hround NF F hk hFs hPerf A u huA, take_succ_sum Rl g i hiR', hRi]
    · -- the last test
      have hiR2 : i = R := by omega
      subst hiR2
      have hb : bcost R = K * (c.n + 1) + 50 := by
        simp only [bcost, List.getElem?_eq_none (show Rl.length ≤ R by omega), Option.elim]
      have hroot : rootVal G A = c.n := by
        rw [List.drop_length] at hdrop
        rcases h : c.n - R with _ | f
        · have : A.card = 0 := by omega
          rw [Finset.card_eq_zero.mp this, rootVal_empty]
        · rw [h, roundsFrom_succ] at hdrop
          split at hdrop
          · simp at hdrop
          · have := rootVal_le G A; omega
      refine Ends.seq' (3 + K * (c.n + 1)) (4 + 1 + 2) ?_ (by rw [hb]; simp only [K]; omega)
      refine SpecP.call (hfind A) (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hst hAdj' ?_
        (by simp)
      rintro m' r hst' hr0 hrB ⟨rfl, rfl⟩
      have hLB' := locs_update hLB 2 hr0 hrB
      have hPB : PB c.B ⟨Function.update σ.loc 2 (rootVal G A : ℤ), σ.mem⟩ := ⟨hLB', hst'.1⟩
      refine Ends.ite' 2 (Cond.safe hPB c.hl _ rfl ⟨trivial, by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))⟩) (fun h => ?_) (fun _ => ?_)
        (by simp [V, nE, C, Expr.cost, Cond.cost])
      · exfalso
        simp [Cond.Holds, V, nE, C, Expr.val, hst'.2] at h
        rw [hroot] at h; omega
      · refine Ends.set' (by simp [C, Expr.Safe]; have := c.B4; have := c.B_ge; omega)
          (by simp [C, Expr.cost]) ?_
        right
        refine ⟨rfl, by simp [C, Expr.val], ?_, hst', O, hO, ?_⟩
        · exact locs_update hLB' 1 (by simp [C, Expr.val]) (by simp only [C, Expr.val]; push_cast; omega)
        · rw [hO', List.take_of_length_le (by omega), hRl, hpart]
  · intro σ hI
    rcases hI with ⟨hiR, _⟩ | ⟨_, h1, hLB, hst, O, hO, hO'⟩
    · omega
    refine ⟨⟨trivial, by simp [C, Expr.Safe]; have := c.B4; have := c.B_ge; omega⟩,
      by simp [V, C, Expr.val, h1], hst, (hLB 0).1, (hLB 0).2, O, hO, hO'⟩

end ECL


