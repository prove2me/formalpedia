-- Prove2me | solution 1 for LawlerCompress.TardyJobs.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-12-02T11:53:49.932719+00:00
-- url     : https://prove2.me/submissions/12911761-edb3-44ff-a6e6-291b0adc7951

import Definitions.hex_a0.hex_ff.Def_LawlerCompress_TardyJobs_Programs
import Definitions.hex_2e.hex_14.Def_LawlerCompress_TardyJobs_Backlinks
import Theorems.hex_bb.hex_8d.Thm_LawlerCompress_TardyJobs_lemma_3_3
import Theorems.hex_f7.hex_15.Thm_LawlerCompress_TardyJobs_lemma_3_4
import Theorems.hex_62.hex_d2.Thm_LawlerCompress_TardyJobs_lemma_3_5_S
import Theorems.hex_37.hex_a0.Thm_LawlerCompress_TardyJobs_lemma_2_3
import Definitions.hex_09.hex_a6.Def_LawlerCompress_TardyJobs_Interface

section -- Solutions.WIP_LM32_Rules
set_option autoImplicit false

namespace LawlerCompress.LM32
open Light LawlerCompress.TardyJobs

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ends_mono {s : Stmt} {σ : State} {T T' : ℕ} {Q Q' : State → Prop}
    (h : Ends lim P d s σ T Q) (hT : T ≤ T') (hQ : ∀ σ', Q σ' → Q' σ') :
    Ends lim P d s σ T' Q' := by
  obtain ⟨σ', c, hE, hc, hq⟩ := h
  exact ⟨σ', c, hE, le_trans hc hT, hQ _ hq⟩

theorem ends_skip {σ : State} {T : ℕ} {Q : State → Prop} (h : Q σ) :
    Ends lim P d .skip σ T Q := ⟨σ, 0, Exec.skip, Nat.zero_le _, h⟩

theorem ends_skip_inv {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d .skip σ T Q) : Q σ := by
  obtain ⟨σ', c, hE, -, hq⟩ := h
  cases hE; exact hq

theorem ends_seq {s₁ s₂ : Stmt} {σ : State} {T₁ T₂ : ℕ} {Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) :
    Ends lim P d (.seq s₁ s₂) σ (T₁ + T₂) Q := by
  obtain ⟨σ', c, hE, hc, σ'', c', hE', hc', hq⟩ := h
  exact ⟨σ'', c + c', Exec.seq hE hE', by omega, hq⟩

theorem ends_seq_inv {s₁ s₂ : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d (.seq s₁ s₂) σ T Q) :
    ∃ T₁ T₂, T₁ + T₂ ≤ T ∧ Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q := by
  obtain ⟨σ'', c, hE, hc, hq⟩ := h
  cases hE with
  | seq h1 h2 => exact ⟨_, _, hc, _, _, h1, le_rfl, _, _, h2, le_rfl, hq⟩

theorem ends_statements_append (L₁ L₂ : List Stmt) {σ : State} {T₁ T₂ : ℕ}
    {Q : State → Prop}
    (h : Ends lim P d (statements L₁) σ T₁ fun σ' => Ends lim P d (statements L₂) σ' T₂ Q) :
    Ends lim P d (statements (L₁ ++ L₂)) σ (T₁ + T₂) Q := by
  induction L₁ generalizing σ T₁ with
  | nil =>
    have := ends_skip_inv h
    simp only [List.nil_append]
    exact ends_mono this (by omega) (fun _ h => h)
  | cons a L ih =>
    simp only [statements, List.cons_append, List.foldr_cons] at h ⊢
    obtain ⟨Ta, TL, hle, h'⟩ := ends_seq_inv h
    have : Ends lim P d (.seq a (statements (L ++ L₂))) σ (Ta + (TL + T₂)) Q :=
      ends_seq (ends_mono h' le_rfl fun σ' h'' => ih h'')
    exact ends_mono this (by omega) (fun _ h => h)

theorem ends_set {σ : State} {T x : ℕ} {e : Expr} {Q : State → Prop} (hs : e.Safe lim σ)
    (hT : e.cost + 1 ≤ T) (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) :
    Ends lim P d (.set x e) σ T Q := ⟨_, _, Exec.set hs, hT, h⟩

theorem ends_store {σ : State} {T : ℕ} {a e : Expr} {Q : State → Prop} (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hA : lim.Addr (a.val σ)) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ T Q := ⟨_, _, Exec.store ha he hA, hT, h⟩

theorem ends_ite {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop}
    (hc : c.Safe lim σ) (T' : ℕ) (hT : c.cost + 1 + T' ≤ T)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T' Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T' Q) :
    Ends lim P d (.ite c s₁ s₂) σ T Q := by
  by_cases hh : c.Holds σ
  · obtain ⟨σ', k, hE, hk, hq⟩ := h₁ hh
    exact ⟨σ', _, Exec.iteTrue hc hh hE, by omega, hq⟩
  · obtain ⟨σ', k, hE, hk, hq⟩ := h₂ hh
    exact ⟨σ', _, Exec.iteFalse hc hh hE, by omega, hq⟩

/-- Loop rule with a decreasing natural variant and a uniform per-round budget. -/
theorem ends_while {c : Cond} {s : Stmt} {Q : State → Prop} (Inv : ℕ → State → Prop) (b : ℕ)
    (hstep : ∀ r σ, Inv r σ → c.Safe lim σ ∧
      (c.Holds σ → 0 < r ∧ Ends lim P d s σ b (Inv (r - 1))) ∧ (¬ c.Holds σ → Q σ)) :
    ∀ r σ, Inv r σ → Ends lim P d (.while c s) σ (r * (c.cost + 1 + b) + c.cost + 1) Q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro σ hI
    obtain ⟨hs, ht, hf⟩ := hstep r σ hI
    by_cases hh : c.Holds σ
    · obtain ⟨hr, σ', k, hE, hk, hI'⟩ := ht hh
      obtain ⟨σ'', k', hE', hk', hq⟩ := ih (r - 1) (by omega) σ' hI'
      refine ⟨σ'', _, Exec.whileTrue hs hh hE hE', ?_, hq⟩
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hk'
      have : (r' + 1) * (c.cost + 1 + b) = r' * (c.cost + 1 + b) + (c.cost + 1 + b) := by ring
      omega
    · exact ⟨σ, _, Exec.whileFalse hs hh, by nlinarith, hf hh⟩

theorem ends_call {σ : State} {T p x : ℕ} {args : List Expr} {body : Stmt} {Q : State → Prop}
    (T' : ℕ) (ha : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body) (hd : d < lim.depth)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T'
      fun σ' => Q ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T) : Ends lim P d (.call p args x) σ T Q := by
  obtain ⟨σ', k, hE, hk, hq⟩ := h
  exact ⟨_, _, Exec.call ha hp hd hE, by omega, hq⟩

theorem ends_seqThen {s₁ s₂ : Stmt} {σ : State} {T₁ T₂ : ℕ} {R Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ R) (h' : ∀ σ', R σ' → Ends lim P d s₂ σ' T₂ Q) :
    Ends lim P d (.seq s₁ s₂) σ (T₁ + T₂) Q :=
  ends_seq (ends_mono h le_rfl h')

theorem ends_setThen {σ : State} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim σ)
    (h : Ends lim P d s { σ with loc := Function.update σ.loc x (e.val σ) } T Q) :
    Ends lim P d (.seq (.set x e) s) σ (e.cost + 1 + T) Q :=
  ends_seq (ends_set hs le_rfl h)

theorem ends_storeThen {σ : State} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (h : Ends lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) } T Q) :
    Ends lim P d (.seq (.store a e) s) σ (a.cost + e.cost + 1 + T) Q :=
  ends_seq (ends_store ha he hA le_rfl h)

theorem ends_set' {σ : State} {x : ℕ} {e : Expr} {Q : State → Prop} (hs : e.Safe lim σ)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) :
    Ends lim P d (.set x e) σ (e.cost + 1) Q := ends_set hs le_rfl h

theorem ends_store' {σ : State} {a e : Expr} {Q : State → Prop} (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ (a.cost + e.cost + 1) Q := ends_store ha he hA le_rfl h

theorem ends_ite' {σ : State} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop} {T : ℕ}
    (hc : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T Q) :
    Ends lim P d (.ite c s₁ s₂) σ (c.cost + 1 + T) Q := ends_ite hc T le_rfl h₁ h₂

theorem statements_cons (a : Stmt) (L : List Stmt) :
    statements (a :: L) = .seq a (statements L) := rfl

theorem statements_nil : statements [] = .skip := rfl

theorem ends_setB {σ : State} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s { σ with loc := Function.update σ.loc x (e.val σ) } (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  ends_mono (ends_setThen hs h) (by omega) (fun _ h => h)

theorem ends_storeB {σ : State} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) σ T Q :=
  ends_mono (ends_storeThen ha he hA h) (by omega) (fun _ h => h)

theorem ends_seqB {s₁ s₂ : Stmt} {σ : State} {T : ℕ} (T₁ : ℕ) {R Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ R) (h' : ∀ σ', R σ' → Ends lim P d s₂ σ' (T - T₁) Q)
    (hT : T₁ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q :=
  ends_mono (ends_seqThen h h') (by omega) (fun _ h => h)

theorem ends_iteB {σ : State} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop} {T : ℕ}
    (hc : c.Safe lim σ) (hT : c.cost + 1 ≤ T)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ (T - (c.cost + 1)) Q) :
    Ends lim P d (.ite c s₁ s₂) σ T Q := ends_ite hc _ (by omega) h₁ h₂

theorem ends_storeV {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim ⟨loc, μ⟩) (he : e.Safe lim ⟨loc, μ⟩) (hA : lim.Addr (a.val ⟨loc, μ⟩))
    (hT : a.cost + e.cost + 1 ≤ T)
    (h : ∀ μ', μ' = Function.update μ (a.val ⟨loc, μ⟩).toNat (e.val ⟨loc, μ⟩) →
      Ends lim P d s ⟨loc, μ'⟩ (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) ⟨loc, μ⟩ T Q :=
  ends_storeB ha he hA hT (h _ rfl)

theorem ends_setV {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim ⟨loc, μ⟩) (hT : e.cost + 1 ≤ T)
    (h : ∀ loc', loc' = Function.update loc x (e.val ⟨loc, μ⟩) →
      Ends lim P d s ⟨loc', μ⟩ (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) ⟨loc, μ⟩ T Q :=
  ends_setB hs hT (h _ rfl)

end LawlerCompress.LM32

end -- Solutions.WIP_LM32_Rules

section -- Solutions.WIP_LM32_Phases
set_option autoImplicit false

namespace LawlerCompress.LM32
open Light LawlerCompress.TardyJobs

/-- Phase 1 of `intervalBody`: registers, endpoint/permutation initialisation, dmax, header,
parent table. -/
def initPhase : List Stmt := [
  .set 1 (M (k 0)), .set 2 (M (k 1)),
  .set 3 (k 2 +' k 3 *' v 2), .set 4 (v 3 +' k 16),
  .set 5 (v 4 +' v 2), .set 6 (v 5 +' v 2),
  .set 7 (v 6 +' v 2), .set 8 (v 7 +' v 2 +' k 1),
  .set 9 (k 0), .set 10 (k 0),
  .while (v 10 <' v 2) (statements [
    .store (v 5 +' v 10) (v 10),
    .store (v 4 +' v 10) (jobField 0 (v 10)),
    .ite (v 9 <' jobField 1 (v 10)) (.set 9 (jobField 1 (v 10))) .skip,
    increment 10]),
  .store (v 3) (v 9), .store (v 3 +' k 1) (v 4),
  -- Parent[i]=floor(i/2), initialized without a division instruction.
  .set 10 (k 1), .set 11 (k 0), .set 12 (k 1),
  .while (v 10 ≤' v 2) (statements [
    .store (v 8 +' v 10) (v 11), increment 10,
    .ite (v 12 =' k 1) (statements [.set 12 (k 0), increment 11]) (.set 12 (k 1))])]

/-- Phase 2 of `intervalBody`: bottom-up stable merge sort of the permutation by p. -/
def sortPhase : List Stmt := [
  .set 10 (k 1),
  .while (v 10 <' v 2) (statements [
    .set 11 (k 0),
    .while (v 11 <' v 2) (statements [
      .set 12 (v 11 +' v 10),
      .ite (v 2 <' v 12) (.set 12 (v 2)) .skip,
      .set 13 (v 11 +' k 2 *' v 10),
      .ite (v 2 <' v 13) (.set 13 (v 2)) .skip,
      .set 14 (v 11), .set 15 (v 12), .set 16 (v 11),
      .while (v 16 <' v 13) (statements [
        .set 17 (k 0),
        .ite (v 14 <' v 12)
          (.ite (v 15 <' v 13)
            (.ite (jobField 0 (M (v 5 +' v 15)) <' jobField 0 (M (v 5 +' v 14)))
              .skip (.set 17 (k 1))) (.set 17 (k 1))) .skip,
        .ite (v 17 =' k 1)
          (statements [.store (v 6 +' v 16) (M (v 5 +' v 14)), increment 14])
          (statements [.store (v 6 +' v 16) (M (v 5 +' v 15)), increment 15]),
        increment 16]),
      .set 11 (v 13)]),
    .set 11 (k 0),
    .while (v 11 <' v 2) (statements [
      .store (v 5 +' v 11) (M (v 6 +' v 11)), increment 11]),
    .set 10 (k 2 *' v 10)])]

/-- Phase 3 of `intervalBody`: per processing-time block, reverse heap traversal. -/
def heapPhase : List Stmt := [
  .set 10 (k 0),
  .while (v 10 <' v 2) (statements [
    .set 11 (jobField 0 (M (v 5 +' v 10))),
    .set 12 (v 10 +' k 1), .set 13 (k 1),
    .while (v 13 =' k 1)
      (.ite (v 12 <' v 2)
        (.ite (jobField 0 (M (v 5 +' v 12)) =' v 11) (increment 12) (.set 13 (k 0)))
        (.set 13 (k 0))),
    .set 13 (k 0), .set 14 (k 0), .set 15 (k 0), -- size, quotient, remainder
    .set 16 (v 12),
    .while (v 10 <' v 16) (statements [
      .set 16 (v 16 -' k 1), .set 17 (M (v 5 +' v 16)),
      increment 13, increment 15,
      .ite (v 15 =' v 1) (statements [increment 14, .set 15 (k 0)]) .skip,
      .store (v 7 +' v 13) (v 17), .set 18 (v 13),
      .set 19 (k 1),
      .while (v 19 =' k 1)
        (.ite (k 1 <' v 18) (statements [
          .set 20 (M (v 8 +' v 18)),
          ifLower (M (v 7 +' v 18)) (M (v 7 +' v 20))
            (statements [.set 21 (M (v 7 +' v 20)),
              .store (v 7 +' v 20) (M (v 7 +' v 18)),
              .store (v 7 +' v 18) (v 21), .set 18 (v 20)])
            (.set 19 (k 0))]) (.set 19 (k 0))),
      .set 18 (v 14),
      .ite (k 0 <' v 15) (increment 18) .skip,
      .ite (v 9 <' v 18 *' v 11) (statements [
        .set 18 (M (v 7 +' k 1)),
        .store (v 4 +' v 18) (jobField 1 (v 17) +' k 1),
        .store (v 7 +' k 1) (M (v 7 +' v 13)),
        .set 13 (v 13 -' k 1),
        .ite (v 15 =' k 0)
          (statements [.set 14 (v 14 -' k 1), .set 15 (v 1 -' k 1)])
          (.set 15 (v 15 -' k 1)),
        .set 18 (k 1), .set 19 (k 1),
        .while (v 19 =' k 1) (statements [
          .set 20 (k 2 *' v 18),
          .ite (v 20 ≤' v 13) (statements [
            .ite (v 20 <' v 13)
              (ifLower (M (v 7 +' v 20 +' k 1)) (M (v 7 +' v 20)) (increment 20) .skip) .skip,
            ifLower (M (v 7 +' v 20)) (M (v 7 +' v 18))
              (statements [.set 21 (M (v 7 +' v 18)),
                .store (v 7 +' v 18) (M (v 7 +' v 20)),
                .store (v 7 +' v 20) (v 21), .set 18 (v 20)])
              (.set 19 (k 0))]) (.set 19 (k 0))])]) .skip]),
    .set 10 (v 12)]),
  .set 0 (v 4)]

theorem intervalBody_eq : intervalBody = statements (initPhase ++ sortPhase ++ heapPhase) := rfl

end LawlerCompress.LM32

end -- Solutions.WIP_LM32_Phases

section -- Solutions.WIP_LM32_Encode
set_option autoImplicit false

namespace LawlerCompress.LM32
open Light LawlerCompress.TardyJobs

theorem flatMap3 {α : Type} (L : List α) (g : α → List ℕ) (hg : ∀ x, (g x).length = 3)
    (j f : ℕ) (hj : j < L.length) (hf : f < 3) :
    (L.flatMap g)[3 * j + f]? = (g L[j])[f]? := by
  induction L generalizing j with
  | nil => simp at hj
  | cons x L ih =>
    rw [List.flatMap_cons]
    rcases j with _ | j
    · rw [List.getElem?_append_left (by rw [hg]; omega)]; simp
    · rw [List.getElem?_append_right (by rw [hg]; omega), hg]
      simp only [List.length_cons] at hj
      rw [show 3 * (j + 1) + f - 3 = 3 * j + f by omega, ih j (by omega)]
      simp

theorem encode_eq {m : ℕ} (I : TardyJobs.Instance m) : encode I =
    (([m, I.n] ++ (List.finRange I.n).flatMap (fun j => [I.p j, I.d j, I.w j])).map
      (fun x : ℕ => (x : ℤ))) := by
  unfold encode
  simp [List.map_eq_flatMap]

theorem encode_length {m : ℕ} (I : TardyJobs.Instance m) : (encode I).length = header I := by
  rw [encode_eq]; simp [header, List.length_flatMap]; ring

theorem memOf_encode_0 {m : ℕ} (I : TardyJobs.Instance m) : memOf (encode I) 0 = m := by
  simp [memOf, encode_eq]

theorem memOf_encode_1 {m : ℕ} (I : TardyJobs.Instance m) : memOf (encode I) 1 = I.n := by
  simp [memOf, encode_eq]

theorem memOf_encode_job {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) (f : ℕ) (hf : f < 3) :
    memOf (encode I) (2 + 3 * j + f) = (([I.p j, I.d j, I.w j][f]?.getD 0 : ℕ) : ℤ) := by
  unfold memOf
  rw [encode_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    show 2 + 3 * (j : ℕ) + f = 3 * j + f + 2 by omega,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.add_sub_cancel]
  rw [flatMap3 _ _ (fun _ => rfl) j f (by simp) hf]
  simp only [List.getElem_finRange]
  rcases f with _ | _ | _ | f <;> simp

theorem memOf_encode_p {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) :
    memOf (encode I) (2 + 3 * j + 0) = I.p j := by
  rw [memOf_encode_job I j 0 (by omega)]; rfl

theorem memOf_encode_d {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) :
    memOf (encode I) (2 + 3 * j + 1) = I.d j := by
  rw [memOf_encode_job I j 1 (by omega)]; rfl

theorem memOf_encode_w {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) :
    memOf (encode I) (2 + 3 * j + 2) = I.w j := by
  rw [memOf_encode_job I j 2 (by omega)]; rfl

theorem dmax_ge {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) : I.d j ≤ dmax I :=
  Finset.le_sup (f := I.d) (Finset.mem_univ j)

end LawlerCompress.LM32

end -- Solutions.WIP_LM32_Encode

section -- Solutions.WIP_LM11R_Prog
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-! ## The value program -/

/-- Loop A: back up the input, overwrite `p` with `d`, identity permutation, total weight. -/
def loopA : Stmt := statements [
  .store (v 4 +' k 3 *' v 18) (M (k 2 +' k 3 *' v 18)),
  .store (v 4 +' k 3 *' v 18 +' k 1) (M (k 2 +' k 3 *' v 18 +' k 1)),
  .store (v 4 +' k 3 *' v 18 +' k 2) (M (k 2 +' k 3 *' v 18 +' k 2)),
  .store (k 2 +' k 3 *' v 18) (M (k 2 +' k 3 *' v 18 +' k 1)),
  .store (v 5 +' v 18) (v 18),
  .set 3 (v 3 +' M (k 2 +' k 3 *' v 18 +' k 2)),
  increment 18]

/-- Loop B: write the relabelled instance from the backup along the sorted permutation. -/
def loopB : Stmt := statements [
  .set 19 (M (v 5 +' v 18)),
  .store (k 2 +' k 3 *' v 18) (M (v 4 +' k 3 *' v 19)),
  .store (k 2 +' k 3 *' v 18 +' k 1) (M (v 4 +' k 3 *' v 19 +' k 1)),
  .store (k 2 +' k 3 *' v 18 +' k 2) (M (v 4 +' k 3 *' v 19 +' k 2)),
  increment 18]

/-- Loop C: clear the scratch region. -/
def loopC : Stmt := statements [.store (v 18) (k 0), increment 18]

def preA : List Stmt := [
  .set 2 (M (k 1)),
  .set 4 (k 18 +' k 6 *' v 2),
  .set 5 (k 18 +' k 4 *' v 2),
  .set 6 (k 18 +' k 5 *' v 2),
  .set 3 (k 0), .set 18 (k 0)]

/-- Relabel the input into a stably EDD-sorted instance (shared by both programs). -/
def prefixL : List Stmt := preA ++ [
  .while (v 18 <' v 2) loopA,
  statements sortPhase,
  .set 18 (k 0),
  .while (v 18 <' v 2) loopB]

def mainBody : Stmt := statements (prefixL ++ [
  .set 18 (k 2 +' k 3 *' v 2), .set 20 (k 18 +' k 9 *' v 2),
  .while (v 18 <' v 20) loopC,
  .call 3 [] 21,
  .set 0 (v 3 -' v 21)])

def valueProgram : Program := [mainBody, .skip, intervalBody, algorithmBody false]

/-! ## Transferring a run of the platform DP into `valueProgram` -/

def Calls2 : Stmt → Bool
  | .call p _ _ => p == 2
  | .seq a b => Calls2 a && Calls2 b
  | .ite _ a b => Calls2 a && Calls2 b
  | .while _ a => Calls2 a
  | _ => true

theorem calls2_alg : Calls2 (algorithmBody false) = true := by decide

theorem calls2_int : Calls2 intervalBody = true := by decide

structure LimLe (l l' : Limits) : Prop where
  word : l.word ≤ l'.word
  space : l.space ≤ l'.space
  depth : l.depth + 1 ≤ l'.depth

section Mono
variable {l l' : Limits} (h : LimLe l l')
include h

lemma expr_safe {σ : State} : ∀ {e : Expr}, e.Safe l σ → e.Safe l' σ
  | .const _, hs => le_trans hs h.word
  | .var _, _ => trivial
  | .op _ a b, hs => ⟨expr_safe hs.1, expr_safe hs.2.1, le_trans hs.2.2 h.word⟩
  | .load a, hs => ⟨expr_safe hs.1, hs.2.1, lt_of_lt_of_le hs.2.2 (by exact_mod_cast h.space)⟩

lemma cond_safe {σ : State} : ∀ {c : Cond}, c.Safe l σ → c.Safe l' σ
  | .lt _ _, hs => ⟨expr_safe h hs.1, expr_safe h hs.2⟩
  | .eq _ _, hs => ⟨expr_safe h hs.1, expr_safe h hs.2⟩

lemma addr {a : ℤ} (ha : l.Addr a) : l'.Addr a :=
  ⟨ha.1, lt_of_lt_of_le ha.2 (by exact_mod_cast h.space)⟩

theorem transfer {P P' : Program} (hP : P[2]? = some intervalBody)
    (hP' : P'[2]? = some intervalBody) {d : ℕ} {s : Stmt} {σ σ' : State} {c : ℕ}
    (hx : Exec l P d s σ σ' c) : Calls2 s = true → Exec l' P' (d + 1) s σ σ' c := by
  induction hx with
  | skip => intro _; exact .skip
  | set hs => intro _; exact .set (expr_safe h hs)
  | store ha he hA => intro _; exact .store (expr_safe h ha) (expr_safe h he) (addr h hA)
  | seq _ _ ih1 ih2 =>
    intro hc; simp only [Calls2, Bool.and_eq_true] at hc; exact .seq (ih1 hc.1) (ih2 hc.2)
  | iteTrue hc hh _ ih =>
    intro hc'; simp only [Calls2, Bool.and_eq_true] at hc'
    exact .iteTrue (cond_safe h hc) hh (ih hc'.1)
  | iteFalse hc hh _ ih =>
    intro hc'; simp only [Calls2, Bool.and_eq_true] at hc'
    exact .iteFalse (cond_safe h hc) hh (ih hc'.2)
  | whileFalse hc hh => intro _; exact .whileFalse (cond_safe h hc) hh
  | whileTrue hc hh _ _ ih1 ih2 =>
    intro hc'
    have : Calls2 _ = true := hc'
    simp only [Calls2] at this
    exact .whileTrue (cond_safe h hc) hh (ih1 this) (ih2 hc')
  | call ha hp hd _ ih =>
    rename_i p args x body k
    intro hc
    simp only [Calls2, beq_iff_eq] at hc
    subst hc
    rw [hP] at hp
    cases hp
    exact .call (fun e he => expr_safe h (ha e he)) hP' (by have := h.depth; omega)
      (ih calls2_int)

end Mono

/-- A run of `algorithm2Program` from `start J` yields a run of its body inside
`valueProgram` one level deeper. -/
theorem alg_body_run {l l' : Limits} (h : LimLe l l') {J : State} {T : ℕ} {Q : ℤ → Prop}
    (hE : Ends l algorithm2Program 0 entry J T (fun σ => Q (σ.loc 0))) :
    Ends l' valueProgram 2 (algorithmBody false) ⟨frame [], J.mem⟩ (T - 2)
      (fun σ => Q (σ.loc 0)) := by
  obtain ⟨σ', c, hx, hc, hq⟩ := hE
  unfold entry at hx
  cases hx with
  | call ha hp hd hb =>
    rename_i body k
    simp only [algorithm2Program, List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    refine ⟨_, k, transfer h rfl rfl hb calls2_alg, by simp at hc; omega, ?_⟩
    simpa using hq

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_Prog

section -- Solutions.WIP_LM11R_Relab
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

section
variable {m : ℕ} (I : Instance m)

/-- The instance with processing times replaced by due dates (sort key for the merge sort). -/
def keyInst : Instance m where
  n := I.n
  p := I.d
  d := I.d
  w := I.w
  p_pos := fun j => le_trans (I.p_pos j) (I.p_le_d j)
  w_pos := I.w_pos
  p_le_d := fun _ => le_rfl

variable (π : List (Fin I.n)) (hl : π.length = I.n)

/-- The relabelled instance: job `i` of `J` is job `π[i]` of `I`. -/
def relab : Instance m where
  n := I.n
  p := fun i => I.p (π[i.val]'(by omega))
  d := fun i => I.d (π[i.val]'(by omega))
  w := fun i => I.w (π[i.val]'(by omega))
  p_pos := fun _ => I.p_pos _
  w_pos := fun _ => I.w_pos _
  p_le_d := fun _ => I.p_le_d _


noncomputable def relabEquiv (hnd : π.Nodup) : Fin (relab I π hl).n ≃ Fin I.n :=
  have hinj : Function.Injective (fun i : Fin I.n => π[i.val]'(by omega)) := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hab)
  Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩

theorem relabEquiv_apply (hnd : π.Nodup) (i : Fin (relab I π hl).n) :
    relabEquiv I π hl hnd i = π[i.val]'(by have := i.isLt; simp [relab] at this; omega) := rfl

theorem relab_fields (hnd : π.Nodup) (i : Fin (relab I π hl).n) :
    (relab I π hl).p i = I.p (relabEquiv I π hl hnd i) ∧
    (relab I π hl).d i = I.d (relabEquiv I π hl hnd i) ∧
    (relab I π hl).w i = I.w (relabEquiv I π hl hnd i) := ⟨rfl, rfl, rfl⟩

theorem relab_EDD
    (hs : π.Pairwise (fun i j => I.d i < I.d j ∨ (I.d i = I.d j ∧ i < j))) :
    EDD (relab I π hl) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · have := List.pairwise_iff_getElem.1 hs a.val b.val
      (by have := a.isLt; simp [relab] at this; omega)
      (by have := b.isLt; simp [relab] at this; omega) h
    show I.d _ ≤ I.d _
    rcases this with h1 | ⟨h1, -⟩ <;> omega

theorem relab_dmax (hnd : π.Nodup) : dmax (relab I π hl) = dmax I := by
  unfold dmax
  have : (relab I π hl).d = I.d ∘ (relabEquiv I π hl hnd) := rfl
  rw [this]
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := I.d) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := I.d ∘ (relabEquiv I π hl hnd))
      (Finset.mem_univ ((relabEquiv I π hl hnd).symm j))
    simpa using this

theorem relab_totalWeight (hnd : π.Nodup) : totalWeight (relab I π hl) = totalWeight I := by
  unfold totalWeight
  rw [← (relabEquiv I π hl hnd).sum_comp]
  rfl

theorem relab_wordBase (hnd : π.Nodup) : wordBase (relab I π hl) = wordBase I := by
  unfold wordBase
  rw [relab_dmax I π hl hnd, relab_totalWeight I π hl hnd]; rfl

theorem relab_timeBound (hnd : π.Nodup) (C : ℕ) : timeBound (relab I π hl) C = timeBound I C := by
  unfold timeBound sizeTerm
  rw [relab_dmax I π hl hnd]; rfl

theorem relab_baseSpace (hnd : π.Nodup) (C : ℕ) : baseSpace (relab I π hl) C = baseSpace I C := by
  unfold baseSpace
  rw [relab_dmax I π hl hnd]; rfl

theorem relab_limits (hnd : π.Nodup) (c S D : ℕ) : limits (relab I π hl) c S D = limits I c S D := by
  unfold limits; rw [relab_wordBase I π hl hnd]

end

theorem memOf_encode_high {m : ℕ} (I : Instance m) (a : ℕ) (ha : header I ≤ a) :
    memOf (encode I) a = 0 := by
  unfold memOf
  rw [List.getD_eq_default _ _ (by rw [encode_length]; exact ha)]

/-- Characterise `memOf (encode I)` pointwise. -/
theorem mem_eq_encode {m : ℕ} (I : Instance m) (μ : ℕ → ℤ)
    (h0 : μ 0 = m) (h1 : μ 1 = I.n)
    (hp : ∀ j : Fin I.n, μ (2 + 3 * j) = I.p j)
    (hd : ∀ j : Fin I.n, μ (2 + 3 * j + 1) = I.d j)
    (hw : ∀ j : Fin I.n, μ (2 + 3 * j + 2) = I.w j)
    (hhi : ∀ a, header I ≤ a → μ a = 0) : μ = memOf (encode I) := by
  funext a
  rcases Nat.lt_or_ge a (header I) with ha | ha
  · rcases Nat.lt_or_ge a 2 with h2 | h2
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · rw [h0, memOf_encode_0]
      · rw [h1, memOf_encode_1]
    · have hj : (a - 2) / 3 < I.n := by unfold header at ha; omega
      set j : Fin I.n := ⟨(a - 2) / 3, hj⟩
      have hf := Nat.mod_lt (a - 2) (show 3 > 0 by norm_num)
      have ea : a = 2 + 3 * (j : ℕ) + (a - 2) % 3 := by simp only [j]; omega
      rcases (show (a - 2) % 3 = 0 ∨ (a - 2) % 3 = 1 ∨ (a - 2) % 3 = 2 by omega) with
        h | h | h <;> rw [h] at ea <;> rw [ea]
      · rw [memOf_encode_p, ← hp j]; rfl
      · rw [memOf_encode_d, hd j]
      · rw [memOf_encode_w, hw j]
  · rw [hhi a ha, memOf_encode_high I a ha]

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_Relab

section -- Solutions.WIP_LM11R_LoopA
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- partial sums of weights -/
def wPre {m : ℕ} (I : Instance m) (i : ℕ) : ℕ :=
  ∑ j : Fin I.n, if (j : ℕ) < i then I.w j else 0

theorem wPre_zero {m : ℕ} (I : Instance m) : wPre I 0 = 0 := by simp [wPre]

theorem wPre_succ {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) :
    wPre I (i + 1) = wPre I i + I.w ⟨i, hi⟩ := by
  unfold wPre
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin I.n)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin I.n))]
  simp only [lt_add_iff_pos_right, Nat.lt_irrefl, if_false, add_zero, zero_lt_one, if_true]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
  by_cases h : (j : ℕ) < i
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem wPre_n {m : ℕ} (I : Instance m) : wPre I I.n = totalWeight I := by
  unfold wPre totalWeight; simp

theorem wPre_le {m : ℕ} (I : Instance m) (i : ℕ) : wPre I i ≤ totalWeight I := by
  unfold wPre totalWeight
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega

theorem le_wordBase_d {m : ℕ} (I : Instance m) (j : Fin I.n) : I.d j ≤ wordBase I := by
  have := dmax_ge I j; unfold wordBase<;> omega

theorem le_wordBase_p {m : ℕ} (I : Instance m) (j : Fin I.n) : I.p j ≤ wordBase I :=
  le_trans (I.p_le_d j) (le_wordBase_d I j)

theorem le_wordBase_w {m : ℕ} (I : Instance m) (j : Fin I.n) : I.w j ≤ wordBase I := by
  have : I.w j ≤ totalWeight I := by
    unfold totalWeight
    exact Finset.single_le_sum (f := I.w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold wordBase<;> omega

theorem toNat_add_cast (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
theorem toNat_cast' (a : ℕ) : ((a : ℤ)).toNat = a := by omega

/-- Arithmetic simp set: pull additions and multiplications of naturals into the cast. -/
theorem cast_add' (a b : ℕ) : (a : ℤ) + (b : ℤ) = ((a + b : ℕ) : ℤ) := by push_cast; rfl
theorem cast_mul' (a b : ℕ) : (a : ℤ) * (b : ℤ) = ((a * b : ℕ) : ℤ) := by push_cast; rfl

section
variable {m : ℕ} (I : Instance m)

def RegsA (loc : ℕ → ℤ) : Prop :=
  loc 2 = ((I.n : ℕ) : ℤ) ∧ loc 4 = ((18 + 6 * I.n : ℕ) : ℤ) ∧
  loc 5 = ((18 + 4 * I.n : ℕ) : ℤ) ∧ loc 6 = ((18 + 5 * I.n : ℕ) : ℤ)

def InvA (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = I.n - i ∧ i ≤ I.n ∧ RegsA I σ.loc ∧ σ.loc 18 = ((i : ℕ) : ℤ) ∧
    σ.loc 3 = ((wPre I i : ℕ) : ℤ) ∧
    σ.mem 0 = m ∧ σ.mem 1 = I.n ∧
    (∀ j : Fin I.n, σ.mem (2 + 3 * j) = if (j : ℕ) < i then I.d j else I.p j) ∧
    (∀ j : Fin I.n, σ.mem (2 + 3 * j + 1) = I.d j) ∧
    (∀ j : Fin I.n, σ.mem (2 + 3 * j + 2) = I.w j) ∧
    (∀ j : Fin I.n, (j : ℕ) < i → σ.mem (18 + 6 * I.n + 3 * j) = I.p j ∧
      σ.mem (18 + 6 * I.n + 3 * j + 1) = I.d j ∧ σ.mem (18 + 6 * I.n + 3 * j + 2) = I.w j) ∧
    (∀ j, j < i → σ.mem (18 + 4 * I.n + j) = (j : ℤ)) ∧
    (∀ a, 18 + 9 * I.n ≤ a → σ.mem a = 0)

end

theorem loopA_spec {m : ℕ} (I : Instance m) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hwb : (wordBase I : ℤ) ≤ lim.word)
    (hsp : 20 + 9 * I.n ≤ lim.space) :
    ∀ r σ, InvA I r σ → Ends lim P d (.while (v 18 <' v 2) loopA)
      σ (r * (3 + 1 + 100) + 3 + 1) (InvA I 0) := by
  apply ends_while (InvA I) 100
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, ⟨l2, l4, l5, l6⟩, l18, l3, h0, h1, hp, hd, hw', hbk, hpm, hhi⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, l2] at hc
    have hi' : i < I.n := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hspz : (20 + 9 * I.n : ℤ) ≤ lim.space := by exact_mod_cast hsp
    have ep := hp ⟨i, hi'⟩
    have ed := hd ⟨i, hi'⟩
    have ew := hw' ⟨i, hi'⟩
    simp only [lt_irrefl, if_false] at ep ed ew
    have bp := le_wordBase_p I ⟨i, hi'⟩
    have bd := le_wordBase_d I ⟨i, hi'⟩
    have bw := le_wordBase_w I ⟨i, hi'⟩
    simp only [loopA, statements_cons, statements_nil, increment]
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l4, l18, abs_le]<;> omega
    · simp [l18, abs_le, Limits.Addr]<;> omega
    · simp [l4, l18, Limits.Addr]<;> omega
    intro μ1 hμ1
    simp only [Expr.val, Op.eval, l4, l18, cast_add', cast_mul', toNat_cast', ep] at hμ1
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l4, l18, abs_le]<;> omega
    · simp [l18, abs_le, Limits.Addr]<;> omega
    · simp [l4, l18, Limits.Addr]<;> omega
    intro μ2 hμ2
    simp (disch := omega) only [Expr.val, Op.eval, l4, l18, cast_add', cast_mul', toNat_cast',
      hμ1, Function.update_of_ne, ed] at hμ2
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l4, l18, abs_le]<;> omega
    · simp [l18, abs_le, Limits.Addr]<;> omega
    · simp [l4, l18, Limits.Addr]<;> omega
    intro μ3 hμ3
    simp (disch := omega) only [Expr.val, Op.eval, l4, l18, cast_add', cast_mul', toNat_cast',
      hμ2, Function.update_of_ne, ew] at hμ3
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l18, abs_le]<;> omega
    · simp [l18, abs_le, Limits.Addr]<;> omega
    · simp [l18, Limits.Addr]<;> omega
    intro μ4 hμ4
    simp (disch := omega) only [Expr.val, Op.eval, l4, l18, cast_add', cast_mul', toNat_cast',
      hμ3, Function.update_of_ne, ed] at hμ4
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l5, l18, abs_le]<;> omega
    · simp [l18, abs_le]<;> omega
    · simp [l5, l18, Limits.Addr]<;> omega
    intro μ5 hμ5
    simp (disch := omega) only [Expr.val, Op.eval, l5, l18, cast_add', cast_mul', toNat_cast']
      at hμ5
    have r5 : μ5 (2 + 3 * i + 2) = I.w ⟨i, hi'⟩ := by
      rw [hμ5, hμ4]; simp (disch := omega) only [Function.update_of_ne, Function.update_self, ew]
    have hW := wPre_le I (i + 1)
    have hWs := wPre_succ I i hi'
    have bW : totalWeight I ≤ wordBase I := by unfold wordBase<;> omega
    refine ends_setV ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, l3, l18, cast_add', cast_mul', toNat_cast', r5,
        Limits.Addr, abs_le]
      push_cast at hspz hwb ⊢
      refine ⟨trivial, ?_⟩
      and_intros <;> first | trivial | omega
    intro loc1 hloc1
    simp only [Expr.val, Op.eval, l3, l18, cast_add', cast_mul', toNat_cast', r5] at hloc1
    refine ends_setB ?_ (by simp) ?_
    · simp [hloc1, l18, abs_le]<;> omega
    refine ends_skip ⟨i + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hloc1, l2, l4, l5, l6]
    · simp [hloc1, l18]
    · simp [hloc1, hWs]
    · simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne, h0]
    · simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne, h1]
    · intro j
      have hj := j.isLt
      by_cases hji : (j : ℕ) = i
      · have : j = ⟨i, hi'⟩ := Fin.ext hji
        subst this
        simp (disch := omega) only [hμ5, hμ4, Function.update_of_ne, Function.update_self]
        simp
      · simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne]
        rw [hp j]
        simp only [show ((j : ℕ) < i + 1) ↔ ((j : ℕ) < i) by omega]
    · intro j
      have hj := j.isLt
      simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne]
      exact hd j
    · intro j
      have hj := j.isLt
      simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne]
      exact hw' j
    · intro j hj1
      have hj := j.isLt
      by_cases hji : (j : ℕ) = i
      · have : j = ⟨i, hi'⟩ := Fin.ext hji
        subst this
        simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne,
          Function.update_self]
        exact ⟨trivial, trivial, trivial⟩
      · simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne]
        exact hbk j (by omega)
    · intro j hj1
      by_cases hji : j = i
      · subst hji
        simp (disch := omega) only [hμ5, Function.update_self]
      · simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne]
        exact hpm j (by omega)
    · intro a ha
      simp (disch := omega) only [hμ5, hμ4, hμ3, hμ2, hμ1, Function.update_of_ne]
      exact hhi a ha
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, l2] at hc
    have hi' : i = I.n := by push_cast at hc<;> omega
    subst hi'
    exact ⟨I.n, by omega, le_rfl, ⟨l2, l4, l5, l6⟩, l18, l3, h0, h1, hp, hd, hw', hbk, hpm, hhi⟩

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_LoopA

section -- Solutions.WIP_LM11R_LoopB
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

def InvB {m : ℕ} (I : Instance m) (π : List (Fin I.n)) (hl : π.length = I.n) (W : ℕ) (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = I.n - i ∧ i ≤ I.n ∧
    σ.loc 2 = ((I.n : ℕ) : ℤ) ∧ σ.loc 4 = ((18 + 6 * I.n : ℕ) : ℤ) ∧
    σ.loc 5 = ((18 + 4 * I.n : ℕ) : ℤ) ∧ σ.loc 3 = ((W : ℕ) : ℤ) ∧
    σ.loc 18 = ((i : ℕ) : ℤ) ∧
    σ.mem 0 = m ∧ σ.mem 1 = I.n ∧
    (∀ j (hj : j < I.n), j < i → σ.mem (2 + 3 * j) = I.p (π[j]'(by rw [hl]; exact hj)) ∧
      σ.mem (2 + 3 * j + 1) = I.d (π[j]'(by rw [hl]; exact hj)) ∧
      σ.mem (2 + 3 * j + 2) = I.w (π[j]'(by rw [hl]; exact hj))) ∧
    (∀ j : Fin I.n, σ.mem (18 + 6 * I.n + 3 * j) = I.p j ∧
      σ.mem (18 + 6 * I.n + 3 * j + 1) = I.d j ∧ σ.mem (18 + 6 * I.n + 3 * j + 2) = I.w j) ∧
    (∀ j (hj : j < I.n), σ.mem (18 + 4 * I.n + j) = ((π[j]'(by rw [hl]; exact hj) : ℕ) : ℤ)) ∧
    (∀ a, 18 + 9 * I.n ≤ a → σ.mem a = 0)

theorem loopB_spec {m : ℕ} (I : Instance m) (π : List (Fin I.n)) (hl : π.length = I.n) (W : ℕ)
    (lim : Limits) (P : Program) (d : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hwb : (wordBase I : ℤ) ≤ lim.word)
    (hsp : 20 + 9 * I.n ≤ lim.space) :
    ∀ r σ, InvB I π hl W r σ → Ends lim P d (.while (v 18 <' v 2) loopB)
      σ (r * (3 + 1 + 100) + 3 + 1) (InvB I π hl W 0) := by
  apply ends_while (InvB I π hl W) 100
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, l2, l4, l5, l3, l18, h0, h1, hJ, hbk, hpm, hhi⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, l2] at hc
    have hi' : i < I.n := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hspz : (20 + 9 * I.n : ℤ) ≤ lim.space := by exact_mod_cast hsp
    set q := π[i]'(by omega) with hq
    have hqn := q.isLt
    have eq := hpm i hi'
    rw [← hq] at eq
    obtain ⟨bp, bd, bw⟩ := hbk q
    have Bp := le_wordBase_p I q
    have Bd := le_wordBase_d I q
    have Bw := le_wordBase_w I q
    simp only [loopB, statements_cons, statements_nil, increment]
    refine ends_setV ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, l5, l18, cast_add', cast_mul', toNat_cast',
        Limits.Addr, abs_le]
      push_cast at hspz hwb ⊢
      and_intros <;> first | trivial | omega
    intro loc1 hloc1
    simp only [Expr.val, Op.eval, l5, l18, cast_add', cast_mul', toNat_cast', eq] at hloc1
    have m19 : loc1 19 = ((q : ℕ) : ℤ) := by simp [hloc1]
    have m18 : loc1 18 = ((i : ℕ) : ℤ) := by simp [hloc1, l18]
    have m4 : loc1 4 = ((18 + 6 * I.n : ℕ) : ℤ) := by simp [hloc1, l4]
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m18, cast_add', cast_mul', toNat_cast', abs_le]
      push_cast at hspz hwb ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.Safe, Expr.val, Op.eval, m4, m19, cast_add', cast_mul', toNat_cast',
        Limits.Addr, abs_le]
      push_cast at hspz hwb ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.val, Op.eval, m18, cast_add', cast_mul', toNat_cast', Limits.Addr]
      push_cast at hspz ⊢
      omega
    intro μ1 hμ1
    simp only [Expr.val, Op.eval, m4, m18, m19, cast_add', cast_mul', toNat_cast', bp] at hμ1
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m18, cast_add', cast_mul', toNat_cast', abs_le]
      push_cast at hspz hwb ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.Safe, Expr.val, Op.eval, m4, m19, cast_add', cast_mul', toNat_cast',
        Limits.Addr, abs_le]
      push_cast at hspz hwb ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.val, Op.eval, m18, cast_add', cast_mul', toNat_cast', Limits.Addr]
      push_cast at hspz ⊢
      omega
    intro μ2 hμ2
    simp (disch := omega) only [Expr.val, Op.eval, m4, m18, m19, cast_add', cast_mul',
      toNat_cast', hμ1, Function.update_of_ne, bd] at hμ2
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m18, cast_add', cast_mul', toNat_cast', abs_le]
      push_cast at hspz hwb ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.Safe, Expr.val, Op.eval, m4, m19, cast_add', cast_mul', toNat_cast',
        Limits.Addr, abs_le]
      push_cast at hspz hwb ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.val, Op.eval, m18, cast_add', cast_mul', toNat_cast', Limits.Addr]
      push_cast at hspz ⊢
      omega
    intro μ3 hμ3
    simp (disch := omega) only [Expr.val, Op.eval, m4, m18, m19, cast_add', cast_mul',
      toNat_cast', hμ2, Function.update_of_ne, bw] at hμ3
    refine ends_setB ?_ (by simp) ?_
    · simp [m18, abs_le]; omega
    refine ends_skip ⟨i + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hloc1, l2]
    · simp [hloc1, l4]
    · simp [hloc1, l5]
    · simp [hloc1, l3]
    · simp [m18]
    · simp (disch := omega) only [hμ3, Function.update_of_ne, h0]
    · simp (disch := omega) only [hμ3, Function.update_of_ne, h1]
    · intro j hjn hj1
      by_cases hji : j = i
      · subst hji
        simp (disch := omega) only [hμ3, Function.update_of_ne, Function.update_self]
        exact ⟨rfl, rfl, rfl⟩
      · simp (disch := omega) only [hμ3, Function.update_of_ne]
        exact hJ j hjn (by omega)
    · intro j
      have hj := j.isLt
      simp (disch := omega) only [hμ3, Function.update_of_ne]
      exact hbk j
    · intro j hj
      simp (disch := omega) only [hμ3, Function.update_of_ne]
      exact hpm j hj
    · intro a ha
      simp (disch := omega) only [hμ3, Function.update_of_ne]
      exact hhi a ha
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, l2] at hc
    have hi' : i = I.n := by omega
    subst hi'
    exact ⟨I.n, by omega, le_rfl, l2, l4, l5, l3, l18, h0, h1, hJ, hbk, hpm, hhi⟩

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_LoopB

section -- Solutions.WIP_LM11R_LoopC
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

def InvC (n W : ℕ) (μB loc0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ a0, r = 18 + 9 * n - a0 ∧ 2 + 3 * n ≤ a0 ∧ a0 ≤ 18 + 9 * n ∧
    σ.loc 18 = ((a0 : ℕ) : ℤ) ∧ σ.loc 20 = ((18 + 9 * n : ℕ) : ℤ) ∧
    σ.loc 3 = ((W : ℕ) : ℤ) ∧
    (∀ a, a < 2 + 3 * n → σ.mem a = μB a) ∧
    (∀ a, 2 + 3 * n ≤ a → a < a0 → σ.mem a = 0) ∧
    (∀ a, 18 + 9 * n ≤ a → σ.mem a = μB a) ∧
    (∀ x, x ≠ 18 → σ.loc x = loc0 x)

theorem loopC_spec (n W : ℕ) (μB loc0 : ℕ → ℤ) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsp : 20 + 9 * n ≤ lim.space) :
    ∀ r σ, InvC n W μB loc0 r σ → Ends lim P d (.while (v 18 <' v 20) loopC)
      σ (r * (3 + 1 + 20) + 3 + 1) (InvC n W μB loc0 0) := by
  apply ends_while (InvC n W μB loc0) 20
  rintro r ⟨loc, μ⟩ ⟨a0, rfl, h1, h2, l18, l20, l3, hlo, hmid, hhi, hfl⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, l20] at hc
    have hc' : a0 < 18 + 9 * n := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hspz : (20 + 9 * n : ℤ) ≤ lim.space := by exact_mod_cast hsp
    simp only [loopC, statements_cons, statements_nil, increment]
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp
    · simp only [Expr.Safe]; push_cast at hspz hw ⊢; omega
    · simp only [Expr.val, l18, Limits.Addr]; push_cast at hspz ⊢; omega
    intro μ1 hμ1
    simp only [Expr.val, l18, toNat_cast'] at hμ1
    refine ends_setB ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, l18, abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    refine ends_skip ⟨a0 + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [l18]
    · simp [l20]
    · simp [l3]
    · intro a ha
      simp (disch := omega) only [hμ1, Function.update_of_ne]
      exact hlo a ha
    · intro a ha1 ha2
      by_cases h : a = a0
      · subst h; simp [hμ1]
      · simp (disch := omega) only [hμ1, Function.update_of_ne]
        exact hmid a ha1 (by omega)
    · intro a ha
      simp (disch := omega) only [hμ1, Function.update_of_ne]
      exact hhi a ha
    · intro x hx
      simp only [Function.update_apply, hx, if_false]
      exact hfl x hx
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, l20] at hc
    have : a0 = 18 + 9 * n := by omega
    subst this
    exact ⟨18 + 9 * n, by omega, h1, h2, l18, l20, l3, hlo, hmid, hhi, hfl⟩

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_LoopC

section -- Solutions.WIP_LM32S_Model
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs

/-- Lexicographic order on (key, index). -/
def R (kf : ℤ → ℤ) (x y : ℤ) : Prop := kf x < kf y ∨ (kf x = kf y ∧ x < y)

/-- The merge performed by the program: take from the right only if its key is strictly
smaller. -/
def mergeK (kf : ℤ → ℤ) : List ℤ → List ℤ → List ℤ
  | [], l2 => l2
  | a :: l1, [] => a :: l1
  | a :: l1, b :: l2 =>
    if kf b < kf a then b :: mergeK kf (a :: l1) l2 else a :: mergeK kf l1 (b :: l2)
termination_by l1 l2 => l1.length + l2.length

theorem mergeK_nil_right (kf : ℤ → ℤ) (l : List ℤ) : mergeK kf l [] = l := by
  cases l <;> simp [mergeK]

theorem mergeK_length (kf : ℤ → ℤ) : ∀ (l1 l2 : List ℤ),
    (mergeK kf l1 l2).length = l1.length + l2.length
  | [], l2 => by simp [mergeK]
  | a :: l1, [] => by simp [mergeK]
  | a :: l1, b :: l2 => by
    rw [mergeK]
    split_ifs
    · simp [mergeK_length kf (a :: l1) l2]; omega
    · simp [mergeK_length kf l1 (b :: l2)]; omega
termination_by l1 l2 => l1.length + l2.length

theorem mem_mergeK (kf : ℤ → ℤ) : ∀ (l1 l2 : List ℤ) (z : ℤ),
    z ∈ mergeK kf l1 l2 ↔ z ∈ l1 ∨ z ∈ l2
  | [], l2, z => by simp [mergeK]
  | a :: l1, [], z => by simp [mergeK]
  | a :: l1, b :: l2, z => by
    rw [mergeK]
    split_ifs
    · simp only [List.mem_cons, mem_mergeK kf (a :: l1) l2 z]; tauto
    · simp only [List.mem_cons, mem_mergeK kf l1 (b :: l2) z]; tauto
termination_by l1 l2 => l1.length + l2.length

theorem pairwise_mergeK (kf : ℤ → ℤ) : ∀ (l1 l2 : List ℤ),
    l1.Pairwise (R kf) → l2.Pairwise (R kf) → (∀ x ∈ l1, ∀ y ∈ l2, x < y) →
    (mergeK kf l1 l2).Pairwise (R kf)
  | [], l2, _, h2, _ => by simpa [mergeK] using h2
  | a :: l1, [], h1, _, _ => by simpa [mergeK] using h1
  | a :: l1, b :: l2, h1, h2, hx => by
    rw [mergeK]
    rw [List.pairwise_cons] at h1 h2
    split_ifs with hab
    · rw [List.pairwise_cons]
      refine ⟨?_, pairwise_mergeK kf (a :: l1) l2 (List.pairwise_cons.2 h1) h2.2
        (fun x hx1 y hy => hx x hx1 y (List.mem_cons_of_mem _ hy))⟩
      intro z hz
      rw [mem_mergeK] at hz
      rcases hz with hz | hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact Or.inl hab
        · have := h1.1 z hz
          unfold R at this ⊢; left; rcases this with h | ⟨h, -⟩ <;> omega
      · exact h2.1 z hz
    · rw [List.pairwise_cons]
      refine ⟨?_, pairwise_mergeK kf l1 (b :: l2) h1.2 (List.pairwise_cons.2 h2)
        (fun x hx1 y hy => hx x (List.mem_cons_of_mem _ hx1) y hy)⟩
      intro z hz
      rw [mem_mergeK] at hz
      have hab' : a < b := hx a (by simp) b (by simp)
      rcases hz with hz | hz
      · exact h1.1 z hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · unfold R; omega
        · have := h2.1 z hz
          unfold R at this ⊢; omega
termination_by l1 l2 => l1.length + l2.length

theorem mergeK_drop_left (kf : ℤ → ℤ) (l1 l2 : List ℤ) (i j : ℕ) (hi : i < l1.length)
    (hc : l2.length ≤ j ∨ ∀ (hj : j < l2.length), ¬ kf l2[j] < kf l1[i]) :
    mergeK kf (l1.drop i) (l2.drop j) = l1[i] :: mergeK kf (l1.drop (i + 1)) (l2.drop j) := by
  rw [List.drop_eq_getElem_cons hi]
  rcases Nat.lt_or_ge j l2.length with hj | hj
  · rw [List.drop_eq_getElem_cons hj, mergeK]
    have := hc.resolve_left (by omega) hj
    rw [if_neg this]
  · rw [List.drop_eq_nil_of_le hj, mergeK_nil_right, mergeK_nil_right]

theorem mergeK_drop_right (kf : ℤ → ℤ) (l1 l2 : List ℤ) (i j : ℕ) (hj : j < l2.length)
    (hc : l1.length ≤ i ∨ ∀ (hi : i < l1.length), kf l2[j] < kf l1[i]) :
    mergeK kf (l1.drop i) (l2.drop j) = l2[j] :: mergeK kf (l1.drop i) (l2.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj]
  rcases Nat.lt_or_ge i l1.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi, mergeK]
    have := hc.resolve_left (by omega) hi
    rw [if_pos this]
  · rw [List.drop_eq_nil_of_le hi]; simp [mergeK]

theorem drop_cons_info {l r : List ℤ} {t : ℕ} {x : ℤ} (h : l.drop t = x :: r) :
    l.getD t 0 = x ∧ l.drop (t + 1) = r := by
  constructor
  · have := congrArg List.head? h
    rw [List.head?_drop] at this
    simp [List.getD_eq_getElem?_getD, this]
  · rw [← List.drop_drop, h]; simp

/-- A sorted block holding exactly the indices `[s, s+len)`. -/
def Blk (kf : ℤ → ℤ) (A : List ℤ) (s len : ℕ) : Prop :=
  A.length = len ∧ A.Pairwise (R kf) ∧ ∀ x ∈ A, (s : ℤ) ≤ x ∧ x < s + len

theorem blk_nil (kf : ℤ → ℤ) (s : ℕ) : Blk kf [] s 0 := by simp [Blk]

theorem merge_blk (kf : ℤ → ℤ) (A B : List ℤ) (s a b : ℕ) (hA : Blk kf A s a)
    (hB : Blk kf B (s + a) b) : Blk kf (mergeK kf A B) s (a + b) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨hB1, hB2, hB3⟩ := hB
  refine ⟨by rw [mergeK_length]; omega, pairwise_mergeK kf A B hA2 hB2 ?_, ?_⟩
  · intro x hx y hy
    have := hA3 x hx; have := hB3 y hy; push_cast at *; omega
  · intro z hz
    rw [mem_mergeK] at hz
    rcases hz with hz | hz
    · have := hA3 z hz; push_cast; omega
    · have := hB3 z hz; push_cast at *; omega

/-- The slice of memory `[base, base+len)` as a list. -/
def slice (μ : ℕ → ℤ) (base len : ℕ) : List ℤ := (List.range len).map (fun t => μ (base + t))

@[simp] theorem slice_length (μ : ℕ → ℤ) (base len : ℕ) : (slice μ base len).length = len := by
  simp [slice]

theorem slice_getElem (μ : ℕ → ℤ) (base len t : ℕ) (h : t < (slice μ base len).length) :
    (slice μ base len)[t] = μ (base + t) := by
  simp [slice]

theorem slice_congr (μ μ' : ℕ → ℤ) (base len : ℕ)
    (h : ∀ t < len, μ (base + t) = μ' (base + t)) : slice μ base len = slice μ' base len := by
  unfold slice
  apply List.map_congr_left
  intro t ht; exact h t (List.mem_range.1 ht)

theorem slice_eq (μ : ℕ → ℤ) (base len : ℕ) (l : List ℤ) (hl : l.length = len)
    (h : ∀ t < len, μ (base + t) = l.getD t 0) : slice μ base len = l := by
  apply List.ext_getElem (by simp [hl])
  intro t h1 h2
  rw [slice_getElem, h t (by simpa using h1)]
  simp [List.getD_eq_getElem?_getD, h2]

/-- Every width-`w` block of the array at `base` is sorted and holds its own index range. -/
def GoodW (kf : ℤ → ℤ) (μ : ℕ → ℤ) (base n w : ℕ) : Prop :=
  ∀ b, b * w < n → Blk kf (slice μ (base + b * w) (min w (n - b * w))) (b * w) (min w (n - b * w))

theorem goodW_one (kf : ℤ → ℤ) (μ : ℕ → ℤ) (base n : ℕ)
    (h : ∀ i < n, μ (base + i) = i) : GoodW kf μ base n 1 := by
  intro b hb
  have e : min 1 (n - b * 1) = 1 := by omega
  rw [e]
  have : slice μ (base + b * 1) 1 = [(b : ℤ)] := by
    simp [slice, List.range_one]; rw [h b (by omega)]
  rw [this]
  refine ⟨rfl, by simp, ?_⟩
  simp

/-- The block merged at block start `s` in a pass of width `w`. -/
theorem pass_blk (kf : ℤ → ℤ) (μ : ℕ → ℤ) (base n w s : ℕ) (hw : 1 ≤ w)
    (hG : GoodW kf μ base n w) (b : ℕ) (hs : s = b * (2 * w)) (hsn : s < n) :
    Blk kf (mergeK kf (slice μ (base + s) (min (s + w) n - s))
      (slice μ (base + min (s + w) n) (min (s + 2 * w) n - min (s + w) n)))
      s (min (s + 2 * w) n - s) := by
  have h1 := hG (2 * b) (by rw [hs] at hsn; nlinarith)
  have e1 : 2 * b * w = s := by rw [hs]; ring
  rw [e1] at h1
  have e2 : min w (n - s) = min (s + w) n - s := by omega
  rw [e2] at h1
  have e3 : min (s + 2 * w) n - s = (min (s + w) n - s) + (min (s + 2 * w) n - min (s + w) n) := by
    omega
  rw [e3]
  apply merge_blk kf _ _ s _ _ h1
  rcases Nat.lt_or_ge (s + w) n with h | h
  · have h2 := hG (2 * b + 1) (by rw [show (2 * b + 1) * w = s + w by rw [hs]; ring]; exact h)
    rw [show (2 * b + 1) * w = s + w by rw [hs]; ring] at h2
    have e4 : min (s + w) n = s + w := by omega
    rw [e4, show s + (s + w - s) = s + w by omega]
    rw [show min (s + 2 * w) n - (s + w) = min w (n - (s + w)) by omega]
    exact h2
  · have e4 : min (s + 2 * w) n - min (s + w) n = 0 := by omega
    rw [e4]
    simp [slice, Blk]

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Model

section -- Solutions.WIP_LM32S_Merge
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- The inner merge loop of `sortPhase`. -/
def mergeLoop : Stmt :=
  .while (v 16 <' v 13) (statements [
    .set 17 (k 0),
    .ite (v 14 <' v 12)
      (.ite (v 15 <' v 13)
        (.ite (jobField 0 (M (v 5 +' v 15)) <' jobField 0 (M (v 5 +' v 14)))
          .skip (.set 17 (k 1))) (.set 17 (k 1))) .skip,
    .ite (v 17 =' k 1)
      (statements [.store (v 6 +' v 16) (M (v 5 +' v 14)), increment 14])
      (statements [.store (v 6 +' v 16) (M (v 5 +' v 15)), increment 15]),
    increment 16])

/-- Invariant of the merge loop. -/
def MInv (kf : ℤ → ℤ) (S0 s mid e : ℕ) (loc0 μb : ℕ → ℤ) (L1 L2 : List ℤ) (r : ℕ)
    (σ : State) : Prop :=
  ∃ i j : ℕ, r = e - s - (i + j) ∧ i ≤ mid - s ∧ j ≤ e - mid ∧
    σ.loc 14 = ((s + i : ℕ) : ℤ) ∧ σ.loc 15 = ((mid + j : ℕ) : ℤ) ∧
    σ.loc 16 = ((s + i + j : ℕ) : ℤ) ∧
    (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → σ.loc x = loc0 x) ∧
    (∀ a, (a < S0 + s ∨ S0 + e ≤ a) → σ.mem a = μb a) ∧
    (∀ t < i + j, σ.mem (S0 + s + t) = (mergeK kf L1 L2).getD t 0) ∧
    (mergeK kf L1 L2).drop (i + j) = mergeK kf (L1.drop i) (L2.drop j)

theorem getD_slice (μ : ℕ → ℤ) (base len t : ℕ) (ht : t < len) :
    (slice μ base len).getD t 0 = μ (base + t) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht)]
  simp [slice_getElem]

theorem key_expr (lim : Limits) (σ : State) (rg : ℕ) (n P0 q : ℕ) (x : ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hK : 2 + 3 * n ≤ lim.space) (hq : P0 + q < lim.space)
    (l5 : σ.loc 5 = P0) (lr : σ.loc rg = ((q : ℕ) : ℤ)) (hx : σ.mem (P0 + q) = x)
    (h0 : 0 ≤ x) (h1 : x < n) :
    (jobField 0 (M (v 5 +' v rg))).Safe lim σ ∧
      (jobField 0 (M (v 5 +' v rg))).val σ = σ.mem (2 + 3 * x).toNat ∧
      (jobField 0 (M (v 5 +' v rg))).cost = 11 := by
  have a : ((P0 : ℤ) + (q : ℤ)).toNat = P0 + q := by omega
  simp [jobField, l5, lr, a, hx, Limits.Addr, abs_le]
  simp only [abs_of_nonneg h0]
  omega
set_option maxHeartbeats 1000000 in
theorem merge_loop (lim : Limits) (P : Program) (d : ℕ) (kf : ℤ → ℤ)
    (n P0 S0 s mid e : ℕ) (loc0 μb : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (hK : 2 + 3 * n ≤ P0) (hsm : s ≤ mid) (hme : mid ≤ e) (hen : e ≤ n)
    (l5 : loc0 5 = P0) (l6 : loc0 6 = S0) (l12 : loc0 12 = mid) (l13 : loc0 13 = e)
    (hrng1 : ∀ x ∈ slice μb (P0 + s) (mid - s), 0 ≤ x ∧ x < n)
    (hrng2 : ∀ x ∈ slice μb (P0 + mid) (e - mid), 0 ≤ x ∧ x < n)
    (hkf : ∀ x : ℤ, 0 ≤ x → x < n → μb (2 + 3 * x).toNat = kf x) :
    ∀ r σ, MInv kf S0 s mid e loc0 μb (slice μb (P0 + s) (mid - s))
        (slice μb (P0 + mid) (e - mid)) r σ →
      Ends lim P d mergeLoop σ (r * (3 + 1 + 100) + 3 + 1)
        (MInv kf S0 s mid e loc0 μb (slice μb (P0 + s) (mid - s))
          (slice μb (P0 + mid) (e - mid)) 0) := by
  set L1 := slice μb (P0 + s) (mid - s) with hL1
  set L2 := slice μb (P0 + mid) (e - mid) with hL2
  have hlen1 : L1.length = mid - s := by simp [L1]
  have hlen2 : L2.length = e - mid := by simp [L2]
  apply ends_while _ 100
  rintro r ⟨loc, μ⟩ ⟨i, j, rfl, hi, hj, l14, l15, l16, hloc, hmem, hout, hdrop⟩
  dsimp only at *
  have L5 : loc 5 = P0 := by rw [hloc 5 (by omega) (by omega) (by omega) (by omega), l5]
  have L6 : loc 6 = S0 := by rw [hloc 6 (by omega) (by omega) (by omega) (by omega), l6]
  have L12 : loc 12 = mid := by rw [hloc 12 (by omega) (by omega) (by omega) (by omega), l12]
  have L13 : loc 13 = e := by rw [hloc 13 (by omega) (by omega) (by omega) (by omega), l13]
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, l16, L13] at hc
    have h1 : i = mid - s := by omega
    have h2 : j = e - mid := by omega
    exact ⟨i, j, by omega, hi, hj, l14, l15, l16, hloc, hmem, hout, hdrop⟩
  intro hc
  simp only [Cond.Holds, Expr.val, l16, L13] at hc
  have hc' : s + i + j < e := by exact_mod_cast hc
  refine ⟨by omega, ?_⟩
  -- memory facts: the perm buffer and the keys are untouched
  have hμP : ∀ a, a < S0 → μ a = μb a := fun a ha => hmem a (Or.inl (by omega))
  have hval1 : ∀ (hi' : i < mid - s), μ (P0 + s + i) = L1.getD i 0 := by
    intro hi'; rw [hμP _ (by omega), hL1, getD_slice _ _ _ _ hi']
  have hval2 : ∀ (hj' : j < e - mid), μ (P0 + mid + j) = L2.getD j 0 := by
    intro hj'; rw [hμP _ (by omega), hL2, getD_slice _ _ _ _ hj']
  have hmem1 : ∀ x ∈ L1, 0 ≤ x ∧ x < n := hrng1
  have hmem2 : ∀ x ∈ L2, 0 ≤ x ∧ x < n := hrng2
  have hg1 : ∀ (hi' : i < mid - s), 0 ≤ L1.getD i 0 ∧ L1.getD i 0 < n := by
    intro hi'; apply hmem1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  have hg2 : ∀ (hj' : j < e - mid), 0 ≤ L2.getD j 0 ∧ L2.getD j 0 < n := by
    intro hj'; apply hmem2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  have hkey : ∀ x : ℤ, 0 ≤ x → x < n → μ (2 + 3 * x).toNat = kf x := by
    intro x h0 h1
    rw [hμP _ (by omega)]; exact hkf x h0 h1
  -- the decision
  set TL : Prop := i < mid - s ∧ (j < e - mid → ¬ kf (L2.getD j 0) < kf (L1.getD i 0)) with hTL
  simp only [statements_cons, statements_nil, increment]
  refine ends_setV (by simp; omega) (by simp) ?_
  intro loc1 hloc1
  have m1 : ∀ x, x ≠ 17 → loc1 x = loc x := by
    intro x hx; simp [hloc1, Function.update_apply, hx]
  refine ends_seqB 40 (R := fun σ' => σ'.mem = μ ∧
      ∃ c : ℤ, σ'.loc = Function.update loc1 17 c ∧ (c = 1 ↔ TL)) ?_ ?_ (by simp)
  · refine ends_iteB (by simp) (by simp) ?_ ?_
    · intro h1
      simp only [Cond.Holds, Expr.val, m1 14 (by omega), m1 12 (by omega), l14, L12] at h1
      have hi' : i < mid - s := by omega
      refine ends_iteB (by simp) (by simp) ?_ ?_
      · intro h2
        simp only [Cond.Holds, Expr.val, m1 15 (by omega), m1 13 (by omega), l15, L13] at h2
        have hj' : j < e - mid := by omega
        obtain ⟨g1, g1'⟩ := hg1 hi'
        obtain ⟨g2, g2'⟩ := hg2 hj'
        obtain ⟨s1, v1, c1⟩ := key_expr lim ⟨loc1, μ⟩ 14 n P0 (s + i) (L1.getD i 0) hw
          (by omega) (by omega) (by rw [← L5]; exact m1 5 (by omega))
          (by rw [← l14]; exact m1 14 (by omega))
          (by show μ (P0 + (s + i)) = _; rw [← add_assoc]; exact hval1 hi') g1 g1'
        obtain ⟨s2, v2, c2⟩ := key_expr lim ⟨loc1, μ⟩ 15 n P0 (mid + j) (L2.getD j 0) hw
          (by omega) (by omega) (by rw [← L5]; exact m1 5 (by omega))
          (by rw [← l15]; exact m1 15 (by omega))
          (by show μ (P0 + (mid + j)) = _; rw [← add_assoc]; exact hval2 hj') g2 g2'
        refine ends_iteB ⟨s2, s1⟩ (by simp [jobField]) ?_ ?_
        · intro h3
          simp only [Cond.Holds, v1, v2] at h3
          rw [hkey _ g1 g1', hkey _ g2 g2'] at h3
          refine ends_skip ⟨rfl, 0, ?_, ?_⟩
          · rw [hloc1]; simp [Function.update_idem]
          · simp only [hTL]; constructor
            · intro h; omega
            · intro h; exact absurd h3 (h.2 hj')
        · intro h3
          simp only [Cond.Holds, v1, v2] at h3
          rw [hkey _ g1 g1', hkey _ g2 g2'] at h3
          refine ends_set (by simp; omega) (by simp [jobField]) ⟨rfl, 1, ?_, ?_⟩
          · simp
          · exact ⟨fun _ => ⟨hi', fun _ => h3⟩, fun _ => rfl⟩
      · intro h2
        simp only [Cond.Holds, Expr.val, m1 15 (by omega), m1 13 (by omega), l15, L13] at h2
        have hj' : ¬ j < e - mid := by omega
        refine ends_set (by simp; omega) (by simp) ⟨rfl, 1, ?_, ?_⟩
        · simp
        · exact ⟨fun _ => ⟨hi', fun h => absurd h hj'⟩, fun _ => rfl⟩
    · intro h1
      simp only [Cond.Holds, Expr.val, m1 14 (by omega), m1 12 (by omega), l14, L12] at h1
      have hi' : ¬ i < mid - s := by omega
      refine ends_skip ⟨rfl, 0, ?_, ?_⟩
      · rw [hloc1]; simp [Function.update_idem]
      · simp only [hTL]; constructor
        · intro h; omega
        · intro h; exact absurd h.1 hi'
  rintro ⟨loc2, μ2⟩ ⟨hμ2, c, hloc2, hcTL⟩
  dsimp only at hμ2 hloc2
  subst hμ2
  have m2 : ∀ x, x ≠ 17 → loc2 x = loc x := by
    intro x hx; rw [hloc2, Function.update_apply, if_neg hx, m1 x hx]
  have m17 : loc2 17 = c := by rw [hloc2]; simp
  -- the common finishing step: increment 16
  have fin : ∀ (i' j' : ℕ) (loc3 μ3 : ℕ → ℤ), i' + j' = i + j + 1 → i' ≤ mid - s →
      j' ≤ e - mid → loc3 14 = ((s + i' : ℕ) : ℤ) → loc3 15 = ((mid + j' : ℕ) : ℤ) →
      loc3 16 = ((s + i + j : ℕ) : ℤ) →
      (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → loc3 x = loc0 x) →
      (∀ a, (a < S0 + s ∨ S0 + e ≤ a) → μ3 a = μb a) →
      (∀ t < i' + j', μ3 (S0 + s + t) = (mergeK kf L1 L2).getD t 0) →
      (mergeK kf L1 L2).drop (i' + j') = mergeK kf (L1.drop i') (L2.drop j') →
      Ends lim P d (.seq (.set 16 (v 16 +' k 1)) .skip) ⟨loc3, μ3⟩ 10
        (MInv kf S0 s mid e loc0 μb L1 L2 (e - s - (i + j) - 1)) := by
    intro i' j' loc3 μ3 hij hi3 hj3 k14 k15 k16 kloc kmem kout kdrop
    refine ends_setV ?_ (by simp) ?_
    · simp [k16, abs_le]; omega
    intro loc4 hloc4
    refine ends_skip ⟨i', j', by omega, hi3, hj3, ?_, ?_, ?_, ?_, kmem, kout, kdrop⟩
    · simp [hloc4, k14]
    · simp [hloc4, k15]
    · simp [hloc4, k16]; omega
    · intro x h1 h2 h3 h4; simp [hloc4, Function.update_apply, h3, kloc x h1 h2 h3 h4]
  have hS16 : ((S0 : ℤ) + ((s + i + j : ℕ) : ℤ)).toNat = S0 + s + i + j := by omega
  refine ends_seqB 30 (R := fun σ => Ends lim P d (.seq (.set 16 (v 16 +' k 1)) .skip) σ 10
      (MInv kf S0 s mid e loc0 μb L1 L2 (e - s - (i + j) - 1))) ?_
    (fun σ h => ends_mono h (by simp) (fun _ h => h)) (by simp)
  refine ends_iteB (by simp; omega) (by simp) ?_ ?_
  · intro h17
    simp only [Cond.Holds, Expr.val, m17] at h17
    have hT : TL := hcTL.1 (by exact_mod_cast h17)
    obtain ⟨hi', hcmp⟩ := hT
    have hstep := mergeK_drop_left kf L1 L2 i j (by omega) (by
      rcases Nat.lt_or_ge j L2.length with h | h
      · right; intro hj2
        have := hcmp (by omega)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2,
          List.getElem?_eq_getElem (show i < L1.length by omega)] using this
      · left; exact h)
    rw [← hdrop] at hstep
    obtain ⟨hx, hdrop'⟩ := drop_cons_info hstep
    have a1 : ((P0 : ℤ) + ((s + i : ℕ) : ℤ)).toNat = P0 + s + i := by omega
    have hvi : L1[i]'(by omega) = L1.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < L1.length by omega)]
    refine ends_storeV ?_ (by simp [Limits.Addr, m2 5 (by omega), m2 14 (by omega), L5, l14, abs_le]; omega)
      ?_ (by simp) ?_
    · simp [m2 6 (by omega), m2 16 (by omega), L6, l16, abs_le]; omega
    · simp [Limits.Addr, m2 6 (by omega), m2 16 (by omega), L6, l16]; omega
    intro μ3 hμ3
    simp only [Expr.val, Op.eval, m2 6 (by omega), m2 16 (by omega), L6, l16, hS16,
      m2 5 (by omega), m2 14 (by omega), L5, l14, a1] at hμ3
    refine ends_setV ?_ (by simp) ?_
    · simp [m2 14 (by omega), l14, abs_le]; omega
    intro loc3 hloc3
    refine ends_skip (fin (i + 1) j loc3 μ3 (by omega) (by omega) hj ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [show i + 1 + j = i + j + 1 by omega]; exact hdrop'))
    · simp [hloc3, m2 14 (by omega), l14]; omega
    · simp [hloc3, m2 15 (by omega), l15]
    · simp [hloc3, m2 16 (by omega), l16]
    · intro x h1 h2 h3 h4
      simp [hloc3, Function.update_apply, h1, m2 x h4, hloc x h1 h2 h3 h4]
    · intro a ha
      rw [hμ3, Function.update_apply, if_neg (by omega), hmem a ha]
    · intro t ht
      rw [hμ3, Function.update_apply]
      by_cases htt : t = i + j
      · subst htt
        rw [if_pos (by omega), hval1 hi', hx, hvi]
      · rw [if_neg (by omega), hout t (by omega)]
  · intro h17
    simp only [Cond.Holds, Expr.val, m17] at h17
    have hT : ¬ TL := fun h => h17 (by exact_mod_cast hcTL.2 h)
    have hj' : j < e - mid := by
      by_contra hh
      apply hT
      refine ⟨by omega, fun h => absurd h hh⟩
    have hstep := mergeK_drop_right kf L1 L2 i j (by omega) (by
      rcases Nat.lt_or_ge i L1.length with h | h
      · right; intro hi2
        by_contra hcon
        apply hT
        refine ⟨by omega, fun _ => ?_⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
          List.getElem?_eq_getElem (show j < L2.length by omega)] using hcon
      · left; exact h)
    rw [← hdrop] at hstep
    obtain ⟨hx, hdrop'⟩ := drop_cons_info hstep
    have a2 : ((P0 : ℤ) + ((mid + j : ℕ) : ℤ)).toNat = P0 + mid + j := by omega
    have hvj : L2[j]'(by omega) = L2.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < L2.length by omega)]
    refine ends_storeV ?_ (by simp [Limits.Addr, m2 5 (by omega), m2 15 (by omega), L5, l15, abs_le]; omega)
      ?_ (by simp) ?_
    · simp [m2 6 (by omega), m2 16 (by omega), L6, l16, abs_le]; omega
    · simp [Limits.Addr, m2 6 (by omega), m2 16 (by omega), L6, l16]; omega
    intro μ3 hμ3
    simp only [Expr.val, Op.eval, m2 6 (by omega), m2 16 (by omega), L6, l16, hS16,
      m2 5 (by omega), m2 15 (by omega), L5, l15, a2] at hμ3
    refine ends_setV ?_ (by simp) ?_
    · simp [m2 15 (by omega), l15, abs_le]; omega
    intro loc3 hloc3
    refine ends_skip (fin i (j + 1) loc3 μ3 (by omega) hi (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hdrop')
    · simp [hloc3, m2 14 (by omega), l14]
    · simp [hloc3, m2 15 (by omega), l15]; omega
    · simp [hloc3, m2 16 (by omega), l16]
    · intro x h1 h2 h3 h4
      simp [hloc3, Function.update_apply, h2, m2 x h4, hloc x h1 h2 h3 h4]
    · intro a ha
      rw [hμ3, Function.update_apply, if_neg (by omega), hmem a ha]
    · intro t ht
      rw [hμ3, Function.update_apply]
      by_cases htt : t = i + j
      · subst htt
        rw [if_pos (by omega), hval2 hj', hx, hvj]
      · rw [if_neg (by omega), hout t (by omega)]

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Merge

section -- Solutions.WIP_LM32S_Block
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- Loop rule with a potential: each round pays for itself out of the potential. -/
theorem ends_whileP {lim : Limits} {P : Program} {d : ℕ} {c : Cond} {s : Stmt}
    {Q : State → Prop} (Inv : ℕ → State → Prop)
    (hstep : ∀ r σ, Inv r σ → c.Safe lim σ ∧
      (c.Holds σ → ∃ B r', r' + B + c.cost + 1 ≤ r ∧ Ends lim P d s σ B (Inv r')) ∧
      (¬ c.Holds σ → Q σ)) :
    ∀ r σ, Inv r σ → Ends lim P d (.while c s) σ (r + c.cost + 1) Q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro σ hI
    obtain ⟨hs, ht, hf⟩ := hstep r σ hI
    by_cases hh : c.Holds σ
    · obtain ⟨B, r', hr, σ', k, hE, hk, hI'⟩ := ht hh
      obtain ⟨σ'', k', hE', hk', hq⟩ := ih r' (by omega) σ' hI'
      exact ⟨σ'', _, Exec.whileTrue hs hh hE hE', by omega, hq⟩
    · exact ⟨σ, _, Exec.whileFalse hs hh, by omega, hf hh⟩

/-- The loop over the blocks of one merge pass. -/
def blockLoop : Stmt :=
  .while (v 11 <' v 2) (statements [
      .set 12 (v 11 +' v 10),
      .ite (v 2 <' v 12) (.set 12 (v 2)) .skip,
      .set 13 (v 11 +' k 2 *' v 10),
      .ite (v 2 <' v 13) (.set 13 (v 2)) .skip,
      .set 14 (v 11), .set 15 (v 12), .set 16 (v 11),
      mergeLoop,
      .set 11 (v 13)])

/-- Invariant of the block loop. -/
def BInv (kf : ℤ → ℤ) (n S0 w : ℕ) (loc0 μp : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ b s : ℕ, s = min (b * (2 * w)) n ∧ r = (n - s) * 160 ∧ σ.loc 11 = (s : ℤ) ∧
    (∀ x, (x < 11 ∨ 17 < x) → σ.loc x = loc0 x) ∧
    (∀ a, (a < S0 ∨ S0 + n ≤ a) → σ.mem a = μp a) ∧
    ∀ b' < b, b' * (2 * w) < n →
      Blk kf (slice σ.mem (S0 + b' * (2 * w)) (min (2 * w) (n - b' * (2 * w))))
        (b' * (2 * w)) (min (2 * w) (n - b' * (2 * w)))

/-- Postcondition of the block loop. -/
def BPost (kf : ℤ → ℤ) (n S0 w : ℕ) (loc0 μp : ℕ → ℤ) (σ : State) : Prop :=
  (∀ x, (x < 11 ∨ 17 < x) → σ.loc x = loc0 x) ∧
    (∀ a, (a < S0 ∨ S0 + n ≤ a) → σ.mem a = μp a) ∧ GoodW kf σ.mem S0 n (2 * w)

set_option maxHeartbeats 1000000 in
theorem block_loop (lim : Limits) (P : Program) (d : ℕ) (kf : ℤ → ℤ)
    (n P0 S0 w : ℕ) (loc0 μp : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (hK : 2 + 3 * n ≤ P0) (hw1 : 1 ≤ w) (hwn : w < n)
    (l2 : loc0 2 = n) (l5 : loc0 5 = P0) (l6 : loc0 6 = S0) (l10 : loc0 10 = w)
    (hG : GoodW kf μp P0 n w)
    (hkf : ∀ x : ℤ, 0 ≤ x → x < n → μp (2 + 3 * x).toNat = kf x) :
    ∀ r σ, BInv kf n S0 w loc0 μp r σ →
      Ends lim P d blockLoop σ (r + 3 + 1) (BPost kf n S0 w loc0 μp) := by
  apply ends_whileP
  rintro r ⟨loc, μ⟩ ⟨b, s, hs, rfl, l11, hloc, hmem, hblk⟩
  dsimp only at *
  have L2 : loc 2 = n := by rw [hloc 2 (by omega), l2]
  have L5 : loc 5 = P0 := by rw [hloc 5 (by omega), l5]
  have L6 : loc 6 = S0 := by rw [hloc 6 (by omega), l6]
  have L10 : loc 10 = w := by rw [hloc 10 (by omega), l10]
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, l11, L2, not_lt] at hc
    have hsn : s = n := by omega
    refine ⟨hloc, hmem, ?_⟩
    intro b' hb'
    refine hblk b' ?_ hb'
    by_contra hh
    have : b * (2 * w) ≤ b' * (2 * w) := Nat.mul_le_mul_right _ (by omega)
    omega
  intro hc
  simp only [Cond.Holds, Expr.val, l11, L2] at hc
  have hsn : s < n := by exact_mod_cast hc
  have hs' : s = b * (2 * w) := by omega
  set mid := min (s + w) n with hmid
  set e := min (s + 2 * w) n with he
  refine ⟨(e - s) * 160 - 4, (n - e) * 160, by simp; omega, ?_⟩
  simp only [statements_cons, statements_nil]
  have hW : (3 * n : ℤ) ≤ lim.word := by omega
  refine ends_setV (by simp [l11, L10, abs_le]; omega) (by simp; omega) ?_
  intro loc1 hloc1
  refine ends_seqB 10 (R := fun σ => σ.mem = μ ∧ σ.loc = Function.update loc1 12 (mid : ℤ))
    ?_ ?_ (by simp; omega)
  · refine ends_iteB (by simp) (by simp) ?_ ?_
    · intro h
      simp only [Cond.Holds, Expr.val, hloc1, Function.update_apply, L2, l11, L10] at h
      simp at h
      refine ends_set (by simp) (by simp) ⟨rfl, ?_⟩
      simp only [hloc1, Function.update_idem]
      congr 1
      simp [L2]; omega
    · intro h
      simp only [Cond.Holds, Expr.val, hloc1, Function.update_apply, L2, l11, L10] at h
      simp at h
      refine ends_skip ⟨rfl, ?_⟩
      simp only [hloc1, Function.update_idem]
      congr 1
      simp [l11, L10]; omega
  rintro ⟨loc2, μ2⟩ ⟨hμ2, hloc2⟩
  dsimp only at hμ2 hloc2
  subst μ2
  refine ends_setV (by simp [hloc2, hloc1, l11, L10, abs_le]; omega) (by simp; omega) ?_
  intro loc3 hloc3
  refine ends_seqB 10 (R := fun σ => σ.mem = μ ∧ σ.loc = Function.update loc3 13 (e : ℤ))
    ?_ ?_ (by simp; omega)
  · refine ends_iteB (by simp) (by simp) ?_ ?_
    · intro h
      simp only [Cond.Holds, Expr.val, hloc3, hloc2, hloc1, Function.update_apply, L2, l11,
        L10] at h
      simp at h
      refine ends_set (by simp) (by simp) ⟨rfl, ?_⟩
      simp only [hloc3, Function.update_idem]
      congr 1
      simp [hloc2, hloc1, L2]; omega
    · intro h
      simp only [Cond.Holds, Expr.val, hloc3, hloc2, hloc1, Function.update_apply, L2, l11,
        L10] at h
      simp at h
      refine ends_skip ⟨rfl, ?_⟩
      simp only [hloc3, Function.update_idem]
      congr 1
      simp [hloc2, hloc1, l11, L10]; omega
  rintro ⟨loc4, μ4⟩ ⟨hμ4, hloc4⟩
  dsimp only at hμ4 hloc4
  subst μ4
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc5 hloc5
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc6 hloc6
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc7 hloc7
  -- register facts before the merge loop
  have R : ∀ x, loc7 x = if x = 16 then (s : ℤ) else if x = 15 then (mid : ℤ) else
      if x = 14 then (s : ℤ) else if x = 13 then (e : ℤ) else if x = 12 then (mid : ℤ) else
      if x = 11 then (s : ℤ) else loc x := by
    intro x
    simp only [hloc7, hloc6, hloc5, hloc4, hloc3, hloc2, hloc1, Function.update_apply,
      Expr.val, l11]
    split_ifs <;> first | rfl | omega | (rename_i h; subst h; exact l11)
  -- the merge
  have hblkm := pass_blk kf μp P0 n w s hw1 hG b hs' hsn
  have hsl : ∀ len, ∀ base, P0 ≤ base → base + len ≤ P0 + n → slice μ base len = slice μp base len :=
    fun len base h1 h2 => slice_congr _ _ _ _ (fun t ht => hmem _ (Or.inl (by omega)))
  have hsm : s ≤ mid := by omega
  have hme : mid ≤ e := by omega
  have hen : e ≤ n := by omega
  rw [← hsl (mid - s) (P0 + s) (by omega) (by omega),
    ← hsl (e - mid) (P0 + mid) (by omega) (by omega)] at hblkm
  have hrng : ∀ x, (x ∈ slice μ (P0 + s) (mid - s) ∨ x ∈ slice μ (P0 + mid) (e - mid)) →
      0 ≤ x ∧ x < n := by
    intro x hx
    have := hblkm.2.2 x ((mem_mergeK _ _ _ _).2 hx)
    omega
  have hkf' : ∀ x : ℤ, 0 ≤ x → x < n → μ (2 + 3 * x).toNat = kf x := by
    intro x h0 h1; rw [hmem _ (Or.inl (by omega))]; exact hkf x h0 h1
  have hm := merge_loop lim P d kf n P0 S0 s mid e loc7 μ hw hS hP hK hsm hme hen
    (by rw [R]; simp [L5]) (by rw [R]; simp [L6]) (by rw [R]; simp) (by rw [R]; simp)
    (fun x hx => hrng x (Or.inl hx)) (fun x hx => hrng x (Or.inr hx)) hkf'
    (e - s) ⟨loc7, μ⟩ ⟨0, 0, by omega, by omega, by omega, by show loc7 14 = _; rw [R]; simp,
      by show loc7 15 = _; rw [R]; simp, by show loc7 16 = _; rw [R]; simp, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun t ht => absurd ht (by omega),
      by simp⟩
  refine ends_seqB _ hm ?_ (by simp; omega)
  rintro ⟨loc8, μ8⟩ ⟨i, j, hij, hi, hj, -, -, -, hloc8, hmem8, hout8, -⟩
  dsimp only at hloc8 hmem8 hout8
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc9 hloc9
  subst loc9
  refine ends_skip ⟨b + 1, e, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · have : (b + 1) * (2 * w) = s + 2 * w := by rw [hs']; ring
    rw [this]
  · simp only [Expr.val, Function.update_apply, if_true]
    rw [hloc8 13 (by omega) (by omega) (by omega) (by omega), R]; simp
  · intro x hx
    simp only [Function.update_apply]
    rw [if_neg (by omega), hloc8 x (by omega) (by omega) (by omega) (by omega), R]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), hloc x hx]
  · intro a ha
    show μ8 a = μp a
    rw [hmem8 a (by omega), hmem a ha]
  · intro b' hb' hb'n
    show Blk kf (slice μ8 _ _) _ _
    have hmlen : (mergeK kf (slice μ (P0 + s) (mid - s)) (slice μ (P0 + mid) (e - mid))).length
        = e - s := by rw [mergeK_length]; simp; omega
    rcases Nat.lt_or_ge b' b with hlt | hge
    · have hb2 : b' * (2 * w) + 2 * w ≤ s := by
        have := Nat.mul_le_mul_right (2 * w) (show b' + 1 ≤ b by omega)
        rw [add_mul, one_mul] at this; omega
      rw [slice_congr μ8 μ _ _ (fun t ht => hmem8 _ (Or.inl (by omega)))]
      exact hblk b' hlt hb'n
    · have hbb : b' = b := by omega
      subst hbb
      rw [← hs']
      have e1 : min (2 * w) (n - s) = e - s := by omega
      rw [e1]
      rw [slice_eq μ8 (S0 + s) (e - s) _ hmlen (fun t ht => by
        rw [hout8 t (by omega)])]
      exact hblkm

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Block

section -- Solutions.WIP_LM32S_Pass
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- The copy-back loop of a merge pass. -/
def copyLoop : Stmt :=
  .while (v 11 <' v 2) (statements [
      .store (v 5 +' v 11) (M (v 6 +' v 11)), increment 11])

def CInv (n P0 S0 : ℕ) (loc0 μc : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i : ℕ, r = n - i ∧ i ≤ n ∧ σ.loc 11 = (i : ℤ) ∧ (∀ x, x ≠ 11 → σ.loc x = loc0 x) ∧
    (∀ a, (a < P0 ∨ P0 + i ≤ a) → σ.mem a = μc a) ∧
    (∀ t < i, σ.mem (P0 + t) = μc (S0 + t))

theorem copy_loop (lim : Limits) (P : Program) (d : ℕ) (n P0 S0 : ℕ) (loc0 μc : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (l2 : loc0 2 = n) (l5 : loc0 5 = P0) (l6 : loc0 6 = S0) :
    ∀ r σ, CInv n P0 S0 loc0 μc r σ →
      Ends lim P d copyLoop σ (r * (3 + 1 + 20) + 3 + 1) (CInv n P0 S0 loc0 μc 0) := by
  apply ends_while _ 20
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, l11, hloc, hmem, hcp⟩
  dsimp only at *
  have L2 : loc 2 = n := by rw [hloc 2 (by omega), l2]
  have L5 : loc 5 = P0 := by rw [hloc 5 (by omega), l5]
  have L6 : loc 6 = S0 := by rw [hloc 6 (by omega), l6]
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, l11, L2, not_lt] at hc
    have : i = n := by omega
    exact ⟨i, by omega, hi, l11, hloc, hmem, hcp⟩
  intro hc
  simp only [Cond.Holds, Expr.val, l11, L2] at hc
  have hin : i < n := by exact_mod_cast hc
  refine ⟨by omega, ?_⟩
  simp only [statements_cons, statements_nil, increment]
  have a1 : ((P0 : ℤ) + (i : ℤ)).toNat = P0 + i := by omega
  have a2 : ((S0 : ℤ) + (i : ℤ)).toNat = S0 + i := by omega
  refine ends_storeV (by simp [L5, l11, abs_le]; omega)
    (by simp [L6, l11, abs_le, Limits.Addr]; omega)
    (by simp [L5, l11, Limits.Addr]; omega) (by simp) ?_
  intro μ1 hμ1
  simp only [Expr.val, Op.eval, L5, L6, l11, a1, a2] at hμ1
  refine ends_setV (by simp [l11, abs_le]; omega) (by simp) ?_
  intro loc1 hloc1
  refine ends_skip ⟨i + 1, by omega, by omega, by simp [hloc1, l11], ?_, ?_, ?_⟩
  · intro x hx; simp [hloc1, Function.update_apply, hx, hloc x hx]
  · intro a ha
    dsimp only
    rw [hμ1, Function.update_apply, if_neg (by omega), hmem a (by omega)]
  · intro t ht
    dsimp only
    rw [hμ1, Function.update_apply]
    by_cases htt : t = i
    · subst htt; rw [if_pos rfl, hmem _ (Or.inr (by omega))]
    · rw [if_neg (by omega), hcp t (by omega)]

theorem slice_shift (μ μ' : ℕ → ℤ) (a b len : ℕ) (h : ∀ t < len, μ (a + t) = μ' (b + t)) :
    slice μ a len = slice μ' b len := by
  unfold slice
  apply List.map_congr_left
  intro t ht; exact h t (List.mem_range.1 ht)

/-- One merge pass of width `w`: the body of the outer loop. -/
def passBody : Stmt :=
  statements [.set 11 (k 0), blockLoop, .set 11 (k 0), copyLoop, .set 10 (k 2 *' v 10)]

theorem pass_body (lim : Limits) (P : Program) (d : ℕ) (kf : ℤ → ℤ)
    (n P0 S0 w : ℕ) (loc μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (hK : 2 + 3 * n ≤ P0) (hw1 : 1 ≤ w) (hwn : w < n)
    (l2 : loc 2 = n) (l5 : loc 5 = P0) (l6 : loc 6 = S0) (l10 : loc 10 = w)
    (hG : GoodW kf μ P0 n w)
    (hkf : ∀ x : ℤ, 0 ≤ x → x < n → μ (2 + 3 * x).toNat = kf x) :
    Ends lim P d passBody ⟨loc, μ⟩ (n * 200 + 20) fun σ =>
      σ.loc 10 = ((2 * w : ℕ) : ℤ) ∧ (∀ x, (x < 10 ∨ 17 < x) → σ.loc x = loc x) ∧
      (∀ a, (a < P0 ∨ S0 + n ≤ a) → σ.mem a = μ a) ∧ GoodW kf σ.mem P0 n (2 * w) := by
  unfold passBody
  simp only [statements_cons]
  refine ends_setV (by simp; omega) (by simp) ?_
  intro loc1 hloc1
  have m1 : ∀ x, x ≠ 11 → loc1 x = loc x := by
    intro x hx; simp [hloc1, Function.update_apply, hx]
  refine ends_seqB (n * 160 + 3 + 1) (R := BPost kf n S0 w loc1 μ)
    (block_loop lim P d kf n P0 S0 w loc1 μ hw hS hP hK hw1 hwn
      (by rw [m1 2 (by omega), l2]) (by rw [m1 5 (by omega), l5]) (by rw [m1 6 (by omega), l6])
      (by rw [m1 10 (by omega), l10]) hG hkf (n * 160) ⟨loc1, μ⟩
      ⟨0, 0, by simp, by simp, by simp [hloc1], fun _ _ => rfl, fun _ _ => rfl,
        fun b' hb' => absurd hb' (by omega)⟩) ?_ (by simp <;> omega)
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hmem2, hG2⟩
  dsimp only at hloc2 hmem2 hG2
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc3 hloc3
  have m3 : ∀ x, x ≠ 11 → loc3 x = loc2 x := by
    intro x hx; simp [hloc3, Function.update_apply, hx]
  refine ends_seqB (n * (3 + 1 + 20) + 3 + 1) (R := CInv n P0 S0 loc3 μ2 0)
    (copy_loop lim P d n P0 S0 loc3 μ2 hw hS hP
      (by rw [m3 2 (by omega), hloc2 2 (by omega), m1 2 (by omega), l2])
      (by rw [m3 5 (by omega), hloc2 5 (by omega), m1 5 (by omega), l5])
      (by rw [m3 6 (by omega), hloc2 6 (by omega), m1 6 (by omega), l6]) n ⟨loc3, μ2⟩
      ⟨0, by simp, by omega, by simp [hloc3], fun _ _ => rfl, fun _ _ => rfl,
        fun t ht => absurd ht (by omega)⟩) ?_ (by simp; omega)
  rintro ⟨loc4, μ4⟩ ⟨i, hi, hi2, -, hloc4, hmem4, hcp4⟩
  dsimp only at hloc4 hmem4 hcp4
  have hin : i = n := by omega
  subst hin
  have L10 : loc4 10 = w := by
    rw [hloc4 10 (by omega), m3 10 (by omega), hloc2 10 (by omega), m1 10 (by omega), l10]
  refine ends_setV (by simp [L10, abs_le]; omega) (by simp; omega) ?_
  intro loc5 hloc5
  refine ends_skip ⟨by simp [hloc5, L10], ?_, ?_, ?_⟩
  · intro x hx
    simp only [hloc5, Function.update_apply]
    rw [if_neg (by omega), hloc4 x (by omega), m3 x (by omega), hloc2 x (by omega),
      m1 x (by omega)]
  · intro a ha
    show μ4 a = μ a
    rcases ha with ha | ha
    · rw [hmem4 a (Or.inl ha), hmem2 a (Or.inl (by omega))]
    · rw [hmem4 a (Or.inr (by omega)), hmem2 a (Or.inr ha)]
  · intro b hb
    show Blk kf (slice μ4 _ _) _ _
    rw [slice_shift μ4 μ2 (P0 + b * (2 * w)) (S0 + b * (2 * w)) _ (fun t ht => by
      have := hcp4 (b * (2 * w) + t) (by omega)
      rw [← add_assoc, ← add_assoc] at this; exact this)]
    exact hG2 b hb

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Pass

section -- Solutions.WIP_LM32S_Spec
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

theorem sortPhase_eq : sortPhase = [.set 10 (k 1), .while (v 10 <' v 2) passBody] := rfl

/-- Invariant of the outer (width-doubling) loop. -/
def OInv (kf : ℤ → ℤ) (n P0 S0 : ℕ) (loc μ : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ q : ℕ, q ≤ Nat.clog 2 n ∧ r = Nat.clog 2 n - q ∧ σ.loc 10 = ((2 ^ q : ℕ) : ℤ) ∧
    (∀ x, (x < 10 ∨ 17 < x) → σ.loc x = loc x) ∧
    (∀ a, (a < P0 ∨ S0 + n ≤ a) → σ.mem a = μ a) ∧ GoodW kf σ.mem P0 n (2 ^ q)

/-- Final state of the outer loop. -/
def OPost (kf : ℤ → ℤ) (n P0 S0 : ℕ) (loc μ : ℕ → ℤ) (σ : State) : Prop :=
  (∀ x, (x < 10 ∨ 17 < x) → σ.loc x = loc x) ∧
    (∀ a, (a < P0 ∨ S0 + n ≤ a) → σ.mem a = μ a) ∧
    Blk kf (slice σ.mem P0 n) 0 n

theorem outer_loop (lim : Limits) (P : Program) (d : ℕ) (kf : ℤ → ℤ)
    (n P0 S0 : ℕ) (loc μ : ℕ → ℤ) (hn : 1 ≤ n)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (hK : 2 + 3 * n ≤ P0)
    (l2 : loc 2 = n) (l5 : loc 5 = P0) (l6 : loc 6 = S0)
    (hkf : ∀ x : ℤ, 0 ≤ x → x < n → μ (2 + 3 * x).toNat = kf x) :
    ∀ r σ, OInv kf n P0 S0 loc μ r σ →
      Ends lim P d (.while (v 10 <' v 2) passBody) σ
        (r * (3 + 1 + (n * 200 + 20)) + 3 + 1) (OPost kf n P0 S0 loc μ) := by
  apply ends_while _ (n * 200 + 20)
  rintro r ⟨loc1, μ1⟩ ⟨q, hq, rfl, l10, hloc, hmem, hG⟩
  dsimp only at *
  have L2 : loc1 2 = n := by rw [hloc 2 (by omega), l2]
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, L2, not_lt] at hc
    have hc' : n ≤ 2 ^ q := by exact_mod_cast hc
    refine ⟨hloc, hmem, ?_⟩
    have := hG 0 (by omega)
    simp only [zero_mul, add_zero, Nat.sub_zero] at this
    rwa [min_eq_right hc'] at this
  intro hc
  simp only [Cond.Holds, Expr.val, l10, L2] at hc
  have hc' : 2 ^ q < n := by exact_mod_cast hc
  have hqc : q < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hc'
  refine ⟨by omega, ?_⟩
  have hp := pass_body lim P d kf n P0 S0 (2 ^ q) loc1 μ1 hw hS hP hK
    (Nat.one_le_two_pow) hc' L2 (by rw [hloc 5 (by omega), l5]) (by rw [hloc 6 (by omega), l6])
    l10 hG (fun x h0 h1 => by rw [hmem _ (Or.inl (by omega))]; exact hkf x h0 h1)
  refine ends_mono hp le_rfl ?_
  rintro σ ⟨h10, hl, hm, hG'⟩
  refine ⟨q + 1, by omega, by omega, by rw [h10, pow_succ]; push_cast; ring, ?_, ?_, ?_⟩
  · intro x hx; rw [hl x hx, hloc x hx]
  · intro a ha; rw [hm a ha, hmem a ha]
  · rw [pow_succ, mul_comm]; exact hG'

theorem time_bound (n c : ℕ) (hn : 1 ≤ n) :
    6 + 1 + (c * (3 + 1 + (n * 200 + 20)) + 3 + 1) ≤ 300 * n * (c + 1) := by
  nlinarith

/-- Child 2: the bottom-up stable merge sort phase. -/
theorem sort_spec : ∃ K : ℕ, ∀ (m : ℕ) (I : TardyJobs.Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (P : Program) (d : ℕ),
    (lim.space : ℤ) ≤ lim.word → ((wordBase I : ℤ) ^ 2) ≤ lim.word →
    header I + 16 + 5 * I.n + 2 ≤ lim.space →
    ∀ (loc μ : ℕ → ℤ), loc 2 = I.n → loc 5 = header I + 16 + I.n →
      loc 6 = header I + 16 + 2 * I.n →
      (∀ a < header I, μ a = memOf (encode I) a) →
      (∀ i < I.n, μ (header I + 16 + I.n + i) = i) →
    Ends lim P d (statements sortPhase) ⟨loc, μ⟩ (K * I.n * (Nat.clog 2 I.n + 1)) fun σ =>
      (∀ x, (x < 10 ∨ 17 < x) → σ.loc x = loc x) ∧
      (∀ a, (a < header I + 16 + I.n ∨ header I + 16 + 3 * I.n ≤ a) → σ.mem a = μ a) ∧
      ∃ π : List (Fin I.n), π.length = I.n ∧ π.Nodup ∧
        π.Pairwise (fun i j => I.p i < I.p j ∨ (I.p i = I.p j ∧ i < j)) ∧
        ∀ i (hi : i < π.length), σ.mem (header I + 16 + I.n + i) = (π[i] : ℕ) := by
  refine ⟨300, ?_⟩
  intro m I hn lim P d hw _ hsp loc μ l2 l5 l6 hin hperm
  have hh : header I = 2 + 3 * I.n := rfl
  set kf : ℤ → ℤ := fun x => μ (2 + 3 * x).toNat with hkf
  have l5' : loc 5 = ((header I + 16 + I.n : ℕ) : ℤ) := by rw [l5]; push_cast; ring
  have l6' : loc 6 = ((header I + 16 + 2 * I.n : ℕ) : ℤ) := by rw [l6]; push_cast; ring
  rw [sortPhase_eq, statements_cons, statements_cons, statements_nil]
  refine ends_setV (by simp; omega) (by simp; nlinarith [Nat.zero_le (Nat.clog 2 I.n)]) ?_
  intro loc1 hloc1
  have m1 : ∀ x, x ≠ 10 → loc1 x = loc x := by
    intro x hx; simp [hloc1, hx]
  have hO := outer_loop lim P d kf I.n (header I + 16 + I.n) (header I + 16 + 2 * I.n) loc1 μ hn hw
    (by omega) (by omega) (by omega) (by rw [m1 2 (by omega), l2])
    (by rw [m1 5 (by omega), l5']) (by rw [m1 6 (by omega), l6']) (fun x _ _ => rfl)
    (Nat.clog 2 I.n) ⟨loc1, μ⟩
    ⟨0, by omega, by omega, by simp [hloc1], fun _ _ => rfl, fun _ _ => rfl,
      goodW_one kf μ _ I.n (fun i hi => hperm i hi)⟩
  refine ends_seqB _ hO ?_ (by
    have hT : Nat.clog 2 I.n * (4 + (I.n * 200 + 20)) + 6 ≤ 300 * I.n * (Nat.clog 2 I.n + 1) := by
      nlinarith [Nat.zero_le (Nat.clog 2 I.n)]
    simp; omega)
  rintro ⟨loc2, μ2⟩ ⟨hl2, hm2, hB⟩
  dsimp only at hl2 hm2 hB
  refine ends_skip ⟨?_, ?_, ?_⟩
  · intro x hx; show loc2 x = loc x; rw [hl2 x hx, m1 x (by omega)]
  · intro a ha; show μ2 a = μ a; exact hm2 a (by omega)
  -- build the permutation
  obtain ⟨hBl, hBp, hBr⟩ := hB
  set L := slice μ2 (header I + 16 + I.n) I.n with hL
  have hn0 : 0 < I.n := by omega
  let toFin : ℤ → Fin I.n := fun x => if h : x.toNat < I.n then ⟨x.toNat, h⟩ else ⟨0, hn0⟩
  have htoFin : ∀ x : ℤ, 0 ≤ x → x < I.n → ((toFin x : ℕ) : ℤ) = x := by
    intro x h0 h1
    simp only [toFin, dif_pos (show x.toNat < I.n by omega)]
    omega
  have hkp : ∀ x : ℤ, 0 ≤ x → x < I.n → kf x = (I.p (toFin x) : ℤ) := by
    intro x h0 h1
    have e : (2 + 3 * x).toNat = 2 + 3 * (toFin x : ℕ) + 0 := by
      have := htoFin x h0 h1; omega
    simp only [hkf, e]
    rw [hin _ (by rw [hh]; omega), memOf_encode_p]
  refine ⟨L.map toFin, by simp [hBl], ?_, ?_, ?_⟩
  · have hpw : (L.map toFin).Pairwise (fun i j => i ≠ j) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hBp
      intro x y hx hy hxy heq
      have hx' := hBr x hx
      have hy' := hBr y hy
      have := congrArg (fun f : Fin I.n => ((f : ℕ) : ℤ)) heq
      rw [htoFin x (by omega) (by omega), htoFin y (by omega) (by omega)] at this
      subst this
      unfold R at hxy; omega
    exact hpw
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hBp
    intro x y hx hy hxy
    have hx' := hBr x hx
    have hy' := hBr y hy
    unfold R at hxy
    rw [hkp x (by omega) (by omega), hkp y (by omega) (by omega)] at hxy
    rcases hxy with h | ⟨h1, h2⟩
    · left; exact_mod_cast h
    · right
      refine ⟨by exact_mod_cast h1, ?_⟩
      rw [Fin.lt_def]
      have := htoFin x (by omega) (by omega)
      have := htoFin y (by omega) (by omega)
      omega
  · intro i hi
    simp only [List.getElem_map]
    have hi' : i < I.n := by simpa [hBl] using hi
    have hmem : L[i]'(by simpa using hi) ∈ L := List.getElem_mem _
    have hr := hBr _ hmem
    rw [htoFin _ (by omega) (by omega)]
    exact (slice_getElem _ _ _ _ _).symm

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Spec

section -- Solutions.WIP_LM11R_Main
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

theorem mem_lt_encode {m : ℕ} (I : Instance m) (μ : ℕ → ℤ)
    (h0 : μ 0 = m) (h1 : μ 1 = I.n)
    (hp : ∀ j : Fin I.n, μ (2 + 3 * j) = I.p j)
    (hd : ∀ j : Fin I.n, μ (2 + 3 * j + 1) = I.d j)
    (hw : ∀ j : Fin I.n, μ (2 + 3 * j + 2) = I.w j) :
    ∀ a < header I, μ a = memOf (encode I) a := by
  intro a ha
  have hH : header I = 2 + 3 * I.n := rfl
  have := mem_eq_encode I (fun a => if a < header I then μ a else 0)
    (by rw [if_pos (by omega)]; exact h0) (by rw [if_pos (by omega)]; exact h1)
    (fun j => by have := j.isLt; rw [if_pos (by omega)]; exact hp j)
    (fun j => by have := j.isLt; rw [if_pos (by omega)]; exact hd j)
    (fun j => by have := j.isLt; rw [if_pos (by omega)]; exact hw j)
    (fun a ha => by rw [if_neg (by omega)])
  have := congrFun this a
  simp only [ha, if_true] at this
  exact this

def PostPre {m : ℕ} (I : Instance m) (σ : State) : Prop :=
  ∃ (π : List (Fin I.n)) (hl : π.length = I.n), π.Nodup ∧
    π.Pairwise (fun i j => I.d i < I.d j ∨ (I.d i = I.d j ∧ i < j)) ∧
    σ.loc 2 = ((I.n : ℕ) : ℤ) ∧ σ.loc 5 = ((18 + 4 * I.n : ℕ) : ℤ) ∧
    σ.loc 3 = ((totalWeight I : ℕ) : ℤ) ∧ σ.mem 0 = m ∧ σ.mem 1 = I.n ∧
    (∀ j (hj : j < I.n), σ.mem (2 + 3 * j) = I.p (π[j]'(by rw [hl]; exact hj)) ∧
      σ.mem (2 + 3 * j + 1) = I.d (π[j]'(by rw [hl]; exact hj)) ∧
      σ.mem (2 + 3 * j + 2) = I.w (π[j]'(by rw [hl]; exact hj))) ∧
    (∀ j (hj : j < I.n), σ.mem (18 + 4 * I.n + j) = ((π[j]'(by rw [hl]; exact hj) : ℕ) : ℤ)) ∧
    (∀ a, 18 + 9 * I.n ≤ a → σ.mem a = 0)

set_option maxHeartbeats 2000000 in
theorem prefix_spec : ∃ K : ℕ, ∀ (m : ℕ), 1 ≤ m → ∀ (I : Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (P : Program) (d : ℕ), (lim.space : ℤ) ≤ lim.word →
    ((wordBase I : ℤ) ^ 2) ≤ lim.word → 20 + 9 * I.n ≤ lim.space →
    Ends lim P d (statements prefixL) ⟨frame [], memOf (encode I)⟩
      (K * I.n * (Nat.clog 2 I.n + 1)) (PostPre I) := by
  obtain ⟨K2, hsort⟩ := LM32S.sort_spec
  refine ⟨K2 + 1000, ?_⟩
  intro m hm I hn lim P d hw hw2 hsp
  set n := I.n with hn_def
  set Y := n * (Nat.clog 2 n + 1) with hY
  set X := K2 * n * (Nat.clog 2 n + 1) with hX
  have hXK : ((K2 + 1000) * n * (Nat.clog 2 n + 1)) = X + 1000 * Y := by
    rw [hX, hY]; ring
  have hcl : n ≤ Y := Nat.le_mul_of_pos_right _ (by omega)
  rw [hXK]
  have hwb1 : 1 ≤ wordBase I := by unfold wordBase; omega
  have hwb : (wordBase I : ℤ) ≤ lim.word := by
    have : (wordBase I : ℤ) ≤ (wordBase I : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ wordBase I := by exact_mod_cast hwb1
      nlinarith
    omega
  have hspz : (20 + 9 * n : ℤ) ≤ lim.space := by exact_mod_cast hsp
  simp only [prefixL, preA, List.cons_append, List.nil_append, statements_cons, statements_nil]
  -- preamble
  have e1 : Expr.val ⟨frame [], memOf (encode I)⟩ (M (k 1)) = (n : ℤ) := by
    simp [memOf_encode_1, hn_def]
  refine ends_setV (by simp [Limits.Addr]; omega) (by simp; omega) ?_
  intro L1 hL1
  rw [e1] at hL1
  refine ends_setV (by simp [hL1, abs_le]; omega) (by simp; omega) ?_
  intro L2 hL2
  refine ends_setV (by simp [hL2, hL1, abs_le]; omega) (by simp; omega) ?_
  intro L3 hL3
  refine ends_setV (by simp [hL3, hL2, hL1, abs_le]; omega) (by simp; omega) ?_
  intro L4 hL4
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro L5 hL5
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro L6 hL6
  have hInvA : InvA I n ⟨L6, memOf (encode I)⟩ := by
    refine ⟨0, by omega, by omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hL6, hL5, hL4, hL3, hL2, hL1, hn_def]
    · simp [hL6, hL5, hL4, hL3, hL2, hL1, hn_def]
    · simp [hL6, hL5, hL4, hL3, hL2, hL1, hn_def]
    · simp [hL6, hL5, hL4, hL3, hL2, hL1, hn_def]
    · simp [hL6]
    · simp [hL6, hL5, wPre_zero]
    · exact memOf_encode_0 I
    · exact memOf_encode_1 I
    · intro j; simpa using memOf_encode_p I j
    · intro j; exact memOf_encode_d I j
    · intro j; exact memOf_encode_w I j
    · intro j hj; omega
    · intro j hj; omega
    · intro a ha; exact memOf_encode_high I a (by unfold header; omega)
  refine ends_seqB (n * (3 + 1 + 100) + 3 + 1)
    (loopA_spec I lim P d hw hwb hsp n _ hInvA) ?_
    (by simp only [Expr.cost]; omega)
  rintro ⟨locA, μA⟩ ⟨i, hr, hi, ⟨l2, l4, l5, l6⟩, l18, l3, h0, h1, hp, hd, hw', hbk, hpm, hhi⟩
  dsimp only at *
  obtain rfl : i = n := by omega
  -- sort by due date
  have hin : ∀ a < header (keyInst I), μA a = memOf (encode (keyInst I)) a :=
    mem_lt_encode (keyInst I) μA h0 h1
      (fun j => by
        have := hp j
        have hkn : (keyInst I).n = I.n := rfl
        rw [if_pos (by have := j.isLt; omega)] at this; exact this)
      hd hw'
  have hperm : ∀ i < (keyInst I).n, μA (header (keyInst I) + 16 + (keyInst I).n + i) = i := by
    intro i hi
    have := hpm i hi
    rw [show header (keyInst I) + 16 + (keyInst I).n + i = 18 + 4 * I.n + i by
      unfold header; simp only [keyInst]; omega]
    exact this
  have hsortI := hsort m (keyInst I) hn lim P d hw hw2
    (by unfold header; simp only [keyInst]; omega) locA μA l2
    (by rw [l5]; unfold header; simp only [keyInst]; push_cast; ring)
    (by rw [l6]; unfold header; simp only [keyInst]; push_cast; ring) hin hperm
  refine ends_seqB X hsortI ?_ (by simp only [Expr.cost]; omega)
  rintro ⟨locS, μS⟩ ⟨hlS, hmS, π, hπl, hπn, hπs, hπ⟩
  dsimp only at hlS hmS hπ
  have hH : header (keyInst I) = 2 + 3 * I.n := rfl
  have hkn : (keyInst I).n = I.n := rfl
  simp only [hH, hkn] at hmS hπ
  change List (Fin I.n) at π
  change π.length = I.n at hπl
  change π.Pairwise (fun i j => I.d i < I.d j ∨ (I.d i = I.d j ∧ i < j)) at hπs
  -- loop B
  have hW : wPre I n = totalWeight I := by rw [hn_def]; exact wPre_n I
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro LB hLB
  have hInvB : InvB I π hπl (totalWeight I) n ⟨LB, μS⟩ := by
    refine ⟨0, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hLB, hlS 2 (by omega), l2]
    · simp [hLB, hlS 4 (by omega), l4]
    · simp [hLB, hlS 5 (by omega), l5]
    · simp [hLB, hlS 3 (by omega), l3, hW]
    · simp [hLB]
    · show μS 0 = m; rw [hmS 0 (by omega), h0]
    · show μS 1 = I.n; rw [hmS 1 (by omega), h1]
    · intro j _ hj; omega
    · intro j
      have hj := j.isLt
      obtain ⟨b1, b2, b3⟩ := hbk j hj
      refine ⟨?_, ?_, ?_⟩
      · show μS _ = _; rw [hmS _ (by omega), b1]
      · show μS _ = _; rw [hmS _ (by omega), b2]
      · show μS _ = _; rw [hmS _ (by omega), b3]
    · intro j hj
      show μS _ = _
      have := hπ j (hπl.symm ▸ hj)
      rw [show 18 + 4 * I.n + j = 2 + 3 * I.n + 16 + I.n + j by omega]
      exact this
    · intro a ha; show μS a = 0; rw [hmS a (by omega), hhi a ha]
  refine ends_seqB (n * (3 + 1 + 100) + 3 + 1)
    (loopB_spec I π hπl (totalWeight I) lim P d hw hwb hsp n _ hInvB) ?_
    (by simp only [Expr.cost]; omega)
  rintro ⟨locB, μB⟩ ⟨i, hr, hi, l2B, l4B, l5B, l3B, l18B, h0B, h1B, hJB, -, hpmB, hhiB⟩
  dsimp only at *
  obtain rfl : i = n := by omega
  refine ends_skip ⟨π, hπl, hπn, hπs, l2B, l5B, l3B, h0B, h1B, fun j hj => hJB j hj hj,
    hpmB, hhiB⟩

set_option maxHeartbeats 2000000 in
theorem main_spec : ∃ K : ℕ, ∀ (m : ℕ), 1 ≤ m → ∀ (I : Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (T2 : ℕ), (lim.space : ℤ) ≤ lim.word →
    ((wordBase I : ℤ) ^ 2) ≤ lim.word → 20 + 9 * I.n ≤ lim.space → 1 < lim.depth →
    (∀ (π : List (Fin I.n)) (hl : π.length = I.n), π.Nodup → EDD (relab I π hl) →
      Ends lim valueProgram 2 (algorithmBody false) ⟨frame [], memOf (encode (relab I π hl))⟩
        T2 (fun σ => σ.loc 0 = (algValue (relab I π hl) : ℤ))) →
    (∀ J : Instance m, algValue J ≤ totalWeight J) →
    Ends lim valueProgram 0 entry (start I) (K * I.n * (Nat.clog 2 I.n + 1) + T2)
      (fun σ => ∃ J : Instance m, EDD J ∧ ∃ e : Fin J.n ≃ Fin I.n,
        (∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j)) ∧
        σ.loc 0 = ((totalWeight I - algValue J : ℕ) : ℤ)) := by
  obtain ⟨Kp, hpre⟩ := prefix_spec
  refine ⟨Kp + 1000, ?_⟩
  intro m hm I hn lim T2 hw hw2 hsp hdep hDP hAV
  set n := I.n with hn_def
  set Y := n * (Nat.clog 2 n + 1) with hY
  set X := Kp * n * (Nat.clog 2 n + 1) with hX
  have hXK : ((Kp + 1000) * n * (Nat.clog 2 n + 1)) = X + 1000 * Y := by
    rw [hX, hY]; ring
  have hcl : n ≤ Y := Nat.le_mul_of_pos_right _ (by omega)
  rw [hXK]
  have hwb1 : 1 ≤ wordBase I := by unfold wordBase; omega
  have hwb : (wordBase I : ℤ) ≤ lim.word := by
    have : (wordBase I : ℤ) ≤ (wordBase I : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ wordBase I := by exact_mod_cast hwb1
      nlinarith
    omega
  have hspz : (20 + 9 * n : ℤ) ≤ lim.space := by exact_mod_cast hsp
  unfold entry start
  refine ends_call (X + 1000 * Y + T2 - 2) (by simp) rfl (by omega) ?_
    (by simp only [List.map_nil, List.sum_nil]; omega)
  simp only [List.map_nil, mainBody]
  refine ends_mono (ends_statements_append prefixL _ (T₁ := X) (T₂ := 1000 * Y + T2 - 2) ?_)
    (by omega) (fun _ h => h)
  refine ends_mono (hpre m hm I hn lim valueProgram (0 + 1) hw hw2 hsp) le_rfl ?_
  rintro ⟨locB, μB⟩ ⟨π, hπl, hπn, hπs, l2B, l5B, l3B, h0B, h1B, hJB, -, hhiB⟩
  dsimp only at *
  simp only [statements_cons, statements_nil]
  -- loop C
  refine ends_setV (by simp [l2B, abs_le]; omega) (by simp; omega) ?_
  intro LC1 hLC1
  refine ends_setV (by simp [hLC1, l2B, abs_le]; omega) (by simp; omega) ?_
  intro LC2 hLC2
  have hInvC : InvC n (totalWeight I) μB LC2 (16 + 6 * n) ⟨LC2, μB⟩ := by
    refine ⟨2 + 3 * n, by omega, le_rfl, by omega, ?_, ?_, ?_, fun _ _ => rfl, ?_, fun _ _ => rfl,
      fun _ _ => rfl⟩
    · simp only [hLC2, hLC1, Function.update_apply, Expr.val, Op.eval, l2B]
      simp only [show (18 : ℕ) ≠ 20 by decide, if_false, if_true]
      push_cast; ring
    · simp only [hLC2, Function.update_apply, Expr.val, Op.eval, hLC1, l2B]
      simp only [show (20 : ℕ) ≠ 18 by decide, if_false, if_true]
      push_cast; ring
    · simp only [hLC2, hLC1, Function.update_apply, l3B]
      simp only [show (3 : ℕ) ≠ 20 by decide, show (3 : ℕ) ≠ 18 by decide, if_false]
    · intro a h1 h2; omega
  refine ends_seqB ((16 + 6 * n) * (3 + 1 + 20) + 3 + 1)
    (loopC_spec n (totalWeight I) μB LC2 lim valueProgram (0 + 1) hw (by omega) _ _ hInvC) ?_
    (by simp only [Expr.cost]; omega)
  rintro ⟨locC, μC⟩ ⟨a0, hr, -, -, -, -, l3C, hlo, hmid, hhiC, -⟩
  dsimp only at *
  -- the memory is exactly the relabelled instance
  set J := relab I π hπl with hJdef
  have hEDD : EDD J := relab_EDD I π hπl hπs
  have hμC : μC = memOf (encode J) := by
    apply mem_eq_encode J μC
    · rw [hlo 0 (by omega), h0B]
    · rw [hlo 1 (by omega), h1B]; rfl
    · intro j; have hj := j.isLt; change j.val < n at hj
      rw [hlo _ (by omega), (hJB j hj).1]; rfl
    · intro j; have hj := j.isLt; change j.val < n at hj
      rw [hlo _ (by omega), (hJB j hj).2.1]; rfl
    · intro j; have hj := j.isLt; change j.val < n at hj
      rw [hlo _ (by omega), (hJB j hj).2.2]; rfl
    · intro a ha
      change 2 + 3 * n ≤ a at ha
      rcases Nat.lt_or_ge a (18 + 9 * n) with h | h
      · exact hmid a ha (by omega)
      · rw [hhiC a h]; exact hhiB a h
  -- the call
  refine ends_seqB (0 + 2 + T2)
    (R := fun σ => σ.loc 21 = (algValue J : ℤ) ∧ σ.loc 3 = (totalWeight I : ℤ))
    (ends_call T2 (by simp) rfl (by omega) ?_ (by simp)) ?_ (by simp only [Expr.cost]; omega)
  · simp only [List.map_nil, hμC]
    refine ends_mono (hDP π hπl hπn hEDD) le_rfl ?_
    intro σ' h'
    refine ⟨by simp only [Function.update_self, h']; rfl, ?_⟩
    simp [l3C]
  rintro ⟨locD, μD⟩ ⟨l21, l3D⟩
  dsimp only at l21 l3D
  have hav : algValue J ≤ totalWeight I := by
    have := hAV J
    rwa [relab_totalWeight I π hπl hπn] at this
  have bW : totalWeight I ≤ wordBase I := by unfold wordBase; omega
  refine ends_setB ?_ (by simp; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l21, l3D, abs_le]
    and_intros <;> first | trivial | omega
  refine ends_skip ⟨J, hEDD, relabEquiv I π hπl hπn, relab_fields I π hπl hπn, ?_⟩
  simp only [Function.update_self, Expr.val, Op.eval, l21, l3D]
  push_cast [hav]
  ring

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_Main

section -- Solutions.WIP_LM11R_Local
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- Memory below `S` from `μ₁`, above from `μ₂`. -/
def merge (S : ℕ) (μ₁ μ₂ : ℕ → ℤ) : ℕ → ℤ := fun a => if a < S then μ₁ a else μ₂ a

theorem calls2_ext : Calls2 extractionBody = true := by decide

section
variable {l l' : Limits} (h : LimLe l l')
include h

lemma expr_local {loc : ℕ → ℤ} {μ ν : ℕ → ℤ} (hag : ∀ a < l.space, ν a = μ a) :
    ∀ {e : Expr}, e.Safe l ⟨loc, μ⟩ →
      e.val ⟨loc, ν⟩ = e.val ⟨loc, μ⟩ ∧ e.Safe l' ⟨loc, ν⟩
  | .const _, hs => ⟨rfl, le_trans hs h.word⟩
  | .var _, _ => ⟨rfl, trivial⟩
  | .op o a b, hs => by
    obtain ⟨ha1, ha2⟩ := expr_local hag hs.1
    obtain ⟨hb1, hb2⟩ := expr_local hag hs.2.1
    refine ⟨by simp only [Expr.val, ha1, hb1], ha2, hb2, ?_⟩
    simp only [ha1, hb1]
    exact le_trans hs.2.2 h.word
  | .load a, hs => by
    obtain ⟨ha1, ha2⟩ := expr_local hag hs.1
    have hA := hs.2
    refine ⟨?_, ha2, ?_⟩
    · simp only [Expr.val, ha1]
      exact hag _ (by have := hA.2; unfold Limits.Addr at hA; omega)
    · show l'.Addr (a.val ⟨loc, ν⟩)
      rw [ha1]; exact addr h hA

lemma cond_local {loc : ℕ → ℤ} {μ ν : ℕ → ℤ} (hag : ∀ a < l.space, ν a = μ a) :
    ∀ {c : Cond}, c.Safe l ⟨loc, μ⟩ →
      (c.Holds ⟨loc, ν⟩ ↔ c.Holds ⟨loc, μ⟩) ∧ c.Safe l' ⟨loc, ν⟩
  | .lt a b, hs => by
    obtain ⟨ha1, ha2⟩ := expr_local h hag hs.1
    obtain ⟨hb1, hb2⟩ := expr_local h hag hs.2
    exact ⟨by simp only [Cond.Holds, ha1, hb1], ha2, hb2⟩
  | .eq a b, hs => by
    obtain ⟨ha1, ha2⟩ := expr_local h hag hs.1
    obtain ⟨hb1, hb2⟩ := expr_local h hag hs.2
    exact ⟨by simp only [Cond.Holds, ha1, hb1], ha2, hb2⟩

theorem transfer_local {P P' : Program} (hP : P[2]? = some intervalBody)
    (hP' : P'[2]? = some intervalBody) {d : ℕ} {s : Stmt} {σ σ' : State} {c : ℕ}
    (hx : Exec l P d s σ σ' c) : Calls2 s = true → ∀ ν : ℕ → ℤ,
      (∀ a < l.space, ν a = σ.mem a) →
      Exec l' P' (d + 1) s ⟨σ.loc, ν⟩ ⟨σ'.loc, merge l.space σ'.mem ν⟩ c := by
  induction hx with
  | @skip d σ =>
    intro _ ν hag
    have : merge l.space σ.mem ν = ν := by
      funext a; unfold merge; split_ifs with ha
      · exact (hag a ha).symm
      · rfl
    rw [this]; exact .skip
  | @set d σ x e hs =>
    intro _ ν hag
    obtain ⟨h1, h2⟩ := expr_local h hag hs
    have : merge l.space σ.mem ν = ν := by
      funext a; unfold merge; split_ifs with ha
      · exact (hag a ha).symm
      · rfl
    have e2 := Exec.set (lim := l') (P := P') (d := d + 1) (x := x) h2
    simp only [h1] at e2
    rw [this]; exact e2
  | @store d σ a e ha he hA =>
    intro _ ν hag
    obtain ⟨h1, h2⟩ := expr_local h hag ha
    obtain ⟨h3, h4⟩ := expr_local h hag he
    have e2 := Exec.store (lim := l') (P := P') (d := d + 1) h2 h4
      (by rw [h1]; exact addr h hA)
    simp only [h1, h3] at e2
    have : merge l.space (Function.update σ.mem (a.val σ).toNat (e.val σ)) ν =
        Function.update ν (a.val σ).toNat (e.val σ) := by
      funext b; unfold merge
      have hA2 := hA.2
      have hA1 := hA.1
      by_cases hb : b = (a.val σ).toNat
      · subst hb
        rw [if_pos (show (a.val σ).toNat < l.space by omega)]
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hb]
        split_ifs with hbl
        · exact (hag b hbl).symm
        · rfl
    rw [this]; exact e2
  | @seq d σ σ' σ'' s₁ s₂ c₁ c₂ _ _ ih1 ih2 =>
    intro hc ν hag
    simp only [Calls2, Bool.and_eq_true] at hc
    have e1 := ih1 hc.1 ν hag
    have e2 := ih2 hc.2 (merge l.space σ'.mem ν) (fun a ha => by unfold merge; rw [if_pos ha])
    have : merge l.space σ''.mem (merge l.space σ'.mem ν) = merge l.space σ''.mem ν := by
      funext a; unfold merge; split_ifs <;> rfl
    rw [this] at e2
    exact .seq e1 e2
  | @iteTrue d σ σ' c s₁ s₂ k hc hh _ ih =>
    intro hc' ν hag
    simp only [Calls2, Bool.and_eq_true] at hc'
    obtain ⟨h1, h2⟩ := cond_local h hag hc
    exact .iteTrue h2 (h1.2 hh) (ih hc'.1 ν hag)
  | @iteFalse d σ σ' c s₁ s₂ k hc hh _ ih =>
    intro hc' ν hag
    simp only [Calls2, Bool.and_eq_true] at hc'
    obtain ⟨h1, h2⟩ := cond_local h hag hc
    exact .iteFalse h2 (fun x => hh (h1.1 x)) (ih hc'.2 ν hag)
  | @whileFalse d σ c s hc hh =>
    intro _ ν hag
    obtain ⟨h1, h2⟩ := cond_local h hag hc
    have : merge l.space σ.mem ν = ν := by
      funext a; unfold merge; split_ifs with ha
      · exact (hag a ha).symm
      · rfl
    rw [this]; exact .whileFalse h2 (fun x => hh (h1.1 x))
  | @whileTrue d σ σ' σ'' c s k₁ k₂ hc hh _ _ ih1 ih2 =>
    intro hc' ν hag
    have hb : Calls2 s = true := by simpa [Calls2] using hc'
    obtain ⟨h1, h2⟩ := cond_local h hag hc
    have e1 := ih1 hb ν hag
    have e2 := ih2 hc' (merge l.space σ'.mem ν) (fun a ha => by unfold merge; rw [if_pos ha])
    have : merge l.space σ''.mem (merge l.space σ'.mem ν) = merge l.space σ''.mem ν := by
      funext a; unfold merge; split_ifs <;> rfl
    rw [this] at e2
    exact .whileTrue h2 (h1.2 hh) e1 e2
  | @call d σ σ' p args x body k ha hp hd _ ih =>
    intro hc ν hag
    simp only [Calls2, beq_iff_eq] at hc
    subst hc
    rw [hP] at hp
    cases hp
    have hargs : ∀ e ∈ args, e.val ⟨σ.loc, ν⟩ = e.val σ ∧ e.Safe l' ⟨σ.loc, ν⟩ :=
      fun e he => expr_local h hag (ha e he)
    have hmap : args.map (·.val ⟨σ.loc, ν⟩) = args.map (·.val σ) :=
      List.map_congr_left (fun e he => (hargs e he).1)
    have e1 := ih calls2_int ν hag
    have e2 := Exec.call (lim := l') (P := P') (d := d + 1) (x := x)
      (σ := ⟨σ.loc, ν⟩) (fun e he => (hargs e he).2) hP' (by have := h.depth; omega)
      (by rw [hmap]; exact e1)
    exact e2

end

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_Local

section -- Solutions.WIP_LM11R_SProg
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

def loopM : Stmt := statements [
  .ite (v 7 <' M (k 2 +' k 3 *' v 18 +' k 1)) (.set 7 (M (k 2 +' k 3 *' v 18 +' k 1))) .skip,
  increment 18]

def loopL : Stmt := statements [.set 25 (k 2 *' v 25), increment 26]

def loopP : Stmt := statements [.set 27 (v 27 *' (v 7 +' k 1)), increment 28]

def loopCopy : Stmt := statements [.store (v 23 +' v 18) (M (v 5 +' v 18)), increment 18]

def loopD : Stmt := statements [
  .set 19 (M (v 23 +' v 18)),
  .store (v 23 +' v 2 +' k 2 *' v 19) (M (v 22 +' k 2 *' v 18)),
  .store (v 23 +' v 2 +' k 2 *' v 19 +' k 1) (M (v 22 +' k 2 *' v 18 +' k 1)),
  increment 18]

def ph2L : List Stmt := [
  .set 7 (k 0), .set 18 (k 0), .while (v 18 <' v 2) loopM,
  .set 24 (M (k 0)),
  .set 25 (k 1), .set 26 (k 0), .while (v 25 <' v 7) loopL,
  .set 27 (k 1), .set 28 (k 1), .while (v 28 <' v 24) loopP,
  .set 29 (v 27 *' (v 7 +' k 1)),
  .set 30 (v 24 *' v 27 *' v 24 *' v 7 *' v 7 *' (k 1 +' v 26)),
  .set 31 (v 24 *' v 29),
  .set 23 (k 20 +' k 10 *' v 2 +' k 2 *' v 24 +' k 3 *' v 29 +' k 3 *' v 31 +' k 3 *' v 30)]

def ph3L : List Stmt := [
  .set 18 (k 0), .while (v 18 <' v 2) loopCopy,
  .set 18 (k 2 +' k 3 *' v 2), .set 20 (k 18 +' k 9 *' v 2), .while (v 18 <' v 20) loopC]

def ph4L : List Stmt := [
  .call 3 [] 21, .call 1 [] 22,
  .set 18 (k 0), .while (v 18 <' v 2) loopD,
  .set 0 (v 23 +' v 2)]

/-- After relabelling: dmax, clog₂ dmax, (dmax+1)^(m-1), the safe address `Z`;
copy the permutation to `Z`, clear scratch; DP with backlinks, extraction, and
re-index the output schedule to the original jobs at `Z + n`. -/
def schedBody : Stmt := statements (prefixL ++ (ph2L ++ (ph3L ++ ph4L)))

def schedProgram : Program := [schedBody, extractionBody, intervalBody, algorithmBody true]

/-- The safe address: records region bound of the backlink DP plus `2n`. -/
def Zf (m n d : ℕ) : ℕ :=
  20 + 10 * n + 2 * m + 3 * ((d + 1) ^ (m - 1) * (d + 1)) + 3 * (m * ((d + 1) ^ (m - 1) * (d + 1)))
    + 3 * (m * (d + 1) ^ (m - 1) * m * d * d * (1 + Nat.clog 2 d))

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_SProg

section -- Solutions.WIP_LM32_Init
set_option autoImplicit false

namespace LawlerCompress.LM32
open Light LawlerCompress.TardyJobs

/-- running maximum of due dates of jobs with index < i -/
def dPre {m : ℕ} (I : TardyJobs.Instance m) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin I.n => (j : ℕ) < i)).sup I.d

theorem dPre_zero {m : ℕ} (I : TardyJobs.Instance m) : dPre I 0 = 0 := by
  simp [dPre]

theorem dPre_succ {m : ℕ} (I : TardyJobs.Instance m) (i : ℕ) (hi : i < I.n) :
    dPre I (i + 1) = max (dPre I i) (I.d ⟨i, hi⟩) := by
  unfold dPre
  have : (Finset.univ.filter (fun j : Fin I.n => (j : ℕ) < i + 1)) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin I.n => (j : ℕ) < i)) := by
    ext j; simp [Fin.ext_iff]; omega
  rw [this, Finset.sup_insert]
  exact max_comm _ _

theorem dPre_n {m : ℕ} (I : TardyJobs.Instance m) : dPre I I.n = dmax I := by
  unfold dPre dmax; congr 1; ext j; simp

section
variable {m : ℕ} (I : TardyJobs.Instance m)

/-- register file after the first ten assignments, with loop counter `i` and running max. -/
def Regs1 (loc : ℕ → ℤ) : Prop :=
  loc 1 = m ∧ loc 2 = I.n ∧ loc 3 = header I ∧ loc 4 = header I + 16 ∧
  loc 5 = header I + 16 + I.n ∧ loc 6 = header I + 16 + 2 * I.n ∧
  loc 7 = header I + 16 + 3 * I.n ∧ loc 8 = header I + 16 + 4 * I.n + 1

def Inv1 (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = I.n - i ∧ i ≤ I.n ∧ Regs1 I σ.loc ∧ σ.loc 10 = i ∧ σ.loc 9 = dPre I i ∧
    (∀ a < header I, σ.mem a = memOf (encode I) a) ∧
    (∀ j : Fin I.n, (j : ℕ) < i → σ.mem (header I + 16 + j) = I.p j ∧
      σ.mem (header I + 16 + I.n + j) = (j : ℕ))

end

theorem init_loop1 {m : ℕ} (I : TardyJobs.Instance m) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsp : header I + 16 + 5 * I.n + 2 ≤ lim.space) :
    ∀ r σ, Inv1 I r σ → Ends lim P d
      (.while (v 10 <' v 2) (statements [
        .store (v 5 +' v 10) (v 10),
        .store (v 4 +' v 10) (jobField 0 (v 10)),
        .ite (v 9 <' jobField 1 (v 10)) (.set 9 (jobField 1 (v 10))) .skip,
        increment 10]))
      σ (r * (3 + 1 + 50) + 3 + 1) (Inv1 I 0) := by
  have hh : header I = 2 + 3 * I.n := rfl
  apply ends_while (Inv1 I) 50
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l10, l9, hin, hA⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l2] at hc
    have hi' : i < I.n := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hsw : (lim.space : ℤ) ≥ 3 * I.n + 2 + 16 + 5 * I.n + 2 := by
      rw [hh] at hsp; omega
    simp only [statements_cons, statements_nil, increment, jobField]
    have hj := memOf_encode_p I ⟨i, hi'⟩
    have hjd := memOf_encode_d I ⟨i, hi'⟩
    simp only at hj hjd
    have hin0 := hin (2 + 3 * i + 0) (by rw [hh]; omega)
    have hin1 := hin (2 + 3 * i + 1) (by rw [hh]; omega)
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l5, l10, abs_le]; omega
    · simp
    · simp [l5, l10, Limits.Addr]; omega
    intro μ1 hμ1
    refine ends_storeV ?_ ?_ ?_ (by simp [jobField]) ?_
    · simp [l4, l10, abs_le]; omega
    · simp [jobField, l10, abs_le, Limits.Addr]; omega
    · simp [l4, l10, Limits.Addr]; omega
    intro μ2 hμ2
    have hμ2a : ∀ a, μ2 a = if a = header I + 16 + i then (I.p ⟨i, hi'⟩ : ℤ) else
        if a = header I + 16 + I.n + i then (i : ℤ) else μ a := by
      intro a
      simp only [hμ2, hμ1, Function.update_apply, Expr.val, Op.eval, l4, l5, l10, jobField]
      have e1 : (((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * (i : ℤ) + ((0 : ℕ) : ℤ)).toNat = 2 + 3 * i + 0 := by
        omega
      rw [e1, hin0, hj]
      split_ifs <;> first | rfl | omega
    have hd1 : μ2 (2 + 3 * i + 1) = I.d ⟨i, hi'⟩ := by
      rw [hμ2a, if_neg (by omega), if_neg (by omega), hin1, hjd]
    have e2 : (((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * (i : ℤ) + ((1 : ℕ) : ℤ)).toNat = 2 + 3 * i + 1 := by
      omega
    refine ends_seqB 20 (R := fun σ => σ.mem = μ2 ∧ σ.loc 9 = dPre I (i + 1) ∧
        ∀ x, x ≠ 9 → σ.loc x = loc x) ?_ ?_ (by simp [jobField])
    · refine ends_iteB ?_ (by simp [jobField]) ?_ ?_
      · simp [jobField, l10, abs_le, Limits.Addr]; omega
      · intro hc
        simp only [Cond.Holds, Expr.val, Op.eval, jobField, l9, l10, e2, hd1] at hc
        refine ends_set ?_ (by simp [jobField]) ?_
        · simp [jobField, l10, abs_le, Limits.Addr]; omega
        · refine ⟨rfl, ?_, ?_⟩
          · simp only [Function.update_self, Expr.val, Op.eval, jobField, l10, e2, hd1,
              dPre_succ I i hi']
            push_cast; omega
          · intro x hx; simp [Function.update_apply, hx]
      · intro hc
        simp only [Cond.Holds, Expr.val, Op.eval, jobField, l9, l10, e2, hd1] at hc
        refine ends_skip ⟨rfl, ?_, fun _ _ => rfl⟩
        simp only [l9, dPre_succ I i hi']
        push_cast; omega
    · rintro ⟨loc', μ'⟩ ⟨hm', l9', hl'⟩
      dsimp only at hm' l9' hl'
      subst hm'
      refine ends_setB ?_ (by simp) ?_
      · simp [hl' 10 (by omega), l10, abs_le]; omega
      refine ends_skip ⟨i + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Regs1, Function.update_apply]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hl', l1, l2, l3, l4, l5, l6, l7, l8]
      · simp [hl' 10 (by omega), l10]
      · simp [l9']
      · intro a ha
        dsimp only
        rw [hμ2a, if_neg (by omega), if_neg (by omega), hin a ha]
      · intro j hj
        dsimp only
        rw [hμ2a, hμ2a]
        rcases Nat.lt_or_ge (j : ℕ) i with hji | hji
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hA j hji
        · have : j = ⟨i, hi'⟩ := Fin.ext (by simp; omega)
          subst this
          simp; omega
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l2] at hc
    have hi' : i = I.n := by push_cast at hc; omega
    subst hi'
    exact ⟨I.n, by omega, le_rfl, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l10, l9, hin, hA⟩

end LawlerCompress.LM32

end -- Solutions.WIP_LM32_Init

section -- Solutions.WIP_LM11R_SLoops
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-! ## dmax loop -/

def InvM {m : ℕ} (J : Instance m) (loc0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = J.n - i ∧ i ≤ J.n ∧ σ.mem = μ0 ∧ σ.loc 18 = ((i : ℕ) : ℤ) ∧
    σ.loc 7 = ((dPre J i : ℕ) : ℤ) ∧ ∀ x, x ≠ 7 → x ≠ 18 → σ.loc x = loc0 x

theorem loopM_spec {m : ℕ} (J : Instance m) (loc0 μ0 : ℕ → ℤ) (lim : Limits) (P : Program)
    (d : ℕ) (hw : (lim.space : ℤ) ≤ lim.word) (hwb : (wordBase J : ℤ) ≤ lim.word)
    (hsp : 2 + 3 * J.n ≤ lim.space) (l2 : loc0 2 = ((J.n : ℕ) : ℤ))
    (hd : ∀ j : Fin J.n, μ0 (2 + 3 * j + 1) = J.d j) :
    ∀ r σ, InvM J loc0 μ0 r σ → Ends lim P d (.while (v 18 <' v 2) loopM)
      σ (r * (3 + 1 + 40) + 3 + 1) (InvM J loc0 μ0 0) := by
  apply ends_while (InvM J loc0 μ0) 40
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, hμ, l18, l7, hl⟩
  dsimp only at *
  subst μ
  have L2 : loc 2 = J.n := by rw [hl 2 (by omega) (by omega), l2]
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, L2] at hc
    have hi' : i < J.n := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hspz : (2 + 3 * J.n : ℤ) ≤ lim.space := by exact_mod_cast hsp
    have hdi := hd ⟨i, hi'⟩
    simp only at hdi
    have bd := le_wordBase_d J ⟨i, hi'⟩
    have bP : dPre J i ≤ wordBase J := le_trans (Finset.sup_le fun j _ => dmax_ge J j)
      (by unfold wordBase; omega)
    have hsucc := dPre_succ J i hi'
    have e2 : Expr.val ⟨loc, μ0⟩ (M (k 2 +' k 3 *' v 18 +' k 1)) = J.d ⟨i, hi'⟩ := by
      simp only [Expr.val, Op.eval, l18, cast_add', cast_mul', toNat_cast']; exact hdi
    simp only [loopM, statements_cons, statements_nil, increment]
    refine ends_seqB 30 (R := fun σ => σ.mem = μ0 ∧ σ.loc 7 = ((dPre J (i + 1) : ℕ) : ℤ) ∧
        ∀ x, x ≠ 7 → σ.loc x = loc x) ?_ ?_ (by simp)
    · refine ends_iteB ?_ (by simp) ?_ ?_
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, l18, cast_add', cast_mul',
          toNat_cast', Limits.Addr, abs_le]
        push_cast at hspz hw ⊢
        and_intros <;> first | trivial | omega
      · intro hc
        simp only [Cond.Holds] at hc
        rw [e2] at hc
        simp only [Expr.val, l7] at hc
        refine ends_set ?_ (by simp) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, l18, cast_add', cast_mul',
            toNat_cast', Limits.Addr, abs_le]
          push_cast at hspz hw ⊢
          and_intros <;> first | trivial | omega
        · refine ⟨rfl, ?_, fun x hx => by simp [Function.update_apply, hx]⟩
          simp only [Function.update_self, e2, hsucc]
          push_cast at hc ⊢; omega
      · intro hc
        simp only [Cond.Holds] at hc
        rw [e2] at hc
        simp only [Expr.val, l7] at hc
        refine ends_skip ⟨rfl, ?_, fun _ _ => rfl⟩
        simp only [l7, hsucc]
        push_cast at hc ⊢; omega
    · rintro ⟨loc', μ'⟩ ⟨hm', l7', hl'⟩
      dsimp only at hm' l7' hl'
      subst hm'
      refine ends_setB ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, hl' 18 (by omega), l18, abs_le]
        push_cast at hspz hw ⊢
        and_intros <;> first | trivial | omega
      refine ends_skip ⟨i + 1, by omega, by omega, rfl, ?_, ?_, ?_⟩
      · simp [hl' 18 (by omega), l18]
      · simp [l7']
      · intro x h7 h18
        simp only [Function.update_apply, h18, if_false]
        rw [hl' x h7, hl x h7 h18]
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, L2] at hc
    have : i = J.n := by omega
    subst this
    exact ⟨J.n, by omega, le_rfl, rfl, l18, l7, hl⟩

/-! ## clog loop -/

def InvL (dd : ℕ) (loc0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ q, r = Nat.clog 2 dd - q ∧ q ≤ Nat.clog 2 dd ∧ σ.mem = μ0 ∧
    σ.loc 25 = ((2 ^ q : ℕ) : ℤ) ∧ σ.loc 26 = ((q : ℕ) : ℤ) ∧
    ∀ x, x ≠ 25 → x ≠ 26 → σ.loc x = loc0 x

theorem loopL_spec (dd : ℕ) (loc0 μ0 : ℕ → ℤ) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (2 * dd : ℤ) ≤ lim.word) (h100 : (20 : ℤ) ≤ lim.word)
    (l7 : loc0 7 = ((dd : ℕ) : ℤ)) :
    ∀ r σ, InvL dd loc0 μ0 r σ → Ends lim P d (.while (v 25 <' v 7) loopL)
      σ (r * (3 + 1 + 20) + 3 + 1) (InvL dd loc0 μ0 0) := by
  apply ends_while (InvL dd loc0 μ0) 20
  rintro r ⟨loc, μ⟩ ⟨q, rfl, hq, hμ, l25, l26, hl⟩
  dsimp only at *
  subst μ
  have L7 : loc 7 = dd := by rw [hl 7 (by omega) (by omega), l7]
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l25, L7] at hc
    have hc' : 2 ^ q < dd := by exact_mod_cast hc
    have hq' : q < Nat.clog 2 dd := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hc'
    have hz : (2 : ℤ) ^ q < dd := by exact_mod_cast hc'
    have hqq : (q : ℤ) < 2 ^ q := by exact_mod_cast Nat.lt_two_pow_self
    refine ⟨by omega, ?_⟩
    simp only [loopL, statements_cons, statements_nil, increment]
    refine ends_setB ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, l25, abs_le]
      push_cast at hw ⊢
      have : (0 : ℤ) ≤ 2 ^ q := by positivity
      and_intros <;> first | trivial | omega
    refine ends_setB ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l26, abs_le]
      simp only [show (26 : ℕ) ≠ 25 by decide, if_false, l26]
      push_cast at hw ⊢
      and_intros <;> first | trivial | omega
    refine ends_skip ⟨q + 1, by omega, by omega, rfl, ?_, ?_, ?_⟩
    · simp [Function.update_apply, l25, pow_succ]; ring
    · simp [Function.update_apply, l26]
    · intro x h25 h26
      simp only [Function.update_apply, h25, h26, if_false]
      exact hl x h25 h26
  · intro hc
    simp only [Cond.Holds, Expr.val, l25, L7, not_lt] at hc
    have hc' : dd ≤ 2 ^ q := by exact_mod_cast hc
    have := Nat.clog_le_of_le_pow hc'
    have hqe : q = Nat.clog 2 dd := by omega
    subst hqe
    exact ⟨Nat.clog 2 dd, by omega, le_rfl, rfl, l25, l26, hl⟩

/-! ## power loop -/

def InvP (dd mm : ℕ) (loc0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ q, r = mm - q ∧ 1 ≤ q ∧ q ≤ mm ∧ σ.mem = μ0 ∧
    σ.loc 27 = (((dd + 1) ^ (q - 1) : ℕ) : ℤ) ∧ σ.loc 28 = ((q : ℕ) : ℤ) ∧
    ∀ x, x ≠ 27 → x ≠ 28 → σ.loc x = loc0 x

theorem loopP_spec (dd mm : ℕ) (hmm : 1 ≤ mm) (loc0 μ0 : ℕ → ℤ) (lim : Limits) (P : Program)
    (d : ℕ) (hw : (((dd + 1) ^ mm : ℕ) : ℤ) ≤ lim.word) (hw' : (mm + 1 : ℤ) ≤ lim.word)
    (h100 : (20 : ℤ) ≤ lim.word)
    (l7 : loc0 7 = ((dd : ℕ) : ℤ)) (l24 : loc0 24 = ((mm : ℕ) : ℤ)) :
    ∀ r σ, InvP dd mm loc0 μ0 r σ → Ends lim P d (.while (v 28 <' v 24) loopP)
      σ (r * (3 + 1 + 20) + 3 + 1) (InvP dd mm loc0 μ0 0) := by
  apply ends_while (InvP dd mm loc0 μ0) 20
  rintro r ⟨loc, μ⟩ ⟨q, rfl, hq1, hq, hμ, l27, l28, hl⟩
  dsimp only at *
  subst μ
  have L7 : loc 7 = dd := by rw [hl 7 (by omega) (by omega), l7]
  have L24 : loc 24 = mm := by rw [hl 24 (by omega) (by omega), l24]
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l28, L24] at hc
    have hc' : q < mm := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hpow : (dd + 1) ^ (q - 1) * (dd + 1) = (dd + 1) ^ q := by
      rw [← pow_succ]; congr 1; omega
    have hpq : (dd + 1) ^ q ≤ (dd + 1) ^ mm := Nat.pow_le_pow_right (by omega) (by omega)
    have hd1 : dd + 1 ≤ (dd + 1) ^ mm := Nat.le_self_pow (by omega) _
    have hz1 : (((dd + 1) ^ q : ℕ) : ℤ) ≤ (((dd + 1) ^ mm : ℕ) : ℤ) := by exact_mod_cast hpq
    have hz2 : ((dd + 1 : ℕ) : ℤ) ≤ (((dd + 1) ^ mm : ℕ) : ℤ) := by exact_mod_cast hd1
    simp only [loopP, statements_cons, statements_nil, increment]
    refine ends_setB ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, l27, L7, abs_le]
      rw [cast_add', cast_mul', hpow]
      and_intros <;> first | trivial | omega
    refine ends_setB ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, abs_le]
      simp only [show (28 : ℕ) ≠ 27 by decide, if_false, l28]
      push_cast at hw' ⊢
      and_intros <;> first | trivial | omega
    refine ⟨_, 0, Exec.skip, Nat.zero_le _, q + 1, by omega, by omega, by omega, rfl, ?_, ?_, ?_⟩
    · simp only [Function.update_apply, show (27 : ℕ) ≠ 28 by decide, if_false, if_true,
        Expr.val, Op.eval, l27, L7]
      rw [cast_add', cast_mul', hpow]; simp
    · simp [Function.update_apply, l28]
    · intro x h27 h28
      simp only [Function.update_apply, h27, h28, if_false]
      exact hl x h27 h28
  · intro hc
    simp only [Cond.Holds, Expr.val, l28, L24, not_lt] at hc
    have : q = mm := by push_cast at hc; omega
    exact ⟨q, by omega, hq1, hq, rfl, l27, l28, hl⟩

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_SLoops

section -- Solutions.WIP_LM11R_SPh2
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

theorem sq_facts (x : ℤ) : (1 ≤ x → x ≤ x ^ 2) ∧ (6 ≤ x → 36 ≤ x ^ 2 ∧ 2 * x ≤ x ^ 2) := by
  refine ⟨fun h => by nlinarith, fun h => ⟨by nlinarith, by nlinarith⟩⟩

theorem Zf_ge (m n dd : ℕ) : 20 + 10 * n + 2 * m ≤ Zf m n dd := by unfold Zf; omega

set_option maxHeartbeats 1000000 in
theorem zb_facts (m n dd L Z : ℕ) (w : ℤ) (hm : 1 ≤ m) (hd1 : 1 ≤ dd)
    (hZu : Z = 20 + 10 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) +
      3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) +
      3 * (m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L)))
    (hZw : ((Z : ℕ) : ℤ) ≤ w) :
    (((m * (dd + 1) ^ (m - 1) : ℕ) : ℤ) ≤ w) ∧
    (((m * (dd + 1) ^ (m - 1) * m : ℕ) : ℤ) ≤ w) ∧
    (((m * (dd + 1) ^ (m - 1) * m * dd : ℕ) : ℤ) ≤ w) ∧
    (((m * (dd + 1) ^ (m - 1) * m * dd * dd : ℕ) : ℤ) ≤ w) ∧
    (((m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L) : ℕ) : ℤ) ≤ w) ∧
    (((1 + L : ℕ) : ℤ) ≤ w) ∧
    ((((dd + 1) ^ (m - 1) * (dd + 1) : ℕ) : ℤ) ≤ w) ∧
    (((m * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤ w) ∧
    (((dd + 1 : ℕ) : ℤ) ≤ w) ∧
    (((20 + 10 * n : ℕ) : ℤ) ≤ w) ∧
    (((20 + 10 * n + 2 * m : ℕ) : ℤ) ≤ w) ∧
    (((20 + 10 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤ w) ∧
    (((20 + 10 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) + 3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) : ℕ) : ℤ) ≤ w) ∧
    (((10 * n : ℕ) : ℤ) ≤ w) ∧
    (((2 * m : ℕ) : ℤ) ≤ w) ∧
    (((3 * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤ w) ∧
    (((3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) : ℕ) : ℤ) ≤ w) ∧
    (((3 * (m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L)) : ℕ) : ℤ) ≤ w) := by
  have hP1 : 1 ≤ (dd + 1) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have k1 : m * (dd + 1) ^ (m - 1) ≤ m * (dd + 1) ^ (m - 1) * m :=
    Nat.le_mul_of_pos_right _ (by omega)
  have k2 : m * (dd + 1) ^ (m - 1) * m ≤ m * (dd + 1) ^ (m - 1) * m * dd :=
    Nat.le_mul_of_pos_right _ (by omega)
  have k3 : m * (dd + 1) ^ (m - 1) * m * dd ≤ m * (dd + 1) ^ (m - 1) * m * dd * dd :=
    Nat.le_mul_of_pos_right _ (by omega)
  have k4 : m * (dd + 1) ^ (m - 1) * m * dd * dd ≤
      m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L) := Nat.le_mul_of_pos_right _ (by omega)
  have k5 : 1 + L ≤ m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L) :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))
  have k0 : m ≤ m * (dd + 1) ^ (m - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have k6 : (dd + 1) ^ (m - 1) ≤ (dd + 1) ^ (m - 1) * (dd + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have k7 : (dd + 1) ^ (m - 1) * (dd + 1) ≤ m * ((dd + 1) ^ (m - 1) * (dd + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have c0 : ((m * (dd + 1) ^ (m - 1) : ℕ) : ℤ) ≤ w := by
    have : m * (dd + 1) ^ (m - 1) ≤ Z := by omega
    have : ((m * (dd + 1) ^ (m - 1) : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have c1 : ((m * (dd + 1) ^ (m - 1) * m : ℕ) : ℤ) ≤ w := by
    have : m * (dd + 1) ^ (m - 1) * m ≤ Z := by omega
    have : ((m * (dd + 1) ^ (m - 1) * m : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have c2 : ((m * (dd + 1) ^ (m - 1) * m * dd : ℕ) : ℤ) ≤ w := by
    have : m * (dd + 1) ^ (m - 1) * m * dd ≤ Z := by omega
    have : ((m * (dd + 1) ^ (m - 1) * m * dd : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have c3 : ((m * (dd + 1) ^ (m - 1) * m * dd * dd : ℕ) : ℤ) ≤ w := by
    have : m * (dd + 1) ^ (m - 1) * m * dd * dd ≤ Z := by omega
    have : ((m * (dd + 1) ^ (m - 1) * m * dd * dd : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by
      exact_mod_cast this
    omega
  have c4 : ((m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L) : ℕ) : ℤ) ≤ w := by
    have : m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L) ≤ Z := by omega
    have : ((m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L) : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by
      exact_mod_cast this
    omega
  have c5 : ((1 + L : ℕ) : ℤ) ≤ w := by
    have : 1 + L ≤ Z := by omega
    have : ((1 + L : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have c6 : (((dd + 1) ^ (m - 1) * (dd + 1) : ℕ) : ℤ) ≤ w := by
    have : (dd + 1) ^ (m - 1) * (dd + 1) ≤ Z := by omega
    have : (((dd + 1) ^ (m - 1) * (dd + 1) : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have c7 : ((m * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤ w := by
    have : m * ((dd + 1) ^ (m - 1) * (dd + 1)) ≤ Z := by omega
    have : ((m * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by
      exact_mod_cast this
    omega
  have c8 : ((dd + 1 : ℕ) : ℤ) ≤ w := by
    have h8 : dd + 1 ≤ Z := by
      have := Nat.le_mul_of_pos_left (dd + 1) hP1
      omega
    have : ((dd + 1 : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by exact_mod_cast h8
    omega
  have s1 : ((20 + 10 * n : ℕ) : ℤ) ≤ w := by
    have : ((20 + 10 * n : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have s2 : ((20 + 10 * n + 2 * m : ℕ) : ℤ) ≤ w := by
    have : ((20 + 10 * n + 2 * m : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have s3 : ((20 + 10 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤
      w := by
    have : ((20 + 10 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤
        ((Z : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have s4 : ((20 + 10 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) +
      3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) : ℕ) : ℤ) ≤ w := by
    have : ((20 + 10 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) +
      3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by
      exact_mod_cast (by omega)
    omega
  have s5 : ((10 * n : ℕ) : ℤ) ≤ w := by push_cast at s1 ⊢; omega
  have s6 : ((2 * m : ℕ) : ℤ) ≤ w := by push_cast at s2 ⊢; omega
  have s7 : ((3 * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤ w := by
    have : ((3 * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by
      exact_mod_cast (by omega)
    omega
  have s8 : ((3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) : ℕ) : ℤ) ≤ w := by
    have : ((3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) : ℕ) : ℤ) ≤ ((Z : ℕ) : ℤ) := by
      exact_mod_cast (by omega)
    omega
  have s9 : ((3 * (m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L)) : ℕ) : ℤ) ≤ w := by
    have : ((3 * (m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L)) : ℕ) : ℤ) ≤
        ((Z : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩

set_option maxHeartbeats 2000000 in
theorem ph2_spec {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) (W : ℕ)
    (lim : Limits) (P : Program) (d : ℕ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hw2 : ((wordBase I : ℤ) ^ 2) ≤ lim.word) (hwP : (((dmax I + 1) ^ m : ℕ) : ℤ) ≤ lim.word)
    (hsp : Zf m I.n (dmax I) + 3 * I.n ≤ lim.space)
    (locB μB : ℕ → ℤ) (l2B : locB 2 = ((I.n : ℕ) : ℤ)) (l3B : locB 3 = ((W : ℕ) : ℤ))
    (l5B : locB 5 = ((18 + 4 * I.n : ℕ) : ℤ)) (h0B : μB 0 = m)
    (hJB : ∀ j : Fin I.n, μB (2 + 3 * j + 1) = I.d j) :
    Ends lim P d (statements ph2L) ⟨locB, μB⟩
      (100 * I.n + 100 * (m + Nat.clog 2 (dmax I)) + 300)
      (fun σ => σ.mem = μB ∧ σ.loc 2 = ((I.n : ℕ) : ℤ) ∧
        σ.loc 3 = ((W : ℕ) : ℤ) ∧ σ.loc 5 = ((18 + 4 * I.n : ℕ) : ℤ) ∧
        σ.loc 23 = ((Zf m I.n (dmax I) : ℕ) : ℤ)) := by
  set n := I.n with hn_def
  set dd := dmax I with hdd
  set L := Nat.clog 2 dd with hL
  set Z := Zf m n dd with hZ
  have hwb1 : 1 ≤ wordBase I := by unfold wordBase; omega
  have hsq := sq_facts (wordBase I : ℤ)
  have hwb : (wordBase I : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ wordBase I := by exact_mod_cast hwb1
    have := hsq.1 this
    omega
  have hd1 : 1 ≤ dd := by
    have j : Fin I.n := ⟨0, hn⟩
    exact le_trans (I.p_pos j) (le_trans (I.p_le_d j) (dmax_ge I j))
  have hWn : n + dd + 4 ≤ wordBase I := by
    have hW : n ≤ totalWeight I := by
      unfold totalWeight
      calc n = ∑ _j : Fin I.n, 1 := by simp [hn_def]
        _ ≤ ∑ j, I.w j := Finset.sum_le_sum fun j _ => I.w_pos j
    unfold wordBase; omega
  have hZge : 20 + 10 * n + 2 * m ≤ Z := Zf_ge m n dd
  have hspz : ((Z + 3 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have hW6 : (6 : ℤ) ≤ wordBase I := by exact_mod_cast (show 6 ≤ wordBase I by omega)
  have hWd : (dd : ℤ) ≤ wordBase I := by exact_mod_cast (show dd ≤ wordBase I by omega)
  have h100 : (20 : ℤ) ≤ lim.word := by
    have := (hsq.2 hW6).1
    omega
  have hdw : (2 * dd : ℤ) ≤ lim.word := by
    have := (hsq.2 hW6).2
    omega
  simp only [ph2L, statements_cons, statements_nil]
  -- dmax
  refine ends_setV (by simp <;> omega) (by simp only [Expr.cost]; omega) ?_
  intro LM1 hLM1
  refine ends_setV (by simp <;> omega) (by simp only [Expr.cost]; omega) ?_
  intro LM2 hLM2
  have hInvM : InvM I locB μB n ⟨LM2, μB⟩ := by
    refine ⟨0, by simp [hn_def], by omega, rfl, by simp [hLM2], ?_, ?_⟩
    · simp [hLM2, hLM1, dPre_zero]
    · intro x h7 h18; simp [hLM2, hLM1, h7, h18]
  refine ends_seqB (n * (3 + 1 + 40) + 3 + 1)
    (loopM_spec I locB μB lim P d hw hwb
      (by show 2 + 3 * n ≤ lim.space; omega) l2B
      hJB n _ hInvM) ?_
    (by simp only [Expr.cost]; omega)
  rintro ⟨locM, μM⟩ ⟨i, hr, hi, hμM, l18M, l7M, hlM⟩
  dsimp only at *
  have hiJ : i = n := by omega
  have hdP : dPre I n = dd := by rw [hn_def, hdd]; exact dPre_n I
  rw [hiJ, hdP] at l7M
  subst hμM
  have hLM : ∀ x, x ≠ 7 → x ≠ 18 → locM x = locB x := hlM
  -- m
  have e0 : Expr.val ⟨locM, μM⟩ (M (k 0)) = (m : ℤ) := by simp [h0B]
  refine ends_setV (by simp [Limits.Addr]; push_cast at hspz; omega) (by simp only [Expr.cost]; omega) ?_
  intro LS1 hLS1
  rw [e0] at hLS1
  refine ends_setV (by simp <;> omega) (by simp only [Expr.cost]; omega) ?_
  intro LS2 hLS2
  refine ends_setV (by simp <;> omega) (by simp only [Expr.cost]; omega) ?_
  intro LS3 hLS3
  have l7S : LS3 7 = ((dd : ℕ) : ℤ) := by simp [hLS3, hLS2, hLS1, l7M]
  have hInvL : InvL dd LS3 μM L ⟨LS3, μM⟩ :=
    ⟨0, by omega, by omega, rfl, by simp [hLS3, hLS2], by simp [hLS3], fun _ _ _ => rfl⟩
  have hLle : L ≤ dd := by
    rw [hL]
    exact Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_two_pow_self))
  refine ends_seqB (L * (3 + 1 + 20) + 3 + 1)
    (loopL_spec dd LS3 μM lim P d hdw h100 l7S
      L _ hInvL) ?_ (by simp only [Expr.cost]; omega)
  rintro ⟨locL, μL⟩ ⟨q, hr, hq, hμL, l25L, l26L, hlL⟩
  dsimp only at *
  subst hμL
  obtain rfl : q = L := by omega
  -- power
  refine ends_setV (by simp <;> omega) (by simp only [Expr.cost]; omega) ?_
  intro LP1 hLP1
  refine ends_setV (by simp <;> omega) (by simp only [Expr.cost]; omega) ?_
  intro LP2 hLP2
  have l7P : LP2 7 = ((dd : ℕ) : ℤ) := by
    simp [hLP2, hLP1, hlL 7 (by omega) (by omega), l7S]
  have l24P : LP2 24 = ((m : ℕ) : ℤ) := by
    simp [hLP2, hLP1, hlL 24 (by omega) (by omega), hLS3, hLS2, hLS1]
  have hInvP : InvP dd m LP2 μL (m - 1) ⟨LP2, μL⟩ :=
    ⟨1, by omega, le_rfl, hm, rfl, by simp [hLP2, hLP1], by simp [hLP2], fun _ _ _ => rfl⟩
  have hmw : (m + 1 : ℤ) ≤ lim.word := by
    have : m + 1 ≤ wordBase I := by unfold wordBase; omega
    have : ((m + 1 : ℕ) : ℤ) ≤ wordBase I := by exact_mod_cast this
    push_cast at this; omega
  refine ends_seqB ((m - 1) * (3 + 1 + 20) + 3 + 1)
    (loopP_spec dd m hm LP2 μL lim P d hwP hmw h100 l7P l24P
      (m - 1) _ hInvP) ?_ (by simp only [Expr.cost]; omega)
  rintro ⟨locP, μP⟩ ⟨q, hr, hq1, hq, hμP, l27P, l28P, hlP⟩
  dsimp only at *
  subst hμP
  have hqm : q = m := by omega
  subst q
  have r27 : locP 27 = (((dd + 1) ^ (m - 1) : ℕ) : ℤ) := l27P
  -- the safe address Z
  have hbase : ∀ x, x ≠ 7 → x ≠ 18 → x ≠ 24 → x ≠ 25 → x ≠ 26 → x ≠ 27 → x ≠ 28 →
      locP x = locB x := by
    intro x h7 h18 h24 h25 h26 h27 h28
    rw [hlP x h27 h28, hLP2, hLP1]
    simp only [Function.update_apply, h27, h28, if_false]
    rw [hlL x h25 h26, hLS3, hLS2, hLS1]
    simp only [Function.update_apply, h24, h25, h26, if_false]
    exact hLM x h7 h18
  have r2 : locP 2 = ((n : ℕ) : ℤ) := by rw [hbase 2 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega), l2B]
  have r3 : locP 3 = ((W : ℕ) : ℤ) := by rw [hbase 3 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega), l3B]
  have r5 : locP 5 = ((18 + 4 * n : ℕ) : ℤ) := by rw [hbase 5 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega), l5B]
  have r7 : locP 7 = ((dd : ℕ) : ℤ) := by rw [hlP 7 (by omega) (by omega), l7P]
  have r24 : locP 24 = ((m : ℕ) : ℤ) := by rw [hlP 24 (by omega) (by omega), l24P]
  have r26 : locP 26 = ((L : ℕ) : ℤ) := by
    rw [hlP 26 (by omega) (by omega), hLP2, hLP1]
    simp only [Function.update_apply, show (26 : ℕ) ≠ 28 by decide,
      show (26 : ℕ) ≠ 27 by decide, if_false]
    exact l26L
  have hZw : ((Z : ℕ) : ℤ) ≤ lim.word := by push_cast at hspz ⊢; omega
  have hP1 : 1 ≤ (dd + 1) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hZu : Z = 20 + 10 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) +
      3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) +
      3 * (m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L)) := rfl
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := zb_facts m n dd L Z lim.word hm hd1 hZu hZw
  refine ends_setV ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, r27, r7, cast_add', cast_mul', abs_le]
    and_intros <;> first | trivial | omega
  intro LZ1 hLZ1
  simp only [Expr.val, Op.eval, r27, r7, cast_add', cast_mul'] at hLZ1
  have z29 : LZ1 29 = (((dd + 1) ^ (m - 1) * (dd + 1) : ℕ) : ℤ) := by simp [hLZ1]
  have z24 : LZ1 24 = ((m : ℕ) : ℤ) := by simp [hLZ1, r24]
  have z27 : LZ1 27 = (((dd + 1) ^ (m - 1) : ℕ) : ℤ) := by simp [hLZ1, r27]
  have z7 : LZ1 7 = ((dd : ℕ) : ℤ) := by simp [hLZ1, r7]
  have z26 : LZ1 26 = ((L : ℕ) : ℤ) := by simp [hLZ1, r26]
  have z2 : LZ1 2 = ((n : ℕ) : ℤ) := by simp [hLZ1, r2]
  refine ends_setV ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, z24, z27, z7, z26, cast_add', cast_mul', abs_le]
    and_intros <;> first | trivial | omega
  intro LZ2 hLZ2
  simp only [Expr.val, Op.eval, z24, z27, z7, z26, cast_add', cast_mul'] at hLZ2
  have y30 : LZ2 30 = ((m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L) : ℕ) : ℤ) := by
    simp [hLZ2]
  have y29 : LZ2 29 = (((dd + 1) ^ (m - 1) * (dd + 1) : ℕ) : ℤ) := by simp [hLZ2, z29]
  have y24 : LZ2 24 = ((m : ℕ) : ℤ) := by simp [hLZ2, z24]
  have y2 : LZ2 2 = ((n : ℕ) : ℤ) := by simp [hLZ2, z2]
  refine ends_setV ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, y24, y29, cast_add', cast_mul', abs_le]
    and_intros <;> first | trivial | omega
  intro LZ3 hLZ3
  simp only [Expr.val, Op.eval, y24, y29, cast_add', cast_mul'] at hLZ3
  have x30 : LZ3 30 = ((m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + L) : ℕ) : ℤ) := by
    simp [hLZ3, y30]
  have x31 : LZ3 31 = ((m * ((dd + 1) ^ (m - 1) * (dd + 1)) : ℕ) : ℤ) := by simp [hLZ3]
  have x29 : LZ3 29 = (((dd + 1) ^ (m - 1) * (dd + 1) : ℕ) : ℤ) := by simp [hLZ3, y29]
  have x24 : LZ3 24 = ((m : ℕ) : ℤ) := by simp [hLZ3, y24]
  have x2 : LZ3 2 = ((n : ℕ) : ℤ) := by simp [hLZ3, y2]
  refine ends_setV ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, x2, x24, x29, x30, x31, cast_add', cast_mul',
      abs_le]
    rw [← hZu]
    and_intros <;> first | trivial | omega
  intro LZ4 hLZ4
  simp only [Expr.val, Op.eval, x2, x24, x29, x30, x31, cast_add', cast_mul'] at hLZ4
  rw [← hZu] at hLZ4
  have hLZ : ∀ x, x ≠ 23 → x ≠ 29 → x ≠ 30 → x ≠ 31 → LZ4 x = locP x := by
    intro x h23 h29 h30 h31
    rw [hLZ4, hLZ3, hLZ2, hLZ1]
    simp only [Function.update_apply, h23, h29, h30, h31, if_false]
  refine ends_skip ⟨rfl, ?_, ?_, ?_, by simp [hLZ4]⟩
  · show LZ4 2 = _; rw [hLZ 2 (by omega) (by omega) (by omega) (by omega), r2]
  · show LZ4 3 = _; rw [hLZ 3 (by omega) (by omega) (by omega) (by omega), r3]
  · show LZ4 5 = _; rw [hLZ 5 (by omega) (by omega) (by omega) (by omega), r5]

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_SPh2

section -- Solutions.WIP_LM11R_SLoops2
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-! ## copy the permutation to `Z` -/

def InvCp (Z P0 n : ℕ) (loc0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = n - i ∧ i ≤ n ∧ σ.loc 18 = ((i : ℕ) : ℤ) ∧ (∀ x, x ≠ 18 → σ.loc x = loc0 x) ∧
    (∀ a, (a < Z ∨ Z + i ≤ a) → σ.mem a = μ0 a) ∧
    (∀ j, j < i → σ.mem (Z + j) = μ0 (P0 + j))

theorem loopCopy_spec (Z P0 n : ℕ) (loc0 μ0 : ℕ → ℤ) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsp : Z + n ≤ lim.space) (hPZ : P0 + n ≤ Z)
    (l2 : loc0 2 = ((n : ℕ) : ℤ)) (l5 : loc0 5 = ((P0 : ℕ) : ℤ))
    (l23 : loc0 23 = ((Z : ℕ) : ℤ)) :
    ∀ r σ, InvCp Z P0 n loc0 μ0 r σ → Ends lim P d (.while (v 18 <' v 2) loopCopy)
      σ (r * (3 + 1 + 20) + 3 + 1) (InvCp Z P0 n loc0 μ0 0) := by
  apply ends_while (InvCp Z P0 n loc0 μ0) 20
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, l18, hl, hfr, hcp⟩
  dsimp only at *
  have L2 : loc 2 = n := by rw [hl 2 (by omega), l2]
  have L5 : loc 5 = P0 := by rw [hl 5 (by omega), l5]
  have L23 : loc 23 = Z := by rw [hl 23 (by omega), l23]
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, L2] at hc
    have hi' : i < n := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hspz : ((Z + n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
    simp only [loopCopy, statements_cons, statements_nil, increment]
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, L23, l18, cast_add', abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.Safe, Expr.val, Op.eval, L5, l18, cast_add', toNat_cast', Limits.Addr,
        abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.val, Op.eval, L23, l18, cast_add', Limits.Addr]
      push_cast at hspz ⊢
      omega
    intro μ1 hμ1
    simp only [Expr.val, Op.eval, L23, L5, l18, cast_add', toNat_cast'] at hμ1
    refine ends_setB ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, l18, abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    refine ends_skip ⟨i + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp [l18]
    · intro x hx
      simp only [Function.update_apply, hx, if_false]
      exact hl x hx
    · intro a ha
      simp (disch := omega) only [hμ1, Function.update_of_ne]
      exact hfr a (by omega)
    · intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [hμ1, Function.update_self]
        exact hfr _ (Or.inl (by omega))
      · simp (disch := omega) only [hμ1, Function.update_of_ne]
        exact hcp j (by omega)
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, L2] at hc
    have : i = n := by omega
    subst this
    exact ⟨i, by omega, hi, l18, hl, hfr, hcp⟩

/-! ## re-index the output schedule -/

def InvD (Z n out : ℕ) (f : ℕ → ℕ) (loc0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = n - i ∧ i ≤ n ∧ σ.loc 18 = ((i : ℕ) : ℤ) ∧
    (∀ x, x ≠ 18 → x ≠ 19 → σ.loc x = loc0 x) ∧
    (∀ a, a < Z + n → σ.mem a = μ0 a) ∧
    (∀ j, j < i → σ.mem (Z + n + 2 * f j) = μ0 (out + 2 * j) ∧
      σ.mem (Z + n + 2 * f j + 1) = μ0 (out + 2 * j + 1))

theorem loopD_spec (Z n out : ℕ) (f : ℕ → ℕ) (loc0 μ0 : ℕ → ℤ) (lim : Limits) (P : Program)
    (d : ℕ) (hw : (lim.space : ℤ) ≤ lim.word) (hsp : Z + 3 * n ≤ lim.space)
    (hout : out + 2 * n ≤ Z)
    (hf : ∀ j, j < n → μ0 (Z + j) = ((f j : ℕ) : ℤ)) (hfn : ∀ j, j < n → f j < n)
    (hinj : ∀ j j', j < n → j' < n → f j = f j' → j = j')
    (l2 : loc0 2 = ((n : ℕ) : ℤ)) (l22 : loc0 22 = ((out : ℕ) : ℤ))
    (l23 : loc0 23 = ((Z : ℕ) : ℤ)) :
    ∀ r σ, InvD Z n out f loc0 μ0 r σ → Ends lim P d (.while (v 18 <' v 2) loopD)
      σ (r * (3 + 1 + 60) + 3 + 1) (InvD Z n out f loc0 μ0 0) := by
  apply ends_while (InvD Z n out f loc0 μ0) 60
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, l18, hl, hlo, hcp⟩
  dsimp only at *
  have L2 : loc 2 = n := by rw [hl 2 (by omega) (by omega), l2]
  have L22 : loc 22 = out := by rw [hl 22 (by omega) (by omega), l22]
  have L23 : loc 23 = Z := by rw [hl 23 (by omega) (by omega), l23]
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, L2] at hc
    have hi' : i < n := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hspz : ((Z + 3 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
    have hfi := hfn i hi'
    have hZi : μ (Z + i) = f i := by rw [hlo _ (by omega)]; exact hf i hi'
    simp only [loopD, statements_cons, statements_nil, increment]
    refine ends_setV ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, L23, l18, cast_add', toNat_cast', Limits.Addr,
        abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    intro loc1 hloc1
    simp only [Expr.val, Op.eval, L23, l18, cast_add', toNat_cast', hZi] at hloc1
    have m19 : loc1 19 = ((f i : ℕ) : ℤ) := by simp [hloc1]
    have m18 : loc1 18 = ((i : ℕ) : ℤ) := by simp [hloc1, l18]
    have m2 : loc1 2 = ((n : ℕ) : ℤ) := by simp [hloc1, L2]
    have m22 : loc1 22 = ((out : ℕ) : ℤ) := by simp [hloc1, L22]
    have m23 : loc1 23 = ((Z : ℕ) : ℤ) := by simp [hloc1, L23]
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m2, m19, m23, cast_add', cast_mul', abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.Safe, Expr.val, Op.eval, m22, m18, cast_add', cast_mul', toNat_cast',
        Limits.Addr, abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.val, Op.eval, m2, m19, m23, cast_add', cast_mul', Limits.Addr]
      push_cast at hspz ⊢
      omega
    intro μ1 hμ1
    simp only [Expr.val, Op.eval, m2, m19, m23, m22, m18, cast_add', cast_mul', toNat_cast']
      at hμ1
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m2, m19, m23, cast_add', cast_mul', abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.Safe, Expr.val, Op.eval, m22, m18, cast_add', cast_mul', toNat_cast',
        Limits.Addr, abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    · simp only [Expr.val, Op.eval, m2, m19, m23, cast_add', cast_mul', Limits.Addr]
      push_cast at hspz ⊢
      omega
    intro μ2 hμ2
    simp (disch := omega) only [Expr.val, Op.eval, m2, m19, m23, m22, m18, cast_add', cast_mul',
      toNat_cast', hμ1, Function.update_of_ne] at hμ2
    refine ends_setB ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m18, abs_le]
      push_cast at hspz hw ⊢
      and_intros <;> first | trivial | omega
    refine ends_skip ⟨i + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp [m18]
    · intro x h18 h19
      simp only [Function.update_apply, h18, if_false]
      rw [hloc1]; simp only [Function.update_apply, h19, if_false]
      exact hl x h18 h19
    · intro a ha
      simp (disch := omega) only [hμ2, hμ1, Function.update_of_ne]
      exact hlo a ha
    · intro j hj
      by_cases hji : j = i
      · subst hji
        simp (disch := omega) only [hμ2, hμ1, Function.update_of_ne, Function.update_self]
        exact ⟨hlo _ (by omega), hlo _ (by omega)⟩
      · have hne : f j ≠ f i := fun h => hji (hinj j i (by omega) hi' h)
        simp (disch := omega) only [hμ2, hμ1, Function.update_of_ne]
        exact hcp j (by omega)
  · intro hc
    simp only [Cond.Holds, Expr.val, l18, L2] at hc
    have : i = n := by omega
    exact ⟨i, by omega, hi, l18, hl, hlo, hcp⟩

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_SLoops2

section -- Solutions.WIP_LM11R_SPh3
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

set_option maxHeartbeats 2000000 in
theorem ph3_spec {m : ℕ} (I : Instance m) (W Z : ℕ) (f : ℕ → ℕ)
    (lim : Limits) (P : Program) (d : ℕ) (hw : (lim.space : ℤ) ≤ lim.word)
    (hsp : Z + 3 * I.n ≤ lim.space) (hZ : 20 + 10 * I.n ≤ Z)
    (loc μ : ℕ → ℤ) (l2 : loc 2 = ((I.n : ℕ) : ℤ)) (l3 : loc 3 = ((W : ℕ) : ℤ))
    (l5 : loc 5 = ((18 + 4 * I.n : ℕ) : ℤ)) (l23 : loc 23 = ((Z : ℕ) : ℤ))
    (h0 : μ 0 = m) (h1 : μ 1 = I.n)
    (hp : ∀ j : Fin I.n, μ (2 + 3 * j) = I.p j)
    (hd : ∀ j : Fin I.n, μ (2 + 3 * j + 1) = I.d j)
    (hw' : ∀ j : Fin I.n, μ (2 + 3 * j + 2) = I.w j)
    (hpm : ∀ j, j < I.n → μ (18 + 4 * I.n + j) = ((f j : ℕ) : ℤ))
    (hhi : ∀ a, 18 + 9 * I.n ≤ a → μ a = 0) :
    Ends lim P d (statements ph3L) ⟨loc, μ⟩ (200 * I.n + 500)
      (fun σ => σ.loc 2 = ((I.n : ℕ) : ℤ) ∧ σ.loc 23 = ((Z : ℕ) : ℤ) ∧
        (∀ a, a < Z → σ.mem a = memOf (encode I) a) ∧
        (∀ j, j < I.n → σ.mem (Z + j) = ((f j : ℕ) : ℤ))) := by
  have hspz : ((Z + 3 * I.n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  simp only [ph3L, statements_cons, statements_nil]
  refine ends_setV (by simp; omega) (by simp) ?_
  intro LC0 hLC0
  have hInvCp : InvCp Z (18 + 4 * I.n) I.n LC0 μ I.n ⟨LC0, μ⟩ :=
    ⟨0, by omega, by omega, by simp [hLC0], fun _ _ => rfl, fun _ _ => rfl,
      fun j hj => by omega⟩
  refine ends_seqB (I.n * (3 + 1 + 20) + 3 + 1)
    (loopCopy_spec Z (18 + 4 * I.n) I.n LC0 μ lim P d hw (by omega) (by omega)
      (by simp [hLC0, l2]) (by simp [hLC0, l5]) (by simp [hLC0, l23]) I.n _ hInvCp) ?_
    (by simp only [Expr.cost]; omega)
  rintro ⟨locCp, μCp⟩ ⟨i, hr, hi, l18Cp, hlCp, hfrCp, hcpCp⟩
  dsimp only at hr hi l18Cp hlCp hfrCp hcpCp
  have hin : i = I.n := by omega
  have v2 : locCp 2 = ((I.n : ℕ) : ℤ) := by rw [hlCp 2 (by omega)]; simp [hLC0, l2]
  have v3 : locCp 3 = ((W : ℕ) : ℤ) := by rw [hlCp 3 (by omega)]; simp [hLC0, l3]
  have v23 : locCp 23 = ((Z : ℕ) : ℤ) := by rw [hlCp 23 (by omega)]; simp [hLC0, l23]
  refine ends_setV (by simp [v2, abs_le]; omega) (by simp; omega) ?_
  intro LCa hLCa
  refine ends_setV (by simp [hLCa, v2, abs_le]; omega) (by simp; omega) ?_
  intro LCb hLCb
  have hInvC : InvC I.n W μCp LCb (16 + 6 * I.n) ⟨LCb, μCp⟩ := by
    refine ⟨2 + 3 * I.n, by omega, le_rfl, by omega, ?_, ?_, ?_, fun _ _ => rfl, ?_,
      fun _ _ => rfl, fun _ _ => rfl⟩
    · simp only [hLCb, hLCa, Function.update_apply, Expr.val, Op.eval, v2]
      simp only [show (18 : ℕ) ≠ 20 by decide, if_false, if_true]
      push_cast; ring
    · simp only [hLCb, Function.update_apply, Expr.val, Op.eval, hLCa, v2]
      simp only [show (20 : ℕ) ≠ 18 by decide, if_false, if_true]
      push_cast; ring
    · simp only [hLCb, hLCa, Function.update_apply, v3]
      simp only [show (3 : ℕ) ≠ 20 by decide, show (3 : ℕ) ≠ 18 by decide, if_false]
    · intro a h1 h2; omega
  refine ends_seqB ((16 + 6 * I.n) * (3 + 1 + 20) + 3 + 1)
    (loopC_spec I.n W μCp LCb lim P d hw (by omega) _ _ hInvC) ?_
    (by simp only [Expr.cost]; omega)
  rintro ⟨locC, ν⟩ ⟨a0, hr', -, -, -, -, -, hlo, hmid, hhiC, hflC⟩
  dsimp only at hlo hmid hhiC hflC
  refine ends_skip ⟨?_, ?_, ?_, ?_⟩
  · show locC 2 = _
    rw [hflC 2 (by omega)]; simp [hLCb, hLCa, v2]
  · show locC 23 = _
    rw [hflC 23 (by omega)]; simp [hLCb, hLCa, v23]
  · intro a ha
    show ν a = _
    have hHJ : header I = 2 + 3 * I.n := rfl
    rcases Nat.lt_or_ge a (2 + 3 * I.n) with h1' | h1'
    · rw [hlo a h1', hfrCp a (Or.inl (by omega))]
      exact mem_lt_encode I μ h0 h1 hp hd hw' a (by omega)
    · rcases Nat.lt_or_ge a (18 + 9 * I.n) with h2 | h2
      · rw [hmid a h1' (by omega), memOf_encode_high I a (by omega)]
      · rw [hhiC a h2, hfrCp a (Or.inl ha), hhi a (by omega), memOf_encode_high I a (by omega)]
  · intro j hj
    show ν _ = _
    rw [hhiC _ (by omega), hcpCp j (by omega), hpm j hj]

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_SPh3

section -- Solutions.WIP_LM11R_Base
set_option autoImplicit false


namespace LawlerCompress.LM11E
open LawlerCompress.TardyJobs

lemma takeWhile_ne_append {α : Type*} [DecidableEq α] {j : α} :
    ∀ {l : List α}, j ∈ l → ∀ L : List α,
      (l ++ L).takeWhile (· ≠ j) = l.takeWhile (· ≠ j)
  | [], h, _ => by simp at h
  | a :: l, h, L => by
    by_cases ha : a = j
    · subst ha
      rw [List.cons_append, List.takeWhile_cons_of_neg (by simp),
        List.takeWhile_cons_of_neg (by simp)]
    · have hl : j ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using ha),
        List.takeWhile_cons_of_pos (by simpa using ha), takeWhile_ne_append hl L]

lemma takeWhile_ne_new {α : Type*} [DecidableEq α] {j : α} :
    ∀ {l : List α}, j ∉ l → ∀ L : List α, (l ++ j :: L).takeWhile (· ≠ j) = l
  | [], _, L => by rw [List.nil_append, List.takeWhile_cons_of_neg (by simp)]
  | a :: l, h, L => by
    have ha : a ≠ j := fun e => h (e ▸ List.mem_cons_self)
    have hl : j ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using ha),
      takeWhile_ne_new hl L]

variable {m : ℕ} {I : Instance m}

lemma completion_append (τ : JobLists I) (L : Fin m → List (Fin I.n)) (j : Fin I.n)
    (hL : ∀ r, j ∉ L r) :
    completion I (fun r => τ r ++ L r) j = completion I τ j := by
  unfold completion
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hj : j ∈ τ r
  · rw [if_pos (List.mem_append_left _ hj), if_pos hj, takeWhile_ne_append hj]
  · rw [if_neg hj, if_neg]
    simp [hj, hL r]

lemma completion_new (τ : JobLists I) (r0 : Fin m) (k : Fin I.n) (hk : ∀ r, k ∉ τ r) :
    completion I (fun r => τ r ++ (if r = r0 then [k] else [])) k =
      ((τ r0).map I.p).sum + I.p k := by
  unfold completion
  rw [Finset.sum_eq_single r0]
  · simp only [if_true]
    rw [if_pos (List.mem_append_right _ (List.mem_singleton_self k)), takeWhile_ne_new (hk r0)]
  · intro r _ hr
    simp [hr, hk r]
  · simp

/-- The invariant realised by a finite table entry. -/
def Realises (I : Instance m) (k : ℕ) (x : Fin m → ℕ) (w : ℕ) (τ : JobLists I) : Prop :=
  (∀ r, ((τ r).map I.p).sum = x r) ∧
  (∀ j, ∑ r, (τ r).count j = if (∃ r, j ∈ τ r) then 1 else 0) ∧
  (∀ r, ∀ j ∈ τ r, j.val < k) ∧
  (∀ j, (∃ r, j ∈ τ r) → completion I τ j ≤ I.d j) ∧
  w = ∑ j, if (∃ r, j ∈ τ r) then I.w j else 0

lemma le_d_of_cbar {j : Fin I.n} {t : ℕ} (h : t ∈ cbar I j) : t ≤ I.d j := by
  unfold cbar at h; rw [Finset.mem_filter] at h
  obtain ⟨-, h⟩ := h
  unfold tbar at h; rw [Finset.mem_filter] at h
  unfold eligible at h; rw [Finset.mem_filter] at h
  exact h.1.2.2

lemma realise_step (k : ℕ) (x : Fin m → ℕ) (w : ℕ) (τ : JobLists I)
    (hR : Realises I k x w τ) (j : Fin I.n) (hjk : j.val = k) (r0 : Fin m)
    (hcb : x r0 + I.p j ∈ cbar I j) :
    Realises I (k + 1) (Function.update x r0 (x r0 + I.p j)) (w + I.w j)
      (fun r => τ r ++ (if r = r0 then [j] else [])) := by
  obtain ⟨hload, hcount, hidx, hon, hw⟩ := hR
  have hjnot : ∀ r, j ∉ τ r := fun r h => by have := hidx r j h; omega
  have hmem : ∀ i, (∃ r, i ∈ τ r ++ (if r = r0 then [j] else [])) ↔ (∃ r, i ∈ τ r) ∨ i = j := by
    intro i
    constructor
    · rintro ⟨r, hr⟩
      rcases List.mem_append.1 hr with h | h
      · exact Or.inl ⟨r, h⟩
      · split_ifs at h <;> simp_all
    · rintro (⟨r, h⟩ | rfl)
      · exact ⟨r, List.mem_append_left _ h⟩
      · exact ⟨r0, by simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    by_cases hr : r = r0
    · subst hr; simp [hload]
    · simp [hr, hload]
  · intro i
    rw [if_congr (hmem i) rfl rfl]
    simp only [List.count_append]
    rw [Finset.sum_add_distrib, hcount i, Finset.sum_eq_single r0 (by
      intro r _ hr; simp [hr]) (by simp)]
    by_cases hij : i = j
    · subst hij
      have : ¬ ∃ r, i ∈ τ r := fun ⟨r, h⟩ => hjnot r h
      simp [this]
    · have : List.count i [j] = 0 := by simp [List.count_cons, Ne.symm hij]
      simp [hij, this]
  · intro r i hi
    rcases List.mem_append.1 hi with h | h
    · have := hidx r i h; omega
    · split_ifs at h <;> simp_all
  · intro i hi
    rcases (hmem i).1 hi with ⟨r, h⟩ | rfl
    · have hL : ∀ r, i ∉ (if r = r0 then [j] else []) := by
        intro r' h'
        split_ifs at h' <;> simp at h'
        exact hjnot r (h' ▸ h)
      rw [completion_append τ _ i hL]
      exact hon i ⟨r, h⟩
    · rw [completion_new τ r0 i hjnot, hload]
      exact le_d_of_cbar hcb
  · rw [hw, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have h1 : ¬ ∃ r, j ∈ τ r := fun ⟨r, h⟩ => hjnot r h
    rw [if_neg h1, if_pos ((hmem j).2 (Or.inr rfl))]
    rw [add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [if_congr (hmem i) rfl rfl]
    simp [hij]

lemma realise (hm : 1 ≤ m) : ∀ (k : ℕ) (x : Fin m → ℕ) (w : ℕ),
    algTable I k x = (w : WithBot ℕ) → ∃ τ : JobLists I, Realises I k x w τ
  | 0, x, w, h => by
    simp only [algTable] at h
    split_ifs at h with hx
    · subst hx
      have hw : w = 0 := by exact_mod_cast h.symm
      subst hw
      refine ⟨fun _ => [], ?_, ?_, ?_, ?_, ?_⟩ <;> simp
    · simp at h
  | k + 1, x, w, h => by
    simp only [algTable] at h
    split_ifs at h with hx
    · split at h
      · obtain ⟨τ, hR⟩ := realise hm k x w h
        exact ⟨τ, hR.1, hR.2.1, fun r j hj => by have := hR.2.2.1 r j hj; omega, hR.2.2.2⟩
      · rename_i j hjk
        have hjv : j.val = k := by
          have h1 := List.getElem?_eq_some_iff.1 hjk
          obtain ⟨hlt, heq⟩ := h1
          rw [← heq]; simp
        rcases max_choice (algTable I k x) (Finset.univ.sup fun r : Fin m =>
            if I.p j ≤ x r ∧ x r ∈ cbar I j then
              algTable I k (Function.update x r (x r - I.p j)) + (I.w j : WithBot ℕ)
            else ⊥) with hmax | hmax
        · rw [hmax] at h
          obtain ⟨τ, hR⟩ := realise hm k x w h
          exact ⟨τ, hR.1, hR.2.1, fun r j hj => by have := hR.2.2.1 r j hj; omega, hR.2.2.2⟩
        · rw [hmax] at h
          have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          obtain ⟨r0, -, hr0⟩ := Finset.exists_mem_eq_sup _ hne (fun r : Fin m =>
            if I.p j ≤ x r ∧ x r ∈ cbar I j then
              algTable I k (Function.update x r (x r - I.p j)) + (I.w j : WithBot ℕ)
            else ⊥)
          rw [hr0] at h
          split_ifs at h with hc
          · generalize hv : algTable I k (Function.update x r0 (x r0 - I.p j)) = v at h
            cases v with
            | bot => simp at h
            | coe w' =>
              have hw : w = w' + I.w j := by
                have : ((w' + I.w j : ℕ) : WithBot ℕ) = (w : WithBot ℕ) := by
                  rw [← h]; push_cast; rfl
                exact_mod_cast this.symm
              obtain ⟨τ, hR⟩ := realise hm k _ w' hv
              have hcb : (Function.update x r0 (x r0 - I.p j)) r0 + I.p j ∈ cbar I j := by
                simp only [Function.update_self]
                rw [Nat.sub_add_cancel hc.1]; exact hc.2
              have := realise_step k _ w' τ hR j hjv r0 hcb
              have hx' : Function.update (Function.update x r0 (x r0 - I.p j)) r0
                  ((Function.update x r0 (x r0 - I.p j)) r0 + I.p j) = x := by
                funext r
                by_cases hr : r = r0
                · subst hr; simp [Nat.sub_add_cancel hc.1]
                · simp [hr]
              rw [hx', ← hw] at this
              exact ⟨_, this⟩
          · simp at h
    · simp at h

theorem exists_schedule (hm : 1 ≤ m) (I : Instance m) :
    ∃ τ : JobLists I, Schedule I τ ∧ algValue I ≤ onTimeWeight I τ := by
  have hne : (loads I).Nonempty := ⟨0, zero_mem_loads I⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup _ hne (algTable I I.n)
  have h : algTable I I.n x = (algValue I : WithBot ℕ) := by
    rw [← hx]; exact algMaximum_eq_value I
  obtain ⟨τ, -, hcount, -, hon, hw⟩ := realise hm I.n x _ h
  let rest : List (Fin I.n) := (List.finRange I.n).filter (fun j => ¬ ∃ r, j ∈ τ r)
  let r0 : Fin m := ⟨0, hm⟩
  let L : Fin m → List (Fin I.n) := fun r => if r = r0 then rest else []
  refine ⟨fun r => τ r ++ L r, ?_, ?_⟩
  · intro j
    simp only [List.count_append]
    rw [Finset.sum_add_distrib, hcount j, Finset.sum_eq_single r0 (by
      intro r _ hr; simp [L, hr]) (by simp)]
    by_cases hj : ∃ r, j ∈ τ r
    · have : List.count j rest = 0 := List.count_eq_zero.2 (by simp [rest, hj])
      simp [L, hj, this]
    · have : List.count j rest = 1 :=
        List.count_eq_one_of_mem ((List.nodup_finRange _).filter _)
          (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true hj⟩)
      simp [L, hj, this]
  · rw [hw]
    unfold onTimeWeight
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      have hL : ∀ r, j ∉ L r := by
        intro r hr
        simp only [L] at hr
        split_ifs at hr
        · exact (decide_eq_true_iff.1 (List.mem_filter.1 hr).2) h1
        · simp at hr
      rw [completion_append τ L j hL]
      exact hon j h1
    · exact Nat.zero_le _
    · exact le_rfl

end LawlerCompress.LM11E


namespace LawlerCompress.LM11B
open LawlerCompress.TardyJobs

/-! ## Relabelling invariance -/

section Relabel
variable {m : ℕ} {I J : Instance m} (e : Fin J.n ≃ Fin I.n)

/-- Push a schedule of `J` to `I` along `e`. -/
def push (τ : JobLists J) : JobLists I := fun r => (τ r).map e

variable (hr : ∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j))
include hr

lemma schedule_push (τ : JobLists J) (h : Schedule J τ) : Schedule I (push e τ) := by
  intro i
  have key : ∀ l : List (Fin J.n), (l.map e).count i = l.count (e.symm i) := fun l => by
    conv_lhs => rw [← e.apply_symm_apply i]
    exact List.count_map_of_injective _ _ e.injective _
  simp only [push, key]
  exact h (e.symm i)

lemma completion_push (τ : JobLists J) (j : Fin J.n) :
    completion I (push e τ) (e j) = completion J τ j := by
  unfold completion push
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmem : (e j ∈ (τ r).map e) ↔ j ∈ τ r := by
    simp [List.mem_map, e.injective.eq_iff]
  by_cases hj : j ∈ τ r
  · rw [if_pos (hmem.2 hj), if_pos hj, List.takeWhile_map, List.map_map, (hr j).1]
    have hp : (fun x => decide (x ≠ e j)) ∘ e = fun x => decide (x ≠ j) := by
      funext x; simp [e.injective.eq_iff]
    have hq : I.p ∘ e = J.p := by funext x; simp [(hr x).1]
    rw [hp, hq]
  · rw [if_neg (fun h => hj (hmem.1 h)), if_neg hj]

lemma lateWeight_push (τ : JobLists J) : lateWeight I (push e τ) = lateWeight J τ := by
  unfold lateWeight
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [completion_push e hr, (hr j).2.1, (hr j).2.2]

lemma totalWeight_eq : totalWeight I = totalWeight J := by
  unfold totalWeight
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun j _ => ((hr j).2.2).symm

end Relabel

lemma relabel_symm {m : ℕ} {I J : Instance m} (e : Fin J.n ≃ Fin I.n)
    (hr : ∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j)) :
    ∀ i, I.p i = J.p (e.symm i) ∧ I.d i = J.d (e.symm i) ∧ I.w i = J.w (e.symm i) := by
  intro i
  have := hr (e.symm i)
  simp only [Equiv.apply_symm_apply] at this
  exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩

lemma onTime_add_late {m : ℕ} (I : Instance m) (τ : JobLists I) :
    onTimeWeight I τ + lateWeight I τ = totalWeight I := by
  unfold onTimeWeight lateWeight totalWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : completion I τ j ≤ I.d j
  · rw [if_pos h, if_neg (not_lt.2 h)]; simp
  · rw [if_neg h, if_pos (not_le.1 h)]; simp

/-- Lower bound on every schedule of `I`, transported from `lemma_3_3` on `J`. -/
lemma lower_bound {m : ℕ} (hm : 1 ≤ m) {I J : Instance m} (hJ : EDD J)
    (hn : 1 ≤ I.n) (e : Fin J.n ≃ Fin I.n)
    (hr : ∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j))
    (τ : JobLists I) (hτ : Schedule I τ) :
    totalWeight I ≤ algValue J + lateWeight I τ := by
  have hJn : 1 ≤ J.n := by
    have := Fintype.card_congr e; simp at this; omega
  have hs := schedule_push e.symm (relabel_symm e hr) τ hτ
  have h1 := lemma_3_3 hm J hJn hJ _ hs
  rw [lateWeight_push e.symm (relabel_symm e hr)] at h1
  rw [totalWeight_eq e hr]
  exact h1

lemma isOptSchedule_of {m : ℕ} (hm : 1 ≤ m) {I J : Instance m} (hJ : EDD J)
    (hn : 1 ≤ I.n) (e : Fin J.n ≃ Fin I.n)
    (hr : ∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j))
    (τ : JobLists I) (hτ : Schedule I τ) (hv : algValue J ≤ onTimeWeight I τ) :
    IsOptSchedule I τ ∧ lateWeight I τ = totalWeight I - algValue J := by
  have h0 := lower_bound hm hJ hn e hr τ hτ
  have h1 := onTime_add_late I τ
  refine ⟨⟨hτ, fun τ' hτ' => ?_⟩, by omega⟩
  have := lower_bound hm hJ hn e hr τ' hτ'
  omega

/-! ## Monotonicity of runs in the limits -/

namespace Mono
open Light

structure LimLe (l l' : Limits) : Prop where
  word : l.word ≤ l'.word
  space : l.space ≤ l'.space
  depth : l.depth ≤ l'.depth

variable {l l' : Limits} (h : LimLe l l')
include h

lemma expr_safe {σ : State} : ∀ {e : Expr}, e.Safe l σ → e.Safe l' σ
  | .const _, hs => le_trans hs h.word
  | .var _, _ => trivial
  | .op _ a b, hs => ⟨expr_safe hs.1, expr_safe hs.2.1, le_trans hs.2.2 h.word⟩
  | .load a, hs => ⟨expr_safe hs.1, hs.2.1, lt_of_lt_of_le hs.2.2 (by exact_mod_cast h.space)⟩

lemma cond_safe {σ : State} : ∀ {c : Cond}, c.Safe l σ → c.Safe l' σ
  | .lt _ _, hs => ⟨expr_safe h hs.1, expr_safe h hs.2⟩
  | .eq _ _, hs => ⟨expr_safe h hs.1, expr_safe h hs.2⟩

lemma addr {a : ℤ} (ha : l.Addr a) : l'.Addr a :=
  ⟨ha.1, lt_of_lt_of_le ha.2 (by exact_mod_cast h.space)⟩

lemma exec {P : Program} {d : ℕ} {s : Stmt} {σ σ' : State} {c : ℕ}
    (hx : Exec l P d s σ σ' c) : Exec l' P d s σ σ' c := by
  induction hx with
  | skip => exact .skip
  | set hs => exact .set (expr_safe h hs)
  | store ha he hA => exact .store (expr_safe h ha) (expr_safe h he) (addr h hA)
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | iteTrue hc hh _ ih => exact .iteTrue (cond_safe h hc) hh ih
  | iteFalse hc hh _ ih => exact .iteFalse (cond_safe h hc) hh ih
  | whileFalse hc hh => exact .whileFalse (cond_safe h hc) hh
  | whileTrue hc hh _ _ ih1 ih2 => exact .whileTrue (cond_safe h hc) hh ih1 ih2
  | call ha hp hd _ ih =>
    exact .call (fun e he => expr_safe h (ha e he)) hp (lt_of_lt_of_le hd h.depth) ih

lemma ends {P : Program} {d : ℕ} {s : Stmt} {σ : State} {T T' : ℕ} {Q : State → Prop}
    (hE : Ends l P d s σ T Q) (hT : T ≤ T') : Ends l' P d s σ T' Q := by
  obtain ⟨σ', c, hx, hc, hq⟩ := hE
  exact ⟨σ', c, exec h hx, le_trans hc hT, hq⟩

end Mono

/-! ## Resource bookkeeping -/

lemma one_le_wordBase {m : ℕ} (I : Instance m) : 1 ≤ wordBase I := by
  unfold wordBase; omega

lemma limits_le {m : ℕ} (I : Instance m) {c c' S D D' : ℕ} (hc : c ≤ c') (hD : D ≤ D') :
    Mono.LimLe (limits I c S D) (limits I c' S D') := by
  refine ⟨?_, le_rfl, hD⟩
  show ((wordBase I : ℤ)) ^ c ≤ (wordBase I : ℤ) ^ c'
  exact pow_le_pow_right₀ (by exact_mod_cast one_le_wordBase I) hc

lemma timeBound_mono {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) {C C' : ℕ} (h : C ≤ C') :
    timeBound I C ≤ timeBound I C' := by
  unfold timeBound
  apply Nat.floor_le_floor
  have h1 : (1 : ℝ) ≤ sizeTerm I := by
    unfold sizeTerm; exact_mod_cast (by omega : 1 ≤ I.n + dmax I ^ (m + 1))
  have h2 : 0 ≤ 1 + Real.log (sizeTerm I) := by
    have := Real.log_nonneg h1; linarith
  have h3 : (C : ℝ) ≤ C' := by exact_mod_cast h
  have : (0 : ℝ) ≤ (sizeTerm I : ℝ) * (1 + Real.log (sizeTerm I)) := by positivity
  nlinarith

lemma baseSpace_mono {m : ℕ} (I : Instance m) {C C' : ℕ} (h : C ≤ C') :
    baseSpace I C ≤ baseSpace I C' := by
  unfold baseSpace; exact Nat.mul_le_mul_right _ h

lemma scheduleSpace_mono {m : ℕ} (I : Instance m) {C C' : ℕ} (h : C ≤ C') :
    scheduleSpace I C ≤ scheduleSpace I C' := by
  unfold scheduleSpace
  have h1 : (baseSpace I C : ℝ) ≤ baseSpace I C' := by exact_mod_cast baseSpace_mono I h
  have h3 : (C : ℝ) ≤ C' := by exact_mod_cast h
  have h4 : 0 ≤ 1 + Real.log (dmax I) := by
    rcases Nat.eq_zero_or_pos (dmax I) with h0 | h0
    · simp [h0]
    · have := Real.log_nonneg (show (1 : ℝ) ≤ dmax I by exact_mod_cast h0); linarith
  have : (0 : ℝ) ≤ (dmax I : ℝ) ^ (m + 1) * (1 + Real.log (dmax I)) := by positivity
  nlinarith

end LawlerCompress.LM11B

namespace LawlerCompress.LM11B
open LawlerCompress.TardyJobs

theorem clog_le_log (n : ℕ) (hn : 1 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 1 + 2 * Real.log n := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hk := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h1
    have : ((2 : ℝ) ^ (Nat.clog 2 n).pred) < n := by exact_mod_cast hk
    have h2 := Real.log_lt_log (by positivity) this
    rw [Real.log_pow] at h2
    have hl2 := Real.log_two_gt_d9
    have hpred : ((Nat.clog 2 n).pred : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub (by omega)]; simp
    rw [hpred] at h2
    nlinarith
  · have : n = 1 := by omega
    subst this
    simp

theorem nclog_le (n : ℕ) (hn : 1 ≤ n) :
    ((n * (Nat.clog 2 n + 1) : ℕ) : ℝ) ≤ 2 * (n * (1 + Real.log n)) := by
  have := clog_le_log n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith

theorem algValue_le_total {m : ℕ} (hm : 1 ≤ m) (J : Instance m) :
    algValue J ≤ totalWeight J := by
  obtain ⟨τ, -, hv⟩ := LawlerCompress.LM11E.exists_schedule hm J
  have := onTime_add_late J τ
  omega

end LawlerCompress.LM11B

end -- Solutions.WIP_LM11R_Base

section -- Solutions.WIP_LM11R_SPh4
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- What the two calls of the backlink program provide (derived from `lemma_3_5_S`). -/
def DPHyp {m : ℕ} (I : Instance m) (lim : Limits) (T2 T3 : ℕ) : Prop :=
  ∀ (π : List (Fin I.n)) (hl : π.length = I.n), π.Nodup → EDD (relab I π hl) →
    ∀ ν : ℕ → ℤ, (∀ a, a < Zf m I.n (dmax I) → ν a = memOf (encode (relab I π hl)) a) →
    Ends lim schedProgram 2 (algorithmBody true) ⟨frame [], ν⟩ T2 (fun σ₁ =>
      (∀ a, Zf m I.n (dmax I) ≤ a → σ₁.mem a = ν a) ∧
      Ends lim schedProgram 2 extractionBody ⟨frame [], σ₁.mem⟩ T3 (fun σ₂ =>
        (∀ a, Zf m I.n (dmax I) ≤ a → σ₂.mem a = ν a) ∧
        ∃ τ : JobLists (relab I π hl), Schedule _ τ ∧
          OutputSchedule _ (Zf m I.n (dmax I)) τ σ₂ ∧
          algValue (relab I π hl) ≤ onTimeWeight _ τ))

set_option maxHeartbeats 2000000 in
theorem ph4_spec {m : ℕ} (I : Instance m) (π : List (Fin I.n)) (hπl : π.length = I.n)
    (hπn : π.Nodup) (hEDD : EDD (relab I π hπl)) (lim : Limits) (T2 T3 : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdep : 1 < lim.depth) (Z : ℕ)
    (hZ : Z = Zf m I.n (dmax I)) (hsp : Z + 3 * I.n ≤ lim.space)
    (hDP : DPHyp I lim T2 T3) (locC ν : ℕ → ℤ) (u2 : locC 2 = ((I.n : ℕ) : ℤ))
    (u23 : locC 23 = ((Z : ℕ) : ℤ))
    (hνJ : ∀ a, a < Z → ν a = memOf (encode (relab I π hπl)) a)
    (hνπ : ∀ j (hj : j < I.n), ν (Z + j) = ((π[j]'(by rw [hπl]; exact hj) : ℕ) : ℤ)) :
    Ends lim schedProgram (0 + 1) (statements ph4L) ⟨locC, ν⟩ (T2 + T3 + 100 * I.n + 100)
      (fun σ => ∃ J : Instance m, EDD J ∧ ∃ e : Fin J.n ≃ Fin I.n,
        (∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j)) ∧
        ∃ τ : JobLists I, Schedule I τ ∧ OutputSchedule I (Z + 3 * I.n) τ σ ∧
          algValue J ≤ onTimeWeight I τ) := by
  have hspz : ((Z + 3 * I.n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  unfold DPHyp at hDP
  simp only [← hZ] at hDP
  set J := relab I π hπl with hJdef
  simp only [ph4L, statements_cons, statements_nil]
  -- DP with backlinks
  refine ends_seqB (0 + 2 + T2)
    (R := fun σ => (∀ x, x ≠ 21 → σ.loc x = locC x) ∧ (∀ a, Z ≤ a → σ.mem a = ν a) ∧
      Ends lim schedProgram 2 extractionBody ⟨frame [], σ.mem⟩ T3 (fun σ₂ =>
        (∀ a, Z ≤ a → σ₂.mem a = ν a) ∧
        ∃ τ : JobLists J, Schedule J τ ∧ OutputSchedule J Z τ σ₂ ∧ algValue J ≤ onTimeWeight J τ))
    (ends_call (T := 0 + 2 + T2) T2 (by simp) rfl (by omega) ?_ (le_of_eq rfl)) ?_ (by omega)
  · simp only [List.map_nil]
    refine ends_mono (hDP π hπl hπn hEDD ν hνJ) le_rfl ?_
    rintro σ₁ ⟨h1, h2⟩
    exact ⟨fun x hx => by simp [Function.update_apply, hx], h1, h2⟩
  rintro ⟨locD1, μD1⟩ ⟨hlD1, hmD1, hext⟩
  dsimp only at hlD1 hmD1 hext
  -- extraction
  refine ends_seqB (0 + 2 + T3)
    (R := fun σ => (∀ x, x ≠ 21 → x ≠ 22 → σ.loc x = locC x) ∧ (∀ a, Z ≤ a → σ.mem a = ν a) ∧
      ∃ τ : JobLists J, Schedule J τ ∧ algValue J ≤ onTimeWeight J τ ∧
        ∃ σ₂ : State, σ₂.mem = σ.mem ∧ σ.loc 22 = σ₂.loc 0 ∧ OutputSchedule J Z τ σ₂)
    (ends_call (T := 0 + 2 + T3) T3 (by simp) rfl (by omega) ?_ (le_of_eq rfl)) ?_ (by omega)
  · simp only [List.map_nil]
    refine ends_mono hext le_rfl ?_
    rintro σ₂ ⟨h1, τ, hs, ho, hv⟩
    refine ⟨fun x h21 h22 => ?_, h1, τ, hs, hv, σ₂, rfl, by simp, ho⟩
    simp only [Function.update_apply, h22, if_false]
    exact hlD1 x h21
  rintro ⟨locE, μE⟩ ⟨hlE, hmE, τ, hs, hv, σ₂, hσm, hσl, ho⟩
  dsimp only at hlE hmE hσm hσl
  obtain ⟨ho0, ho1, ho2⟩ := ho
  set out := (σ₂.loc 0).toNat with hout
  have hout' : σ₂.loc 0 = ((out : ℕ) : ℤ) := by rw [hout]; omega
  have hJn : J.n = I.n := rfl
  rw [hJn] at ho1
  -- re-index
  let f : ℕ → ℕ := fun j => if h : j < I.n then (π[j]'(by omega) : ℕ) else 0
  have hf : ∀ j, j < I.n → μE (Z + j) = ((f j : ℕ) : ℤ) := by
    intro j hj
    rw [hmE _ (by omega), hνπ j hj]
    simp only [f, dif_pos hj]
  have hfn : ∀ j, j < I.n → f j < I.n := by
    intro j hj
    simp only [f, dif_pos hj]
    exact (π[j]'(by omega)).isLt
  have hinj : ∀ j j', j < I.n → j' < I.n → f j = f j' → j = j' := by
    intro j j' hj hj' h
    simp only [f, dif_pos hj, dif_pos hj'] at h
    exact (List.Nodup.getElem_inj_iff hπn).1 (Fin.ext h)
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro LD0 hLD0
  have hInvD : InvD Z I.n out f LD0 μE I.n ⟨LD0, μE⟩ :=
    ⟨0, by omega, by omega, by simp [hLD0], fun _ _ _ => rfl, fun _ _ => rfl,
      fun j hj => by omega⟩
  refine ends_seqB (I.n * (3 + 1 + 60) + 3 + 1)
    (loopD_spec Z I.n out f LD0 μE lim schedProgram (0 + 1) hw hsp (by omega) hf hfn hinj
      (by simp [hLD0, hlE 2 (by omega) (by omega), u2])
      (by simp [hLD0, hσl, hout'])
      (by simp [hLD0, hlE 23 (by omega) (by omega), u23]) I.n _ hInvD) ?_
    (by simp only [Expr.cost]; omega)
  rintro ⟨locF, μF⟩ ⟨i, hr, hi, l18F, hlF, hloF, hcpF⟩
  dsimp only at *
  have hiF : i = I.n := by omega
  have f2 : locF 2 = ((I.n : ℕ) : ℤ) := by
    rw [hlF 2 (by omega) (by omega)]; simp [hLD0, hlE 2 (by omega) (by omega), u2]
  have f23 : locF 23 = ((Z : ℕ) : ℤ) := by
    rw [hlF 23 (by omega) (by omega)]; simp [hLD0, hlE 23 (by omega) (by omega), u23]
  refine ends_setB ?_ (by simp; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, f2, f23, abs_le]
    push_cast at hspz hw ⊢
    and_intros <;> first | trivial | omega
  -- conclusion
  set e := relabEquiv I π hπl hπn with he
  have hr' := relab_fields I π hπl hπn
  refine ends_skip ⟨J, hEDD, e, hr', LM11B.push e τ, LM11B.schedule_push e hr' τ hs, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [Function.update_self, Expr.val, Op.eval, f2, f23]; positivity
    · simp only [Function.update_self, Expr.val, Op.eval, f2, f23, cast_add', toNat_cast']
      omega
    · intro r q
      have hq' : q.val < (τ r).length := by simpa [LM11B.push] using q.isLt
      set x := (τ r).get ⟨q.val, hq'⟩ with hx
      have hj : (LM11B.push e τ r).get q = e x := List.getElem_map e
      have hex : ((e x : Fin I.n) : ℕ) = f x.val := by
        have hxn : x.val < I.n := x.isLt
        simp only [f, dif_pos hxn, he, relabEquiv_apply]
      obtain ⟨o1, o2⟩ := ho2 r ⟨q.val, hq'⟩
      have hxn : x.val < I.n := x.isLt
      obtain ⟨c1, c2⟩ := hcpF x.val (by omega)
      simp only [Function.update_self, Expr.val, Op.eval, f2, f23, cast_add', toNat_cast', hj,
        hex]
      refine ⟨?_, ?_⟩
      · rw [c1, ← hσm]; exact o1
      · rw [c2, ← hσm]; exact o2
  · have a1 := LM11B.onTime_add_late I (LM11B.push e τ)
    have a2 := LM11B.onTime_add_late J τ
    rw [LM11B.lateWeight_push e hr', LM11B.totalWeight_eq e hr'] at a1
    have a1' : onTimeWeight I (LM11B.push e τ) + lateWeight J τ = totalWeight J := a1
    omega

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_SPh4

section -- Solutions.WIP_LM11R_SMain
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

set_option maxHeartbeats 2000000 in
theorem sched_spec : ∃ K : ℕ, ∀ (m : ℕ), 1 ≤ m → ∀ (I : Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (T2 T3 : ℕ), (lim.space : ℤ) ≤ lim.word →
    ((wordBase I : ℤ) ^ 2) ≤ lim.word → (((dmax I + 1) ^ m : ℕ) : ℤ) ≤ lim.word →
    Zf m I.n (dmax I) + 3 * I.n ≤ lim.space → 1 < lim.depth →
    DPHyp I lim T2 T3 →
    Ends lim schedProgram 0 entry (start I)
      (K * I.n * (Nat.clog 2 I.n + 1) + 100 * (m + Nat.clog 2 (dmax I)) + T2 + T3)
      (fun σ => ∃ J : Instance m, EDD J ∧ ∃ e : Fin J.n ≃ Fin I.n,
        (∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j)) ∧
        ∃ τ : JobLists I, Schedule I τ ∧ OutputSchedule I (Zf m I.n (dmax I) + 3 * I.n) τ σ ∧
          algValue J ≤ onTimeWeight I τ) := by
  obtain ⟨Kp, hpre⟩ := prefix_spec
  refine ⟨Kp + 2000, ?_⟩
  intro m hm I hn lim T2 T3 hw hw2 hwP hsp hdep hDP
  obtain ⟨X, hX⟩ : ∃ X, X = Kp * I.n * (Nat.clog 2 I.n + 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = I.n * (Nat.clog 2 I.n + 1) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.clog 2 (dmax I) := ⟨_, rfl⟩
  have hXK : (Kp + 2000) * I.n * (Nat.clog 2 I.n + 1) = X + 2000 * Y := by
    rw [hX, hY]; ring
  have hcl : I.n ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [hXK, ← hL]
  have hZge : 20 + 10 * I.n + 2 * m ≤ Zf m I.n (dmax I) := by unfold Zf; omega
  unfold entry start
  refine ends_call (X + 2000 * Y + 100 * (m + L) + T2 + T3 - 2) (by simp) rfl (by omega) ?_
    (by simp only [List.map_nil, List.sum_nil]; omega)
  simp only [List.map_nil, schedBody]
  refine ends_mono (ends_statements_append prefixL _ (T₁ := X)
    (T₂ := (100 * I.n + 100 * (m + L) + 300) + ((200 * I.n + 500) +
      (T2 + T3 + 100 * I.n + 100))) ?_) (by omega) (fun _ h => h)
  rw [hX]
  refine ends_mono (hpre m hm I hn lim schedProgram (0 + 1) hw hw2 (by omega)) le_rfl ?_
  rintro ⟨locB, μB⟩ ⟨π, hπl, hπn, hπs, l2B, l5B, l3B, h0B, h1B, hJB, hpmB, hhiB⟩
  dsimp only at l2B l5B l3B h0B h1B hJB hpmB hhiB
  set J := relab I π hπl with hJdef
  have hEDD : EDD J := relab_EDD I π hπl hπs
  have hdJ : dmax J = dmax I := relab_dmax I π hπl hπn
  have hwJ : wordBase J = wordBase I := relab_wordBase I π hπl hπn
  have hnJ : J.n = I.n := rfl
  have hZJ : Zf m J.n (dmax J) = Zf m I.n (dmax I) := by rw [hdJ]; rfl
  have hLJ : Nat.clog 2 (dmax J) = L := by rw [hdJ, hL]
  -- phase 2
  refine ends_statements_append ph2L _ ?_
  refine ends_mono (ph2_spec hm J hn (totalWeight I) lim schedProgram (0 + 1) hw
    (by rw [hwJ]; exact hw2) (by rw [hdJ]; exact hwP) (by rw [hZJ]; exact hsp) locB μB l2B l3B
    l5B h0B (fun j => (hJB j.val j.isLt).2.1)) (le_of_eq (by rw [hLJ]; rfl)) ?_
  rintro ⟨locZ, μZ⟩ ⟨hμZ, z2, z3, z5, z23⟩
  dsimp only at hμZ z2 z3 z5 z23
  subst hμZ
  rw [hZJ] at z23
  -- phase 3
  let f : ℕ → ℕ := fun j => if h : j < I.n then (π[j]'(by omega) : ℕ) else 0
  refine ends_statements_append ph3L _ ?_
  refine ends_mono (ph3_spec J (totalWeight I) (Zf m I.n (dmax I)) f lim schedProgram (0 + 1) hw
    (by rw [hnJ]; exact hsp) (by rw [hnJ]; omega) locZ μZ z2 z3 z5 z23 h0B h1B
    (fun j => (hJB j.val j.isLt).1) (fun j => (hJB j.val j.isLt).2.1)
    (fun j => (hJB j.val j.isLt).2.2)
    (fun j hj => by
      show μZ (18 + 4 * I.n + j) = _
      rw [hpmB j hj]; simp only [f, dif_pos (show j < I.n from hj)])
    hhiB) le_rfl ?_
  rintro ⟨locC, ν⟩ ⟨u2, u23, hνJ, hνf⟩
  dsimp only at u2 u23 hνJ hνf
  -- phase 4
  refine ends_mono (ph4_spec I π hπl hπn hEDD lim T2 T3 hw hdep (Zf m I.n (dmax I)) rfl hsp hDP
    locC ν u2 u23 hνJ (fun j hj => by rw [hνf j hj]; simp only [f, dif_pos hj])) le_rfl ?_
  rintro σ ⟨J', hE', e, hr, τ, hs, ⟨o0, o1, o2⟩, hv⟩
  exact ⟨J', hE', e, hr, τ, hs, ⟨by simpa using o0, by simpa using o1, by simpa using o2⟩, hv⟩

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_SMain

section -- Solutions.WIP_LM11R_Value
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

theorem two_le_wordBase {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) : 2 ≤ wordBase I := by
  unfold wordBase; omega

theorem le_wordBase_pow (B C : ℕ) (hB : 2 ≤ B) : C ≤ B ^ C :=
  le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hB C)

theorem size_le_pow {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) :
    I.n + dmax I ^ m ≤ wordBase I ^ (m + 1) := by
  have hB := two_le_wordBase I hn
  have h1 : I.n ≤ wordBase I := by unfold wordBase; omega
  have h2 : dmax I ≤ wordBase I := by unfold wordBase; omega
  have h3 : dmax I ^ m ≤ wordBase I ^ m := Nat.pow_le_pow_left h2 m
  have h4 : wordBase I ≤ wordBase I ^ m := Nat.le_self_pow (by omega) _
  rw [pow_succ]
  nlinarith

theorem floor_add_floor (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ⌊a⌋₊ + ⌊b⌋₊ ≤ ⌊a + b⌋₊ := by
  apply Nat.le_floor
  push_cast
  linarith [Nat.floor_le ha, Nat.floor_le hb]

set_option maxHeartbeats 1000000 in
theorem value_relabel_program :
    ∃ Pv : Light.Program, ∃ D : ℕ,
    ∀ m : ℕ, 1 ≤ m → ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ I : Instance m, 1 ≤ I.n →
      ∃ S : ℕ, S ≤ baseSpace I C ∧
        Light.Ends (limits I c S D) Pv 0 entry (start I) (timeBound I C)
          (fun σ => ∃ J : Instance m, EDD J ∧ ∃ e : Fin J.n ≃ Fin I.n,
            (∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j)) ∧
            σ.loc 0 = ((totalWeight I - algValue J : ℕ) : ℤ)) := by
  obtain ⟨D, h34⟩ := lemma_3_4
  obtain ⟨K, hmain⟩ := main_spec
  refine ⟨valueProgram, D + 2, fun m hm => ?_⟩
  obtain ⟨C, c, hC, hc, h34m⟩ := h34 m hm
  set C' := C + 2 * K + 29 with hC'
  set c' := c + C' + m + 3 with hc'
  refine ⟨C', c', by omega, by omega, fun I hn => ?_⟩
  set n := I.n with hn_def
  set S' := baseSpace I C + 20 + 9 * n with hS'
  have hB := two_le_wordBase I hn
  have hSle : S' ≤ baseSpace I C' := by
    unfold baseSpace at hS' ⊢
    have : 1 ≤ dmax I ^ m := Nat.one_le_pow _ _ (by
      have j : Fin I.n := ⟨0, hn⟩
      exact lt_of_lt_of_le (I.p_pos j) (le_trans (I.p_le_d j) (LM32.dmax_ge I j)))
    rw [hS', hC']
    nlinarith
  refine ⟨S', hSle, ?_⟩
  set lim := limits I c' S' (D + 2) with hlim
  have hpowmono : ∀ a b : ℕ, a ≤ b → (wordBase I : ℤ) ^ a ≤ (wordBase I : ℤ) ^ b :=
    fun a b h => pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ wordBase I)) h
  have hw : (lim.space : ℤ) ≤ lim.word := by
    show ((S' : ℕ) : ℤ) ≤ (wordBase I : ℤ) ^ c'
    have h1 : S' ≤ C' * wordBase I ^ (m + 1) :=
      le_trans hSle (by unfold baseSpace; exact Nat.mul_le_mul_left _ (size_le_pow hm I hn))
    have h2 : C' * wordBase I ^ (m + 1) ≤ wordBase I ^ C' * wordBase I ^ (m + 1) :=
      Nat.mul_le_mul_right _ (le_wordBase_pow _ _ hB)
    have h3 : wordBase I ^ C' * wordBase I ^ (m + 1) ≤ wordBase I ^ c' := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  have hw2 : ((wordBase I : ℤ) ^ 2) ≤ lim.word := hpowmono 2 c' (by omega)
  have hsp : 20 + 9 * I.n ≤ lim.space := by show 20 + 9 * n ≤ S'; omega
  have hdep : 1 < lim.depth := by show 1 < D + 2; omega
  have hDP : ∀ (π : List (Fin I.n)) (hl : π.length = I.n), π.Nodup → EDD (relab I π hl) →
      Ends lim valueProgram 2 (algorithmBody false) ⟨frame [], memOf (encode (relab I π hl))⟩
        (timeBound I C - 2) (fun σ => σ.loc 0 = (algValue (relab I π hl) : ℤ)) := by
    intro π hl hnd hEDD
    obtain ⟨S, hS, hE⟩ := h34m (relab I π hl) hn hEDD
    rw [relab_limits I π hl hnd, relab_timeBound I π hl hnd] at hE
    rw [relab_baseSpace I π hl hnd] at hS
    have hL : LimLe (limits I c S D) lim :=
      ⟨hpowmono c c' (by omega), by show S ≤ S'; omega, by show D + 1 ≤ D + 2; omega⟩
    exact alg_body_run (Q := fun z => z = (algValue (relab I π hl) : ℤ)) hL hE
  have hE := hmain m hm I hn lim (timeBound I C - 2) hw hw2 hsp hdep hDP
    (LM11B.algValue_le_total hm)
  refine ends_mono hE ?_ (fun _ h => h)
  -- time
  have hsz : (1 : ℝ) ≤ sizeTerm I := by unfold sizeTerm; exact_mod_cast (by omega)
  have hL0 : 0 ≤ Real.log (sizeTerm I) := Real.log_nonneg hsz
  have hnS : (n : ℝ) ≤ sizeTerm I := by unfold sizeTerm; exact_mod_cast (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log n ≤ Real.log (sizeTerm I) := Real.log_le_log (by linarith) hnS
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hY := LM11B.nclog_le n hn
  have hA : K * n * (Nat.clog 2 n + 1) ≤
      ⌊((2 * K : ℕ) : ℝ) * sizeTerm I * (1 + Real.log (sizeTerm I))⌋₊ := by
    apply Nat.le_floor
    have e : ((K * n * (Nat.clog 2 n + 1) : ℕ) : ℝ) = K * ((n * (Nat.clog 2 n + 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [e]
    have hK : (0 : ℝ) ≤ K := by positivity
    have : (n : ℝ) * (1 + Real.log n) ≤ sizeTerm I * (1 + Real.log (sizeTerm I)) := by
      apply mul_le_mul hnS (by linarith) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hY hK
    calc (K : ℝ) * ((n * (Nat.clog 2 n + 1) : ℕ) : ℝ) ≤ K * (2 * (n * (1 + Real.log n))) := h2
      _ ≤ K * (2 * (sizeTerm I * (1 + Real.log (sizeTerm I)))) := by gcongr
      _ = ((2 * K : ℕ) : ℝ) * sizeTerm I * (1 + Real.log (sizeTerm I)) := by push_cast; ring
  have hfl := floor_add_floor ((C : ℝ) * sizeTerm I * (1 + Real.log (sizeTerm I)))
    (((2 * K : ℕ) : ℝ) * sizeTerm I * (1 + Real.log (sizeTerm I))) (by positivity) (by positivity)
  have hmono : ⌊(C : ℝ) * sizeTerm I * (1 + Real.log (sizeTerm I)) +
      ((2 * K : ℕ) : ℝ) * sizeTerm I * (1 + Real.log (sizeTerm I))⌋₊ ≤ timeBound I C' := by
    unfold timeBound
    apply Nat.floor_le_floor
    have : (0 : ℝ) ≤ sizeTerm I * (1 + Real.log (sizeTerm I)) := by positivity
    rw [hC']; push_cast; nlinarith
  have : timeBound I C = ⌊(C : ℝ) * sizeTerm I * (1 + Real.log (sizeTerm I))⌋₊ := rfl
  show K * n * (Nat.clog 2 n + 1) + (timeBound I C - 2) ≤ _
  omega

end LawlerCompress.LM11R

end -- Solutions.WIP_LM11R_Value

section -- Solutions.WIP_LM11C_Sched
set_option autoImplicit false

namespace LawlerCompress.LM11R
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

theorem clog_le_self (d : ℕ) : Nat.clog 2 d ≤ d :=
  Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)

theorem wb_facts {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) :
    I.n + 2 ≤ wordBase I ∧ m + 2 ≤ wordBase I ∧ dmax I + 1 ≤ wordBase I ∧ 6 ≤ wordBase I ∧
      1 ≤ dmax I := by
  have hW : I.n ≤ totalWeight I := by
    unfold totalWeight
    calc I.n = ∑ _j : Fin I.n, 1 := by simp
      _ ≤ ∑ j, I.w j := Finset.sum_le_sum fun j _ => I.w_pos j
  have hd : 1 ≤ dmax I := by
    have j : Fin I.n := ⟨0, hn⟩
    exact le_trans (I.p_pos j) (le_trans (I.p_le_d j) (dmax_ge I j))
  unfold wordBase
  refine ⟨by omega, by omega, by omega, by omega, hd⟩

/-- `Zf + 3n` fits in a word. -/
theorem Zf_le_pow {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) :
    Zf m I.n (dmax I) + 3 * I.n ≤ wordBase I ^ (m + 7) := by
  obtain ⟨h1, h2, h3, h4, hd⟩ := wb_facts hm I hn
  set B := wordBase I
  set d := dmax I
  set n := I.n
  have hL : 1 + Nat.clog 2 d ≤ B := by have := clog_le_self d; omega
  have hP : (d + 1) ^ (m - 1) ≤ B ^ (m - 1) := Nat.pow_le_pow_left h3 _
  have hN : (d + 1) ^ (m - 1) * (d + 1) ≤ B ^ m := by
    calc (d + 1) ^ (m - 1) * (d + 1) ≤ B ^ (m - 1) * B := Nat.mul_le_mul hP h3
      _ = B ^ m := by rw [← pow_succ]; congr 1; omega
  have hB1 : 1 ≤ B ^ m := Nat.one_le_pow _ _ (by omega)
  have hBm : B ≤ B ^ m := Nat.le_self_pow (by omega) _
  have e1 : m * ((d + 1) ^ (m - 1) * (d + 1)) ≤ B ^ (m + 1) := by
    calc m * ((d + 1) ^ (m - 1) * (d + 1)) ≤ B * B ^ m := Nat.mul_le_mul (by omega) hN
      _ = B ^ (m + 1) := by rw [pow_succ, mul_comm]
  have e2 : m * (d + 1) ^ (m - 1) * m * d * d * (1 + Nat.clog 2 d) ≤ B ^ (m + 4) := by
    have : m * (d + 1) ^ (m - 1) * m * d * d * (1 + Nat.clog 2 d) ≤
        B * B ^ (m - 1) * B * B * B * B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (by omega) hP) (by omega)) (by omega)) (by omega)) hL
    calc _ ≤ B * B ^ (m - 1) * B * B * B * B := this
      _ = B ^ (m + 4) := by
        rw [show m + 4 = (m - 1) + 5 by omega, pow_add]; ring
  have p1 : B ^ m ≤ B ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have p4 : B ^ (m + 1) ≤ B ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have p7 : B ^ (m + 7) = B ^ (m + 4) * (B * B * B) := by
    rw [show m + 7 = (m + 4) + 3 by omega, pow_add]; ring
  have hB3 : 216 ≤ B * B * B := by
    have : 36 ≤ B * B := Nat.mul_le_mul h4 h4
    have := Nat.mul_le_mul this h4
    omega
  have hBB : B ≤ B ^ (m + 4) := le_trans hBm (le_trans p1 p4)
  have hX216 := Nat.mul_le_mul_left (B ^ (m + 4)) hB3
  unfold Zf
  rw [p7]
  generalize B ^ (m + 4) = X at *
  generalize B * B * B = Y at *
  omega

theorem floor_add3 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℕ) (hx : (x : ℝ) ≤ b) :
    ⌊a⌋₊ + x ≤ ⌊a + b⌋₊ := by
  apply Nat.le_floor
  push_cast
  linarith [Nat.floor_le ha]

set_option maxHeartbeats 1000000 in
theorem space_aux {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) (C' : ℕ)
    (hbig : 100 * (m + 1) ^ 2 * 2 ^ m ≤ C') :
    ((Zf m I.n (dmax I) + 3 * I.n : ℕ) : ℝ) ≤ scheduleSpace I C' := by
  set n := I.n with hn_def
  set dd := dmax I with hdd
  set Z := Zf m n dd with hZ
  obtain ⟨w1, w2, w3, w4, hd1⟩ := wb_facts hm I hn
  have hPle : (dd + 1) ^ (m - 1) ≤ 2 ^ m * dd ^ (m - 1) := by
    calc (dd + 1) ^ (m - 1) ≤ (2 * dd) ^ (m - 1) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (m - 1) * dd ^ (m - 1) := by rw [mul_pow]
      _ ≤ 2 ^ m * dd ^ (m - 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hN : (dd + 1) ^ (m - 1) * (dd + 1) ≤ 2 ^ m * dd ^ m := by
    calc (dd + 1) ^ (m - 1) * (dd + 1) = (dd + 1) ^ m := by
          rw [← pow_succ]; congr 1; omega
      _ ≤ (2 * dd) ^ m := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ m * dd ^ m := by rw [mul_pow]
  have hpw : dd ^ (m - 1) * dd * dd = dd ^ (m + 1) := by
    rw [← pow_succ, ← pow_succ]; congr 1; omega
  have hK : m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + Nat.clog 2 dd) ≤
      m * m * 2 ^ m * dd ^ (m + 1) * (1 + Nat.clog 2 dd) := by
    calc m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + Nat.clog 2 dd) ≤
          m * (2 ^ m * dd ^ (m - 1)) * m * dd * dd * (1 + Nat.clog 2 dd) := by gcongr
      _ = m * m * 2 ^ m * (dd ^ (m - 1) * dd * dd) * (1 + Nat.clog 2 dd) := by ring
      _ = _ := by rw [hpw]
  have hdm : 1 ≤ dd ^ m := Nat.one_le_pow _ _ (by omega)
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hm2 : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hCA : 33 + 2 * m + 3 * (m + 1) * 2 ^ m ≤ C' := by
    refine le_trans ?_ hbig
    have : (m + 1) * 2 ^ m ≤ (m + 1) ^ 2 * 2 ^ m := Nat.mul_le_mul_right _ hm2
    nlinarith
  have hCB : 6 * (m * m * 2 ^ m) ≤ C' := by
    refine le_trans ?_ hbig
    have : m * m ≤ (m + 1) ^ 2 := by nlinarith
    have := Nat.mul_le_mul_right (2 ^ m) this
    nlinarith
  set N := (dd + 1) ^ (m - 1) * (dd + 1) with hNdef
  set Kb := m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + Nat.clog 2 dd) with hKb
  have hZe : Z + 3 * n = (20 + 13 * n + 2 * m + 3 * N + 3 * (m * N)) + 3 * Kb := by
    rw [hZ]; unfold Zf; ring
  have hA : 20 + 13 * n + 2 * m + 3 * N + 3 * (m * N) ≤ C' * (n + dd ^ m) := by
    have e1 : 3 * N + 3 * (m * N) ≤ 3 * (m + 1) * 2 ^ m * dd ^ m := by
      have : 3 * N + 3 * (m * N) = 3 * (m + 1) * N := by ring
      rw [this, show 3 * (m + 1) * 2 ^ m * dd ^ m = 3 * (m + 1) * (2 ^ m * dd ^ m) by ring]
      exact Nat.mul_le_mul_left _ hN
    have e2 : 3 * (m + 1) * 2 ^ m * dd ^ m ≤ 3 * (m + 1) * 2 ^ m * (n + dd ^ m) :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : 20 + 13 * n + 2 * m ≤ (33 + 2 * m) * (n + dd ^ m) := by nlinarith
    have e4 : (33 + 2 * m) * (n + dd ^ m) + 3 * (m + 1) * 2 ^ m * (n + dd ^ m) ≤
        C' * (n + dd ^ m) := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hlog := LM11B.clog_le_log dd hd1
  have hlog0 : 0 ≤ Real.log dd := Real.log_nonneg (by exact_mod_cast hd1)
  unfold scheduleSpace baseSpace
  rw [hZe]
  have hA' : ((20 + 13 * n + 2 * m + 3 * N + 3 * (m * N) : ℕ) : ℝ) ≤
      ((C' * (n + dd ^ m) : ℕ) : ℝ) := by exact_mod_cast hA
  have hK' : ((Kb : ℕ) : ℝ) ≤ (m * m * 2 ^ m : ℕ) * (dd : ℝ) ^ (m + 1) *
      (1 + (Nat.clog 2 dd : ℝ)) := by
    have : ((Kb : ℕ) : ℝ) ≤ ((m * m * 2 ^ m * dd ^ (m + 1) * (1 + Nat.clog 2 dd) : ℕ) : ℝ) := by
      exact_mod_cast hK
    simpa using this
  have hCB' : ((6 * (m * m * 2 ^ m) : ℕ) : ℝ) ≤ (C' : ℝ) := by exact_mod_cast hCB
  have hX : 0 ≤ ((m * m * 2 ^ m : ℕ) : ℝ) * (dd : ℝ) ^ (m + 1) := by positivity
  have hY : 0 ≤ (dd : ℝ) ^ (m + 1) * (1 + Real.log dd) := by positivity
  have h3 : 3 * (((m * m * 2 ^ m : ℕ) : ℝ) * (dd : ℝ) ^ (m + 1) * (1 + (Nat.clog 2 dd : ℝ))) ≤
      ((6 * (m * m * 2 ^ m) : ℕ) : ℝ) * ((dd : ℝ) ^ (m + 1) * (1 + Real.log dd)) := by
    push_cast
    have : (1 + (Nat.clog 2 dd : ℝ)) ≤ 2 * (1 + Real.log dd) := by linarith
    have := mul_le_mul_of_nonneg_left this hX
    push_cast at this
    linarith
  have h4 := mul_le_mul_of_nonneg_right hCB' hY
  push_cast at hA' hK' h3 h4 ⊢
  linarith

set_option maxHeartbeats 1000000 in
theorem time_aux {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) (K C C' : ℕ)
    (hbig : 2 * C + 2 * K + 200 * (m + 1) ≤ C') :
    K * I.n * (Nat.clog 2 I.n + 1) + 100 * (m + Nat.clog 2 (dmax I)) + (timeBound I C - 2) +
      C * (I.n + dmax I ^ m) ≤ timeBound I C' := by
  set n := I.n with hn_def
  set dd := dmax I with hdd
  obtain ⟨w1, w2, w3, w4, hd1⟩ := wb_facts hm I hn
  -- time
  have hsz : (1 : ℝ) ≤ sizeTerm I := by unfold sizeTerm; exact_mod_cast (by omega)
  have hL0 : 0 ≤ Real.log (sizeTerm I) := Real.log_nonneg hsz
  have hnS : (n : ℝ) ≤ sizeTerm I := by unfold sizeTerm; exact_mod_cast (by omega)
  have hdpow : dd ^ m ≤ dd ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdS : n + dd ^ m ≤ sizeTerm I := by show n + dd ^ m ≤ n + dd ^ (m + 1); omega
  have hddS : dd ≤ sizeTerm I := by
    have : dd ≤ dd ^ (m + 1) := Nat.le_self_pow (by omega) _
    show dd ≤ n + dd ^ (m + 1); omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log n ≤ Real.log (sizeTerm I) := Real.log_le_log (by linarith) hnS
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hYc := LM11B.nclog_le n hn
  set sL := (sizeTerm I : ℝ) * (1 + Real.log (sizeTerm I)) with hsL
  have hs1 : (sizeTerm I : ℝ) ≤ sL := by
    rw [hsL]; nlinarith
  have hx : ((K * n * (Nat.clog 2 n + 1) + 100 * (m + Nat.clog 2 dd) + C * (n + dd ^ m) : ℕ) : ℝ)
      ≤ ((2 * K + 200 * (m + 1) + C : ℕ) : ℝ) * sL := by
    have a1 : ((K * n * (Nat.clog 2 n + 1) : ℕ) : ℝ) ≤ 2 * K * sL := by
      have e : ((K * n * (Nat.clog 2 n + 1) : ℕ) : ℝ) = K * ((n * (Nat.clog 2 n + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [e]
      have hK : (0 : ℝ) ≤ K := by positivity
      have : (n : ℝ) * (1 + Real.log n) ≤ sL := by
        rw [hsL]; exact mul_le_mul hnS (by linarith) (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hYc hK
      nlinarith
    have a2 : ((100 * (m + Nat.clog 2 dd) : ℕ) : ℝ) ≤ 200 * (m + 1) * sL := by
      have hcd := clog_le_self dd
      have : (100 * (m + Nat.clog 2 dd) : ℕ) ≤ 100 * (m + 1) * sizeTerm I := by
        have : m ≤ m * sizeTerm I := Nat.le_mul_of_pos_right _ (by unfold sizeTerm; omega)
        nlinarith
      have h' : ((100 * (m + Nat.clog 2 dd) : ℕ) : ℝ) ≤ ((100 * (m + 1) * sizeTerm I : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith
    have a3 : ((C * (n + dd ^ m) : ℕ) : ℝ) ≤ C * sL := by
      have : ((n + dd ^ m : ℕ) : ℝ) ≤ sizeTerm I := by exact_mod_cast hdS
      have hC0 : (0 : ℝ) ≤ C := by positivity
      push_cast at this ⊢
      nlinarith
    push_cast at a1 a2 a3 ⊢
    linarith
  have hsL0 : 0 ≤ sL := by positivity
  have hfl := floor_add3 ((C : ℝ) * sL) (((2 * K + 200 * (m + 1) + C : ℕ) : ℝ) * sL)
    (by positivity) (by positivity) _ hx
  have hmono : ⌊(C : ℝ) * sL + ((2 * K + 200 * (m + 1) + C : ℕ) : ℝ) * sL⌋₊ ≤ timeBound I C' := by
    unfold timeBound
    apply Nat.floor_le_floor
    have hC'' : ((C + (2 * K + 200 * (m + 1) + C) : ℕ) : ℝ) ≤ (C' : ℝ) := by
      exact_mod_cast (by omega)
    have : (C : ℝ) * sL + ((2 * K + 200 * (m + 1) + C : ℕ) : ℝ) * sL =
        ((C + (2 * K + 200 * (m + 1) + C) : ℕ) : ℝ) * sL := by push_cast; ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC'' hsL0
  have htb : timeBound I C = ⌊(C : ℝ) * sL⌋₊ := by
    unfold timeBound; rw [hsL, mul_assoc]
  show K * n * (Nat.clog 2 n + 1) + 100 * (m + Nat.clog 2 dd) + (timeBound I C - 2) +
    C * (n + dd ^ m) ≤ _
  omega


set_option maxHeartbeats 2000000 in
theorem schedule_relabel_program :
    ∃ Ps : Light.Program, ∃ D : ℕ,
    ∀ m : ℕ, 1 ≤ m → ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ I : Instance m, 1 ≤ I.n →
      ∃ S : ℕ, (S : ℝ) ≤ scheduleSpace I C ∧
        Light.Ends (limits I c S D) Ps 0 entry (start I) (timeBound I C)
          (fun σ => ∃ J : Instance m, EDD J ∧ ∃ e : Fin J.n ≃ Fin I.n,
            (∀ j, J.p j = I.p (e j) ∧ J.d j = I.d (e j) ∧ J.w j = I.w (e j)) ∧
            ∃ τ : JobLists I, Schedule I τ ∧ OutputSchedule I S τ σ ∧
              algValue J ≤ onTimeWeight I τ) := by
  obtain ⟨D, h35⟩ := LawlerCompress.TardyJobs.lemma_3_5_S
  obtain ⟨K, hsch⟩ := sched_spec
  refine ⟨schedProgram, D + 2, fun m hm => ?_⟩
  obtain ⟨C, c, hC, hc, h35m⟩ := h35 m hm
  obtain ⟨K23, -, h23⟩ := lemma_2_3 m hm
  set C' := 2 * C + 2 * K + 200 * (m + 1) + 100 * (m + 1) ^ 2 * 2 ^ m with hC'
  set c' := c + m + 7 with hc'
  refine ⟨C', c', by omega, by omega, fun I hn => ?_⟩
  set n := I.n with hn_def
  set dd := dmax I with hdd
  set Z := Zf m n dd with hZ
  obtain ⟨w1, w2, w3, w4, hd1⟩ := wb_facts hm I hn
  refine ⟨Z + 3 * n, ?_, ?_⟩
  · exact space_aux hm I hn C' (by omega)
  set lim := limits I c' (Z + 3 * n) (D + 2) with hlim
  have hpowmono : ∀ a b : ℕ, a ≤ b → (wordBase I : ℤ) ^ a ≤ (wordBase I : ℤ) ^ b :=
    fun a b h => pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ wordBase I)) h
  have hw : (lim.space : ℤ) ≤ lim.word := by
    show ((Z + 3 * n : ℕ) : ℤ) ≤ (wordBase I : ℤ) ^ c'
    have h1 := Zf_le_pow hm I hn
    have h2 : wordBase I ^ (m + 7) ≤ wordBase I ^ c' := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast le_trans h1 h2
  have hw2 : ((wordBase I : ℤ) ^ 2) ≤ lim.word := hpowmono 2 c' (by omega)
  have hwP : (((dd + 1) ^ m : ℕ) : ℤ) ≤ lim.word := by
    have : (dd + 1) ^ m ≤ wordBase I ^ c' :=
      le_trans (Nat.pow_le_pow_left w3 m) (Nat.pow_le_pow_right (by omega) (by omega))
    show (((dd + 1) ^ m : ℕ) : ℤ) ≤ (wordBase I : ℤ) ^ c'
    exact_mod_cast this
  have hDP : DPHyp I lim (timeBound I C - 2) (C * (n + dd ^ m)) := by
    intro π hl hnd hEDD ν hν
    have hZZ : Zf m I.n (dmax I) = Z := rfl
    rw [hZZ] at hν ⊢
    set J := relab I π hl with hJ
    obtain ⟨S, hS, hE⟩ := h35m J hn hEDD
    rw [relab_limits I π hl hnd, relab_timeBound I π hl hnd] at hE
    have hdJ : dmax J = dd := relab_dmax I π hl hnd
    have hJn : J.n = n := rfl
    rw [hdJ] at hS
    -- the record budget is below `Z`
    have hSZ : S ≤ Z := by
      obtain ⟨-, hcard, -⟩ := h23 J hn hEDD
      rw [hdJ] at hcard
      have hsum : ∑ j : Fin J.n, (cbar J j).card ≤ m * dd ^ 2 * (1 + Nat.clog 2 dd) := by
        have hlog := LM11B.clog_le_log dd hd1
        have hl2 : Real.log dd ≤ Nat.clog 2 dd := by
          have h1 : Real.log dd ≤ Real.log ((2 : ℝ) ^ (Nat.clog 2 dd)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < dd)) (by
              exact_mod_cast Nat.le_pow_clog (by norm_num) dd)
          rw [Real.log_pow] at h1
          have := Real.log_two_lt_d9
          have h0 : (0 : ℝ) ≤ Nat.clog 2 dd := by positivity
          nlinarith
        have : ((∑ j : Fin J.n, (cbar J j).card : ℕ) : ℝ) ≤
            ((m * dd ^ 2 * (1 + Nat.clog 2 dd) : ℕ) : ℝ) := by
          push_cast at hcard ⊢
          have h0 : (0 : ℝ) ≤ (m : ℝ) * (dd : ℝ) ^ 2 := by positivity
          nlinarith
        exact_mod_cast this
      have e : recordStart J = 20 + 8 * n + 2 * m + 3 * ((dd + 1) ^ (m - 1) * (dd + 1)) +
          3 * (m * ((dd + 1) ^ (m - 1) * (dd + 1))) := by
        unfold recordStart tableBase tableSize header
        rw [hdJ, hJn, ← pow_succ, show m - 1 + 1 = m by omega]
        ring
      have e2 : m * (dd + 1) ^ (m - 1) * ∑ j : Fin J.n, (cbar J j).card ≤
          m * (dd + 1) ^ (m - 1) * m * dd * dd * (1 + Nat.clog 2 dd) := by
        calc m * (dd + 1) ^ (m - 1) * ∑ j : Fin J.n, (cbar J j).card ≤
              m * (dd + 1) ^ (m - 1) * (m * dd ^ 2 * (1 + Nat.clog 2 dd)) :=
              Nat.mul_le_mul_left _ hsum
          _ = _ := by ring
      rw [e] at hS
      rw [hZ]; unfold Zf
      omega
    have hL : LimLe (limits I c S D) lim :=
      ⟨hpowmono c c' (by omega), by show S ≤ Z + 3 * n; omega, by show D + 1 ≤ D + 2; omega⟩
    obtain ⟨σ₁, k1, hx1, hk1, hq1⟩ := hE
    unfold entry at hx1
    cases hx1 with
    | call ha hp hd hb =>
      rename_i body kb
      simp only [algorithm2BacklinkProgram, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      simp only [List.map_nil, start] at hb
      have hag : ∀ a < (limits I c S D).space, ν a = memOf (encode J) a :=
        fun a ha => hν a (by show a < Z; have : a < S := ha; omega)
      have r1 := transfer_local (P := algorithm2BacklinkProgram) (P' := schedProgram) hL rfl rfl hb
        calls2_alg ν hag
      refine ⟨_, kb, r1, by simp at hk1; omega, ?_, ?_⟩
      · intro a ha
        show merge S _ ν a = ν a
        unfold merge; rw [if_neg (by omega)]
      obtain ⟨σ₂, k2, hx2, hk2, hq2⟩ := hq1
      cases hx2 with
      | call ha2 hp2 hd2 hb2 =>
        rename_i body2 kb2
        simp only [algorithm2BacklinkProgram, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hp2
        subst hp2
        simp only [List.map_nil] at hb2
        refine ⟨_, kb2, transfer_local (P := algorithm2BacklinkProgram) (P' := schedProgram) hL
          rfl rfl hb2 calls2_ext _ ?_, by rw [hdJ, hJn] at hk2; simp at hk2; omega, ?_, ?_⟩
        · intro a ha; dsimp only [merge]; rw [if_pos ha]
        · intro a ha
          show merge S _ (merge S _ ν) a = ν a
          unfold merge; rw [if_neg (by omega), if_neg (by omega)]
        obtain ⟨τ, hs, ⟨o0, o1, o2⟩, hv⟩ := hq2
        refine ⟨τ, hs, ⟨?_, ?_, ?_⟩, hv⟩
        · simpa using o0
        · simp only [Function.update_self] at o1; dsimp only; omega
        · intro r q
          obtain ⟨c1, c2⟩ := o2 r q
          simp only [Function.update_self] at c1 c2
          have hq := ((τ r).get q).isLt
          change ((τ r).get q).val < n at hq
          refine ⟨?_, ?_⟩
          · show merge S _ _ _ = _
            unfold merge; rw [if_pos (by simp only [Function.update_self] at o1; dsimp only; omega)]
            exact c1
          · show merge S _ _ _ = _
            unfold merge; rw [if_pos (by simp only [Function.update_self] at o1; dsimp only; omega)]
            exact c2
  have hE := hsch m hm I hn lim (timeBound I C - 2) (C * (n + dd ^ m)) hw hw2 hwP le_rfl
    (by show 1 < D + 2; omega) hDP
  refine ends_mono hE ?_ (fun _ h => h)
  exact time_aux hm I hn K C C' (by omega)
end LawlerCompress.LM11R

end -- Solutions.WIP_LM11C_Sched

section -- Solutions.WIP_LM11C_Final
set_option autoImplicit false

namespace LawlerCompress.LM11B
open LawlerCompress.TardyJobs

theorem theorem_1_1 :
    ∃ Pv Ps : Light.Program, ∃ D : ℕ,
    ∀ m : ℕ, 1 ≤ m → ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ I : Instance m, 1 ≤ I.n →
      (∃ S : ℕ, S ≤ baseSpace I C ∧
        Light.Ends (limits I c S D) Pv 0 entry (start I)
          (timeBound I C) (ValueOutput I)) ∧
      (∃ S : ℕ, (S : ℝ) ≤ scheduleSpace I C ∧
        Light.Ends (limits I c S D) Ps 0 entry (start I)
          (timeBound I C) (fun σ =>
            ∃ τ : JobLists I, OutputSchedule I S τ σ ∧ IsOptSchedule I τ)) := by
  obtain ⟨Pv, D1, hV⟩ := LawlerCompress.LM11R.value_relabel_program
  obtain ⟨Ps, D2, hS⟩ := LawlerCompress.LM11R.schedule_relabel_program
  refine ⟨Pv, Ps, max D1 D2, fun m hm => ?_⟩
  obtain ⟨C1, c1, hC1, hc1, hV⟩ := hV m hm
  obtain ⟨C2, c2, hC2, hc2, hS⟩ := hS m hm
  refine ⟨max C1 C2, max c1 c2, lt_max_of_lt_left hC1, lt_max_of_lt_left hc1,
    fun I hn => ⟨?_, ?_⟩⟩
  · obtain ⟨S, hSle, hE⟩ := hV I hn
    refine ⟨S, le_trans hSle (baseSpace_mono I (le_max_left _ _)), ?_⟩
    have hE' := Mono.ends (limits_le I (le_max_left c1 c2) (le_max_left D1 D2)) hE
      (timeBound_mono I hn (le_max_left C1 C2))
    obtain ⟨σ', c, hx, hc, J, hJ, e, hr, hloc⟩ := hE'
    refine ⟨σ', c, hx, hc, totalWeight I - algValue J, hloc, ?_, ?_⟩
    · -- attainment: existence clause of lemma_3_5 on J, pushed to I
      have hJn : 1 ≤ J.n := by
        have := Fintype.card_congr e; simp at this; omega
      obtain ⟨τ, hτ, hv⟩ := LawlerCompress.LM11E.exists_schedule hm J
      have hs := schedule_push e hr τ hτ
      have hv' : algValue J ≤ onTimeWeight I (push e τ) := by
        have a1 := onTime_add_late I (push e τ)
        have a2 := onTime_add_late J τ
        rw [lateWeight_push e hr, totalWeight_eq e hr] at a1
        omega
      exact ⟨push e τ, hs, (isOptSchedule_of hm hJ hn e hr _ hs hv').2⟩
    · intro τ hτ
      have := lower_bound hm hJ hn e hr τ hτ
      omega
  · obtain ⟨S, hSle, hE⟩ := hS I hn
    refine ⟨S, le_trans hSle (scheduleSpace_mono I (le_max_right _ _)), ?_⟩
    have hE' := Mono.ends (limits_le I (le_max_right c1 c2) (le_max_right D1 D2)) hE
      (timeBound_mono I hn (le_max_right C1 C2))
    obtain ⟨σ', c, hx, hc, J, hJ, e, hr, τ, hτ, hout, hv⟩ := hE'
    exact ⟨σ', c, hx, hc, τ, hout, (isOptSchedule_of hm hJ hn e hr τ hτ hv).1⟩

end LawlerCompress.LM11B

end -- Solutions.WIP_LM11C_Final

open LawlerCompress.TardyJobs in
theorem solution :
    ∃ Pv Ps : Light.Program, ∃ D : ℕ,
    ∀ m : ℕ, 1 ≤ m → ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ I : Instance m, 1 ≤ I.n →
      (∃ S : ℕ, S ≤ baseSpace I C ∧
        Light.Ends (limits I c S D) Pv 0 entry (start I)
          (timeBound I C) (ValueOutput I)) ∧
      (∃ S : ℕ, (S : ℝ) ≤ scheduleSpace I C ∧
        Light.Ends (limits I c S D) Ps 0 entry (start I)
          (timeBound I C) (fun σ =>
            ∃ τ : JobLists I, OutputSchedule I S τ σ ∧ IsOptSchedule I τ)) :=
  LawlerCompress.LM11B.theorem_1_1
