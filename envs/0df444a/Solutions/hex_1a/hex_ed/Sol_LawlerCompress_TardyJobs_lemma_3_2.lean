-- Prove2me | solution 1 for LawlerCompress.TardyJobs.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-12-02T08:31:02.402224+00:00
-- url     : https://prove2.me/submissions/e4dc2292-68ee-4929-b9f3-a1f0b55b8b93

import Definitions.hex_a0.hex_ff.Def_LawlerCompress_TardyJobs_Programs
import Definitions.hex_2e.hex_14.Def_LawlerCompress_TardyJobs_Backlinks
import Mathlib
import Definitions.hex_6c.hex_dc.Def_LawlerCompress_TardyJobs_Canonical
import Theorems.hex_56.hex_a9.Thm_LawlerCompress_TardyJobs_lemma_3_1
import Definitions.hex_09.hex_a6.Def_LawlerCompress_TardyJobs_Interface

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

section -- Solutions.WIP_LM32I_Loop2
set_option autoImplicit false

namespace LawlerCompress.LM32I
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- Invariant of the parent-table loop (counter `i` in register 10). -/
def Inv2 (n B : ℕ) (L0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i : ℕ, r = n + 1 - i ∧ 1 ≤ i ∧ i ≤ n + 1 ∧ σ.loc 10 = i ∧ σ.loc 11 = ((i / 2 : ℕ) : ℤ) ∧
    σ.loc 12 = ((i % 2 : ℕ) : ℤ) ∧ (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → σ.loc x = L0 x) ∧
    (∀ a, a ≤ B → σ.mem a = μ0 a) ∧
    (∀ j, 1 ≤ j → j < i → σ.mem (B + j) = ((j / 2 : ℕ) : ℤ))

set_option maxHeartbeats 1000000 in
theorem init_loop2 (n B : ℕ) (L0 μ0 : ℕ → ℤ) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsp : B + n + 1 ≤ lim.space)
    (hL2 : L0 2 = n) (hL8 : L0 8 = B) :
    ∀ r σ, Inv2 n B L0 μ0 r σ → Ends lim P d
      (.while (v 10 ≤' v 2) (statements [
        .store (v 8 +' v 10) (v 11), increment 10,
        .ite (v 12 =' k 1) (statements [.set 12 (k 0), increment 11]) (.set 12 (k 1))]))
      σ (r * (5 + 1 + 30) + 5 + 1) (Inv2 n B L0 μ0 0) := by
  apply ends_while (Inv2 n B L0 μ0) 30
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi1, hi, l10, l11, l12, hloc, hmem, hpar⟩
  dsimp only at *
  have l2 : loc 2 = n := by rw [hloc 2 (by omega) (by omega) (by omega), hL2]
  have l8 : loc 8 = B := by rw [hloc 8 (by omega) (by omega) (by omega), hL8]
  refine ⟨?_, ?_, ?_⟩
  · simp [l2, abs_le]; omega
  · intro hc
    simp only [Cond.le, Cond.Holds, Expr.val, Op.eval, l10, l2] at hc
    have hi' : i ≤ n := by omega
    refine ⟨by omega, ?_⟩
    simp only [statements_cons, statements_nil, increment]
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l8, l10, abs_le]; omega
    · simp
    · simp [l8, l10, Limits.Addr]; omega
    intro μ1 hμ1
    have e1 : (Expr.val ⟨loc, μ⟩ (v 8 +' v 10)).toNat = B + i := by
      simp [l8, l10]; omega
    rw [e1] at hμ1
    refine ends_setV ?_ (by simp) ?_
    · simp [l10, abs_le]; omega
    intro loc1 hloc1
    have m10 : loc1 10 = i + 1 := by simp [hloc1, l10]
    have mo : ∀ x, x ≠ 10 → loc1 x = loc x := by
      intro x hx; simp [hloc1, Function.update_apply, hx]
    have m12 : loc1 12 = ((i % 2 : ℕ) : ℤ) := by rw [mo 12 (by omega), l12]
    have m11 : loc1 11 = ((i / 2 : ℕ) : ℤ) := by rw [mo 11 (by omega), l11]
    have hmem1 : ∀ a, a ≤ B → μ1 a = μ0 a := by
      intro a ha; rw [hμ1, Function.update_apply, if_neg (by omega), hmem a ha]
    have hpar1 : ∀ j, 1 ≤ j → j < i + 1 → μ1 (B + j) = ((j / 2 : ℕ) : ℤ) := by
      intro j hj1 hj
      rw [hμ1, Function.update_apply]
      by_cases hji : j = i
      · subst hji; simp [l11]
      · rw [if_neg (by omega), hpar j hj1 (by omega)]
    refine ends_seqB 20 (R := Inv2 n B L0 μ0 (n + 1 - i - 1)) ?_ ?_ (by simp)
    · refine ends_iteB (by simp; omega) (by simp) ?_ ?_
      · intro hc
        simp only [Cond.Holds, Expr.val, m12] at hc
        have hodd : i % 2 = 1 := by omega
        refine ends_setV (by simp; omega) (by simp) ?_
        intro loc2 hloc2
        refine ends_setV ?_ (by simp) ?_
        · simp [hloc2, Function.update_apply, m11, abs_le]; omega
        intro loc3 hloc3
        refine ends_skip ⟨i + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hmem1, hpar1⟩
        · simp [hloc3, hloc2, Function.update_apply, m10]
        · simp [hloc3, hloc2, Function.update_apply, m11]; omega
        · simp [hloc3, hloc2, Function.update_apply]; omega
        · intro x h1 h2 h3
          simp [hloc3, hloc2, Function.update_apply, h1, h2, h3, mo x h1, hloc x h1 h2 h3]
      · intro hc
        simp only [Cond.Holds, Expr.val, m12] at hc
        have heven : i % 2 = 0 := by omega
        refine ends_set (by simp; omega) (by simp) ?_
        refine ⟨i + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hmem1, hpar1⟩
        · simp [Function.update_apply, m10]
        · simp [Function.update_apply, m11]; omega
        · simp [Function.update_apply]; omega
        · intro x h1 h2 h3
          simp [Function.update_apply, h3, mo x h1, hloc x h1 h2 h3]
    · intro σ' h'
      exact ends_skip h'
  · intro hc
    simp only [Cond.le, Cond.Holds, Expr.val, Op.eval, l10, l2] at hc
    have : i = n + 1 := by push_cast at hc; omega
    subst this
    exact ⟨n + 1, by omega, hi1, hi, l10, l11, l12, hloc, hmem, hpar⟩

end LawlerCompress.LM32I

end -- Solutions.WIP_LM32I_Loop2

section -- Solutions.WIP_LM32I_Spec
set_option autoImplicit false

namespace LawlerCompress.LM32I
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

set_option maxHeartbeats 1000000 in
/-- Child 1: the linear initialisation phase. -/
theorem init_spec : ∃ K : ℕ, ∀ (m : ℕ) (I : TardyJobs.Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (P : Program) (d : ℕ),
    (lim.space : ℤ) ≤ lim.word → ((wordBase I : ℤ) ^ 2) ≤ lim.word →
    header I + 16 + 5 * I.n + 2 ≤ lim.space →
    Ends lim P d (statements initPhase) ⟨frame [], memOf (encode I)⟩ (K * I.n) fun σ =>
      σ.loc 1 = m ∧ σ.loc 2 = I.n ∧ σ.loc 3 = header I ∧ σ.loc 4 = header I + 16 ∧
      σ.loc 5 = header I + 16 + I.n ∧ σ.loc 6 = header I + 16 + 2 * I.n ∧
      σ.loc 7 = header I + 16 + 3 * I.n ∧ σ.loc 8 = header I + 16 + 4 * I.n + 1 ∧
      σ.loc 9 = dmax I ∧
      (∀ a < header I, σ.mem a = memOf (encode I) a) ∧
      σ.mem (header I) = dmax I ∧ σ.mem (header I + 1) = header I + 16 ∧
      (∀ i : Fin I.n, σ.mem (header I + 16 + i) = I.p i ∧
        σ.mem (header I + 16 + I.n + i) = i) ∧
      (∀ i, 1 ≤ i → i ≤ I.n → σ.mem (header I + 16 + 4 * I.n + 1 + i) = (i / 2 : ℕ)) := by
  refine ⟨400, ?_⟩
  intro m I hn lim P d hw _ hsp
  have hh : header I = 2 + 3 * I.n := rfl
  have hsw : (lim.space : ℤ) ≥ 2 + 3 * I.n + 16 + 5 * I.n + 2 := by rw [hh] at hsp; omega
  have e0 := memOf_encode_0 I
  have e1 := memOf_encode_1 I
  simp only [initPhase, statements_cons]
  refine ends_setV (by simp [Limits.Addr]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [Limits.Addr]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_seqB (I.n * (3 + 1 + 50) + 3 + 1) (R := Inv1 I 0)
    (init_loop1 I lim P d hw hsp I.n _ ?_) ?_ (by simp; omega)
  · refine ⟨0, by omega, by omega, ?_, ?_, ?_, fun a _ => rfl, fun j hj => absurd hj (by omega)⟩
    · simp only [Regs1, Function.update_apply]
      simp [e0, e1, hh]; push_cast; ring_nf; simp
    · simp
    · simp [dPre_zero]
  rintro ⟨loc, μ⟩ ⟨i, hi0, hi, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l10, l9, hin, hA⟩
  have hin' : i = I.n := by omega
  subst hin'
  rw [dPre_n] at l9
  dsimp only at *
  refine ends_storeV (by simp) (by simp) (by simp [l3, Limits.Addr]; omega) (by simp; omega) ?_
  intro μ1 hμ1
  refine ends_storeV (by simp [l3, abs_le]; omega) (by simp) (by simp [l3, Limits.Addr]; omega)
    (by simp; omega) ?_
  intro μ2 hμ2
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc1 hloc1
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc2 hloc2
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc3 hloc3
  have lo : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → loc3 x = loc x := by
    intro x h1 h2 h3; simp [hloc3, hloc2, hloc1, Function.update_apply, h1, h2, h3]
  have hB : 2 + 3 * I.n + 16 + 4 * I.n + 1 + I.n + 1 ≤ lim.space := by rw [hh] at hsp; omega
  refine ends_seqB (I.n * (5 + 1 + 30) + 5 + 1)
    (R := Inv2 I.n (2 + 3 * I.n + 16 + 4 * I.n + 1) loc3 μ2 0)
    (init_loop2 I.n (2 + 3 * I.n + 16 + 4 * I.n + 1) loc3 μ2 lim P d hw hB
      (by rw [lo 2 (by omega) (by omega) (by omega), l2])
      (by rw [lo 8 (by omega) (by omega) (by omega), l8, hh]; push_cast; ring)
      I.n _ ⟨1, by omega, le_rfl, by omega, ?_, ?_, ?_, fun x _ _ _ => rfl, fun a _ => rfl,
        fun j h1 h2 => absurd h2 (by omega)⟩) ?_ (by simp; omega)
  · simp [hloc3, hloc2, hloc1]
  · simp [hloc3, hloc2]
  · simp [hloc3]
  rintro ⟨loc', μ'⟩ ⟨j, hj0, hj1, hj, -, -, -, hloc', hmem', hpar'⟩
  have : j = I.n + 1 := by omega
  subst this
  dsimp only at *
  have L : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → loc' x = loc x := fun x h1 h2 h3 => by
    rw [hloc' x h1 h2 h3, lo x h1 h2 h3]
  have hμ2a : ∀ a, μ2 a = if a = header I + 1 then ((header I + 16 : ℕ) : ℤ) else
      if a = header I then (dmax I : ℤ) else μ a := by
    intro a
    simp only [hμ2, hμ1, Function.update_apply, Expr.val, Op.eval, l3, l4, l9]
    have t1 : ((header I : ℤ) + ((1 : ℕ) : ℤ)).toNat = header I + 1 := by omega
    have t0 : ((header I : ℕ) : ℤ).toNat = header I := by omega
    simp only [t1, t0]
    split_ifs <;> first | rfl | (push_cast; ring) | omega
  refine ends_skip ?_
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [L 1 (by omega) (by omega) (by omega), l1]
  · rw [L 2 (by omega) (by omega) (by omega), l2]
  · rw [L 3 (by omega) (by omega) (by omega), l3]
  · rw [L 4 (by omega) (by omega) (by omega), l4]
  · rw [L 5 (by omega) (by omega) (by omega), l5]
  · rw [L 6 (by omega) (by omega) (by omega), l6]
  · rw [L 7 (by omega) (by omega) (by omega), l7]
  · rw [L 8 (by omega) (by omega) (by omega), l8]
  · rw [L 9 (by omega) (by omega) (by omega), l9]
  · intro a ha
    rw [hmem' a (by rw [hh] at ha; omega), hμ2a, if_neg (by omega), if_neg (by omega), hin a ha]
  · rw [hmem' _ (by rw [hh]; omega), hμ2a, if_neg (by omega), if_pos rfl]
  · rw [hmem' _ (by rw [hh]; omega), hμ2a, if_pos rfl]; push_cast; ring
  · intro j
    rw [hmem' _ (by rw [hh]; omega), hμ2a, if_neg (by omega), if_neg (by omega),
      hmem' _ (by rw [hh]; omega), hμ2a, if_neg (by omega), if_neg (by omega)]
    exact hA j j.2
  · intro j h1 h2
    have := hpar' j h1 (by omega)
    rw [hh]
    convert this using 2

end LawlerCompress.LM32I

end -- Solutions.WIP_LM32I_Spec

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

section -- Solutions.WIP_LM32H_Heap
set_option autoImplicit false

namespace LawlerCompress.LM32H

/-! Pure facts about 1-based binary min-heaps with parent `i / 2`. -/

/-- Heap order on positions `1..sz`. -/
def IsHeap (g : ℕ → ℕ) (sz : ℕ) : Prop := ∀ i, 2 ≤ i → i ≤ sz → g (i / 2) ≤ g i

/-- Exchange the values at positions `x` and `y`. -/
def swapF {α : Type} (g : ℕ → α) (x y : ℕ) : ℕ → α :=
  fun i => if i = x then g y else if i = y then g x else g i

theorem swapF_comp {α β : Type} (f : α → β) (g : ℕ → α) (x y : ℕ) :
    (fun i => f (swapF g x y i)) = swapF (fun i => f (g i)) x y := by
  funext i; unfold swapF; split_ifs <;> rfl

theorem isHeap_root (g : ℕ → ℕ) (sz : ℕ) (h : IsHeap g sz) :
    ∀ i, 1 ≤ i → i ≤ sz → g 1 ≤ g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h1 h2
    rcases Nat.lt_or_ge i 2 with hi | hi
    · have : i = 1 := by omega
      subst this; exact le_rfl
    · exact le_trans (ih (i / 2) (by omega) (by omega) (by omega)) (h i hi h2)

theorem isHeap_mono (g : ℕ → ℕ) (sz sz' : ℕ) (h : IsHeap g sz) (hs : sz' ≤ sz) : IsHeap g sz' :=
  fun i h1 h2 => h i h1 (by omega)

theorem isHeap_congr (g g' : ℕ → ℕ) (sz : ℕ) (h : IsHeap g sz)
    (he : ∀ i, 1 ≤ i → i ≤ sz → g' i = g i) : IsHeap g' sz := by
  intro i h1 h2
  rw [he i (by omega) h2, he (i / 2) (by omega) (by omega)]
  exact h i h1 h2

/-! ### Sift-up -/

def UpInv (g : ℕ → ℕ) (sz x : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ sz ∧ (∀ i, 2 ≤ i → i ≤ sz → i ≠ x → g (i / 2) ≤ g i) ∧
  (∀ i, 2 ≤ i → i ≤ sz → i / 2 = x → 2 ≤ x → g (x / 2) ≤ g i)

theorem upInv_start (g : ℕ → ℕ) (sz : ℕ) (h : IsHeap g sz) : UpInv g (sz + 1) (sz + 1) := by
  refine ⟨by omega, le_rfl, ?_, ?_⟩
  · intro i h1 h2 h3; exact h i h1 (by omega)
  · intro i h1 h2 h3; omega

theorem upInv_step (g : ℕ → ℕ) (sz x : ℕ) (h : UpInv g sz x) (hx : 2 ≤ x)
    (hlt : g x < g (x / 2)) : UpInv (swapF g x (x / 2)) sz (x / 2) := by
  obtain ⟨h1, h2, hA, hB⟩ := h
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro i hi1 hi2 hi3
    unfold swapF
    by_cases hix : i = x
    · subst hix
      rw [if_neg (by omega), if_pos rfl, if_pos rfl]; omega
    · rw [if_neg hix, if_neg hi3]
      by_cases hcx : i / 2 = x
      · rw [if_pos hcx]; exact hB i hi1 hi2 hcx hx
      · rw [if_neg hcx]
        by_cases hcy : i / 2 = x / 2
        · rw [if_pos hcy]
          have := hA i hi1 hi2 hix
          rw [hcy] at this; omega
        · rw [if_neg hcy]; exact hA i hi1 hi2 hix
  · intro i hi1 hi2 hi3 hy
    unfold swapF
    rw [if_neg (by omega), if_neg (by omega)]
    have hyy := hA (x / 2) hy (by omega) (by omega)
    by_cases hix : i = x
    · subst hix; rw [if_pos rfl]; exact hyy
    · rw [if_neg hix, if_neg (by omega)]
      have := hA i hi1 hi2 hix
      rw [hi3] at this; omega

theorem upInv_end (g : ℕ → ℕ) (sz x : ℕ) (h : UpInv g sz x)
    (he : x = 1 ∨ g (x / 2) ≤ g x) : IsHeap g sz := by
  obtain ⟨h1, h2, hA, hB⟩ := h
  intro i hi1 hi2
  by_cases hix : i = x
  · subst hix; rcases he with he | he
    · omega
    · exact he
  · exact hA i hi1 hi2 hix

/-! ### Sift-down -/

def DownInv (g : ℕ → ℕ) (sz x : ℕ) : Prop :=
  1 ≤ x ∧ (∀ i, 2 ≤ i → i ≤ sz → i / 2 ≠ x → g (i / 2) ≤ g i) ∧
  (∀ i, 2 ≤ i → i ≤ sz → i / 2 = x → 2 ≤ x → g (x / 2) ≤ g i)

theorem downInv_start (g g' : ℕ → ℕ) (sz : ℕ) (h : IsHeap g sz)
    (he : ∀ i, 2 ≤ i → g' i = g i) : DownInv g' sz 1 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro i hi1 hi2 hi3
    rw [he i hi1, he (i / 2) (by omega)]; exact h i hi1 hi2
  · intro i _ _ _ h; omega

/-- The child chosen by the program: the right one if it is strictly lower. -/
theorem minChild (g : ℕ → ℕ) (sz x : ℕ) (hx : 2 * x ≤ sz) :
    let c := if 2 * x < sz ∧ g (2 * x + 1) < g (2 * x) then 2 * x + 1 else 2 * x
    c / 2 = x ∧ c ≤ sz ∧ ∀ i, i ≤ sz → i / 2 = x → g c ≤ g i := by
  intro c
  by_cases hc : 2 * x < sz ∧ g (2 * x + 1) < g (2 * x)
  · simp only [c, if_pos hc]
    refine ⟨by omega, by omega, ?_⟩
    intro i hi1 hi2
    rcases (show i = 2 * x ∨ i = 2 * x + 1 by omega) with rfl | rfl
    · omega
    · exact le_rfl
  · simp only [c, if_neg hc]
    refine ⟨by omega, by omega, ?_⟩
    intro i hi1 hi2
    rcases (show i = 2 * x ∨ i = 2 * x + 1 by omega) with rfl | rfl
    · exact le_rfl
    · omega

theorem downInv_step (g : ℕ → ℕ) (sz x c : ℕ) (h : DownInv g sz x) (hc : c / 2 = x)
    (hcs : c ≤ sz) (hmin : ∀ i, i ≤ sz → i / 2 = x → g c ≤ g i) (hlt : g c < g x) :
    DownInv (swapF g x c) sz c := by
  obtain ⟨h1, hA, hB⟩ := h
  have hcx : c ≠ x := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi1 hi2 hi3
    unfold swapF
    by_cases hic : i = c
    · subst hic
      rw [if_pos hc, if_neg hcx, if_pos rfl]; omega
    · by_cases hix : i = x
      · subst hix
        rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
        exact hB c (by omega) hcs hc (by omega)
      · rw [if_neg hix, if_neg hic, if_neg hi3]
        by_cases hpx : i / 2 = x
        · rw [if_pos hpx]; exact hmin i hi2 hpx
        · rw [if_neg hpx]; exact hA i hi1 hi2 hpx
  · intro i hi1 hi2 hi3 _
    unfold swapF
    rw [hc, if_pos rfl, if_neg (by omega), if_neg (by omega)]
    have := hA i hi1 hi2 (by omega)
    rw [hi3] at this; exact this

theorem downInv_end (g : ℕ → ℕ) (sz x : ℕ) (h : DownInv g sz x)
    (he : ∀ i, 2 ≤ i → i ≤ sz → i / 2 = x → g x ≤ g i) : IsHeap g sz := by
  obtain ⟨h1, hA, hB⟩ := h
  intro i hi1 hi2
  by_cases hp : i / 2 = x
  · rw [hp]; exact he i hi1 hi2 hp
  · exact hA i hi1 hi2 hp

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Heap

section -- Solutions.WIP_LM32H_Model
set_option autoImplicit false

namespace LawlerCompress.LM32H
open LawlerCompress.TardyJobs

/-! ### Merge sort with a comparator that is total only on distinct elements -/

theorem pairwise_merge' {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) :
    ∀ (l₁ l₂ : List α), (∀ a ∈ l₁, ∀ b ∈ l₂, le a b || le b a) →
      l₁.Pairwise (fun a b => le a b) → l₂.Pairwise (fun a b => le a b) →
      (List.merge l₁ l₂ le).Pairwise (fun a b => le a b)
  | [], l₂, _, _, h₂ => by simpa using h₂
  | x :: l₁, [], _, h₁, _ => by simpa using h₁
  | x :: l₁, y :: l₂, ht, h₁, h₂ => by
    rw [List.cons_merge_cons]
    split <;> rename_i h
    · apply List.Pairwise.cons
      · intro z hz
        rw [List.mem_merge, List.mem_cons] at hz
        rcases hz with (hz | rfl | hz)
        · exact List.rel_of_pairwise_cons h₁ hz
        · exact h
        · exact trans _ _ _ h (List.rel_of_pairwise_cons h₂ hz)
      · exact pairwise_merge' le trans l₁ (y :: l₂)
          (fun a ha b hb => ht a (List.mem_cons_of_mem _ ha) b hb) h₁.tail h₂
    · apply List.Pairwise.cons
      · intro z hz
        rw [List.mem_merge, List.mem_cons] at hz
        simp only [Bool.not_eq_true] at h
        have hyx : le y x := by
          have := ht x List.mem_cons_self y List.mem_cons_self
          simpa [h] using this
        rcases hz with (rfl | hz) | hz
        · exact hyx
        · exact trans _ _ _ hyx (List.rel_of_pairwise_cons h₁ hz)
        · exact List.rel_of_pairwise_cons h₂ hz
      · exact pairwise_merge' le trans (x :: l₁) l₂
          (fun a ha b hb => ht a ha b (List.mem_cons_of_mem _ hb)) h₁ h₂.tail
termination_by l₁ l₂ => l₁.length + l₂.length

theorem pairwise_mergeSort' {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, a ≠ b → le a b || le b a) :
    ∀ l : List α, l.Nodup → (l.mergeSort le).Pairwise (fun a b => le a b)
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: xs, hnd => by
    rw [List.mergeSort]
    have e := List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd (n := xs.length + 2) ⟨a :: b :: xs, rfl⟩
    have hnd' : ((List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).1.1 ++
        (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).2.1).Nodup := by
      rw [e]; exact hnd
    rw [List.nodup_append] at hnd'
    have : (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).1.1.length < xs.length + 1 + 1 := by
      simp [List.MergeSort.Internal.splitInTwo_fst]; omega
    have : (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).2.1.length < xs.length + 1 + 1 := by
      simp [List.MergeSort.Internal.splitInTwo_snd]; omega
    apply pairwise_merge' le trans
    · intro u hu w hw
      rw [List.mem_mergeSort] at hu hw
      exact total u w (hnd'.2.2 u hu w hw)
    · exact pairwise_mergeSort' le trans total _ hnd'.1
    · exact pairwise_mergeSort' le trans total _ hnd'.2.1
termination_by l => l.length

/-! ### Priority key -/

section
variable {m : ℕ} (I : TardyJobs.Instance m)

/-- Larger key = higher priority (weight, then index). -/
def keyF (j : Fin I.n) : ℕ := I.w j * I.n + j

theorem keyF_lt_iff (x y : Fin I.n) :
    keyF I x < keyF I y ↔ I.w x < I.w y ∨ (I.w x = I.w y ∧ x < y) := by
  unfold keyF
  have hx := x.2
  have hy := y.2
  rcases lt_trichotomy (I.w x) (I.w y) with h | h | h
  · simp only [h, true_or, iff_true]
    have : (I.w x + 1) * I.n ≤ I.w y * I.n := Nat.mul_le_mul_right _ h
    nlinarith
  · simp only [h, lt_irrefl, false_or, true_and, Fin.lt_def]
    omega
  · have : (I.w y + 1) * I.n ≤ I.w x * I.n := Nat.mul_le_mul_right _ h
    constructor
    · intro; nlinarith
    · rintro (h' | ⟨h', _⟩) <;> omega

theorem higher_iff (h j : Fin I.n) : higher I h j ↔ keyF I j < keyF I h := by
  rw [keyF_lt_iff]; unfold higher
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, h2⟩

theorem keyF_inj (x y : Fin I.n) (h : keyF I x = keyF I y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · have : keyF I x < keyF I y := (keyF_lt_iff I x y).2 (by
      rcases lt_trichotomy (I.w x) (I.w y) with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr ⟨h'', h'⟩
      · exfalso; unfold keyF at h
        have : (I.w y + 1) * I.n ≤ I.w x * I.n := Nat.mul_le_mul_right _ h''
        have := y.2; nlinarith)
    omega
  · exact h'
  · have : keyF I y < keyF I x := (keyF_lt_iff I y x).2 (by
      rcases lt_trichotomy (I.w y) (I.w x) with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr ⟨h'', h'⟩
      · exfalso; unfold keyF at h
        have : (I.w x + 1) * I.n ≤ I.w y * I.n := Nat.mul_le_mul_right _ h''
        have := x.2; nlinarith)
    omega

/-- The evicted job of `heapStep`. -/
def lowOf (h : Finset (Fin I.n)) (j : Fin I.n) : Fin I.n :=
  (((List.finRange I.n).filter (· ∈ h)).mergeSort (fun x y => decide (higher I y x))).headD j

theorem lowOf_spec (h : Finset (Fin I.n)) (j : Fin I.n) (hne : h.Nonempty) :
    lowOf I h j ∈ h ∧ ∀ y ∈ h, keyF I (lowOf I h j) ≤ keyF I y := by
  set L := (List.finRange I.n).filter (· ∈ h) with hL
  have hnd : L.Nodup := (List.nodup_finRange I.n).filter _
  have hmem : ∀ y, y ∈ L ↔ y ∈ h := by intro y; simp [hL]
  have hs := pairwise_mergeSort' (fun x y => decide (higher I y x))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq, higher_iff] at *; omega)
    (by
      intro a b hab
      simp only [Bool.or_eq_true, decide_eq_true_eq, higher_iff]
      rcases lt_trichotomy (keyF I a) (keyF I b) with h | h | h
      · exact Or.inl h
      · exact absurd (keyF_inj I a b h) hab
      · exact Or.inr h) L hnd
  obtain ⟨y0, hy0⟩ := hne
  have hne' : L.mergeSort (fun x y => decide (higher I y x)) ≠ [] := by
    intro he
    have : y0 ∈ L.mergeSort (fun x y => decide (higher I y x)) := by
      rw [List.mem_mergeSort, hmem]; exact hy0
    rw [he] at this; simp at this
  obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hne'
  have hlow : lowOf I h j = z := by
    unfold lowOf; rw [← hL, hz]; rfl
  rw [hlow]
  have hzL : ∀ u, u ∈ z :: zs ↔ u ∈ h := by
    intro u; rw [← hz, List.mem_mergeSort, hmem]
  refine ⟨(hzL z).1 List.mem_cons_self, ?_⟩
  intro y hy
  rw [hz] at hs
  rcases (List.mem_cons.1 ((hzL y).2 hy)) with rfl | hy'
  · exact le_rfl
  · have := List.rel_of_pairwise_cons hs hy'
    simp only [decide_eq_true_eq, higher_iff] at this
    omega

theorem lowOf_eq (h : Finset (Fin I.n)) (j x : Fin I.n) (hx : x ∈ h)
    (hmin : ∀ y ∈ h, keyF I x ≤ keyF I y) : lowOf I h j = x := by
  obtain ⟨h1, h2⟩ := lowOf_spec I h j ⟨x, hx⟩
  exact keyF_inj I _ _ (le_antisymm (h2 x hx) (hmin _ h1))

theorem heapStep_eq (p : ℕ) (s : Finset (Fin I.n) × (Fin I.n → ℕ)) (j : Fin I.n) :
    heapStep I p s j = if kappa I p < (insert j s.1).card then
      ((insert j s.1).erase (lowOf I (insert j s.1) j),
        Function.update s.2 (lowOf I (insert j s.1) j) (I.d j + 1))
    else (insert j s.1, s.2) := rfl

end

/-! ### Capacity test -/

theorem cap_iff (m p D c : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    m * (D / p) < c ↔ D < (c / m + (if 0 < c % m then 1 else 0)) * p := by
  have hdm := Nat.div_add_mod c m
  have hmlt := Nat.mod_lt c (show 0 < m by omega)
  rw [← Nat.div_lt_iff_lt_mul (by omega)]
  set f := D / p
  set q := c / m
  set r := c % m
  split_ifs with hr
  · constructor
    · intro h
      by_contra h'
      have : q + 1 ≤ f := by omega
      have : m * (q + 1) ≤ m * f := Nat.mul_le_mul_left m this
      nlinarith
    · intro h
      have : f ≤ q := by omega
      have : m * f ≤ m * q := Nat.mul_le_mul_left m this
      omega
  · have hr0 : r = 0 := by omega
    constructor
    · intro h
      by_contra h'
      have : q ≤ f := by omega
      have : m * q ≤ m * f := Nat.mul_le_mul_left m this
      omega
    · intro h
      have : f + 1 ≤ q := by omega
      have : m * (f + 1) ≤ m * q := Nat.mul_le_mul_left m this
      nlinarith

/-! ### Blocks of the sorted permutation -/

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def SortR (i j : Fin I.n) : Prop := I.p i < I.p j ∨ (I.p i = I.p j ∧ i < j)

theorem sorted_mono (π : List (Fin I.n)) (hs : π.Pairwise (SortR I)) (i i' : ℕ)
    (hi : i < π.length) (hi' : i' < π.length) (h : i ≤ i') : I.p π[i] ≤ I.p π[i'] := by
  rcases Nat.lt_or_ge i i' with h' | h'
  · have := List.pairwise_iff_getElem.1 hs i i' hi hi' h'
    rcases this with h1 | ⟨h1, _⟩ <;> omega
  · have : i = i' := by omega
    subst this; exact le_rfl

theorem mem_of_perm (π : List (Fin I.n)) (hl : π.length = I.n) (hnd : π.Nodup) (j : Fin I.n) :
    j ∈ π := by
  have : π.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnd, hl, Fintype.card_fin]
  rw [← List.mem_toFinset, this]; exact Finset.mem_univ j

theorem block_eq (π : List (Fin I.n)) (hl : π.length = I.n) (hnd : π.Nodup)
    (hs : π.Pairwise (SortR I)) (a b p0 : ℕ)
    (hlt : ∀ i (hi : i < π.length), i < a → I.p π[i] < p0)
    (heq : ∀ i (hi : i < π.length), a ≤ i → i < b → I.p π[i] = p0)
    (hgt : ∀ i (hi : i < π.length), b ≤ i → p0 < I.p π[i]) :
    (List.finRange I.n).filter (fun j => I.p j = p0) = (π.drop a).take (b - a) := by
  have h1 : π.filter (fun j => I.p j = p0) = (π.drop a).take (b - a) := by
    conv_lhs => rw [← List.take_append_drop a π, ← List.take_append_drop (b - a) (π.drop a)]
    rw [List.filter_append, List.filter_append]
    have e1 : (π.take a).filter (fun j => I.p j = p0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.getElem_take]
      simp only [List.length_take] at hi
      have := hlt i (by omega) (by omega)
      simp only [decide_eq_true_eq]; omega
    have e2 : ((π.drop a).take (b - a)).filter (fun j => I.p j = p0) =
        (π.drop a).take (b - a) := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.getElem_take, List.getElem_drop]
      simp only [List.length_take, List.length_drop] at hi
      simp only [decide_eq_true_eq]
      exact heq (a + i) (by omega) (by omega) (by omega)
    have e3 : ((π.drop a).drop (b - a)).filter (fun j => I.p j = p0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.getElem_drop, List.getElem_drop]
      simp only [List.length_drop] at hi
      have := hgt (a + (b - a + i)) (by omega) (by omega)
      simp only [decide_eq_true_eq]; omega
    rw [e1, e2, e3]; simp
  rw [← h1]
  apply List.Perm.eq_of_pairwise (le := fun x y => x < y)
  · intro x y _ _ h h'; exact absurd (lt_trans h h') (lt_irrefl _)
  · exact (List.pairwise_lt_finRange I.n).filter _
  · rw [List.pairwise_filter]
    refine hs.imp ?_
    intro x y hxy hx hy
    simp only [decide_eq_true_eq] at hx hy
    rcases hxy with h | ⟨_, h⟩
    · omega
    · exact h
  · rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (hnd.filter _)]
    intro j
    simp [mem_of_perm I π hl hnd j]

theorem heapEndpoints_eq (j : Fin I.n) :
    heapEndpoints I j =
      (let s := ((List.finRange I.n).filter (fun j' => I.p j' = I.p j)).reverse.foldl
          (heapStep I (I.p j)) (∅, fun j => I.d j + 1)
       if j ∈ s.1 then I.p j else s.2 j) := rfl

end

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Model

section -- Solutions.WIP_LM32H_Rules
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Loop rule where a round may consume several units of the variant. -/
theorem ends_whileV {c : Cond} {s : Stmt} {Q : State → Prop} (Inv : ℕ → State → Prop) (b : ℕ)
    (hstep : ∀ r σ, Inv r σ → c.Safe lim σ ∧
      (c.Holds σ → ∃ r', r' < r ∧ Ends lim P d s σ ((r - r') * b) (Inv r')) ∧
      (¬ c.Holds σ → Q σ)) :
    ∀ r σ, Inv r σ → Ends lim P d (.while c s) σ (r * (c.cost + 1 + b) + c.cost + 1) Q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro σ hI
    obtain ⟨hs, ht, hf⟩ := hstep r σ hI
    by_cases hh : c.Holds σ
    · obtain ⟨r', hr', σ', k, hE, hk, hI'⟩ := ht hh
      obtain ⟨σ'', k', hE', hk', hq⟩ := ih r' hr' σ' hI'
      refine ⟨σ'', _, Exec.whileTrue hs hh hE hE', ?_, hq⟩
      obtain ⟨e, rfl⟩ : ∃ e, r = r' + e + 1 := ⟨r - r' - 1, by omega⟩
      have h1 : (r' + e + 1 - r') * b = (e + 1) * b := by congr 1; omega
      rw [h1] at hk
      have : (r' + e + 1) * (c.cost + 1 + b) = r' * (c.cost + 1 + b) + (e + 1) * b +
          (e + 1) * (c.cost + 1) := by ring
      nlinarith
    · exact ⟨σ, _, Exec.whileFalse hs hh, by nlinarith, hf hh⟩

theorem ends_seqSkip {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) : Ends lim P d (.seq s .skip) σ T Q :=
  ends_seqB T h (fun _ h' => ends_skip h') le_rfl

/-- Standing hypotheses of the heap phase. -/
structure Ok {m : ℕ} (I : TardyJobs.Instance m) (lim : Limits) : Prop where
  hm : 1 ≤ m
  hn : 1 ≤ I.n
  hw : (lim.space : ℤ) ≤ lim.word
  hw2 : ((wordBase I : ℤ) ^ 2) ≤ lim.word
  hsp : header I + 16 + 5 * I.n + 2 ≤ lim.space

section
variable {m : ℕ} {I : TardyJobs.Instance m}

theorem Ok.space (h : Ok I lim) : 20 + 8 * I.n ≤ lim.space := by
  have := h.hsp; unfold header at this; omega

theorem Ok.W (h : Ok I lim) : (wordBase I : ℤ) ≤ lim.word := by
  have := h.hw2
  have h1 : (1 : ℤ) ≤ wordBase I := by unfold wordBase; omega
  nlinarith

theorem Ok.mn (h : Ok I lim) : (m : ℤ) + I.n + dmax I + 2 ≤ lim.word := by
  have := h.W; unfold wordBase at this; push_cast at this
  have : (0 : ℤ) ≤ totalWeight I := by positivity
  omega

theorem Ok.nd (h : Ok I lim) : ((I.n : ℤ) + 1) * ((dmax I : ℤ) + 1) ≤ lim.word := by
  have := h.hw2
  have h1 : ((I.n : ℤ) + 1) ≤ wordBase I := by unfold wordBase; push_cast; omega
  have h2 : ((dmax I : ℤ) + 1) ≤ wordBase I := by unfold wordBase; push_cast; omega
  nlinarith

theorem Ok.w (h : Ok I lim) (j : Fin I.n) : (I.w j : ℤ) ≤ lim.word := by
  have := h.W
  have : I.w j ≤ totalWeight I := by
    unfold totalWeight
    exact Finset.single_le_sum (f := I.w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold wordBase at *; push_cast at *; omega

theorem Ok.pd (_h : Ok I lim) (j : Fin I.n) : (I.p j : ℤ) ≤ dmax I := by
  have := le_trans (I.p_le_d j) (dmax_ge I j); exact_mod_cast this

theorem Ok.dd (_h : Ok I lim) (j : Fin I.n) : (I.d j : ℤ) ≤ dmax I := by
  exact_mod_cast dmax_ge I j

end

/-- The job records in memory. -/
def JobMem {m : ℕ} (I : TardyJobs.Instance m) (μ : ℕ → ℤ) : Prop :=
  ∀ j : Fin I.n, μ (2 + 3 * j) = I.p j ∧ μ (2 + 3 * j + 1) = I.d j ∧ μ (2 + 3 * j + 2) = I.w j

theorem jobMem_of {m : ℕ} (I : TardyJobs.Instance m) (μ : ℕ → ℤ)
    (h : ∀ a < header I, μ a = memOf (encode I) a) : JobMem I μ := by
  intro j
  have hj := j.2
  have hh : header I = 2 + 3 * I.n := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h _ (by omega)]; have := memOf_encode_p I j; simpa using this
  · rw [h _ (by omega)]; exact memOf_encode_d I j
  · rw [h _ (by omega)]; exact memOf_encode_w I j

theorem jobField_cost (f : ℕ) (e : Expr) : (jobField f e).cost = e.cost + 7 := by
  simp [jobField]; omega

theorem jobField_val (f : ℕ) (e : Expr) (σ : State) (j : ℕ) (h : e.val σ = (j : ℤ)) :
    (jobField f e).val σ = σ.mem (2 + 3 * j + f) := by
  simp only [jobField, Expr.val, Op.eval, h]
  congr 1

theorem jobField_safe {m : ℕ} {I : TardyJobs.Instance m} (hok : Ok I lim) (f : ℕ) (e : Expr)
    (σ : State) (j : ℕ) (hj : j < I.n) (hf : f < 3) (hs : e.Safe lim σ) (h : e.val σ = (j : ℤ)) :
    (jobField f e).Safe lim σ := by
  have := hok.space; have := hok.hw
  simp only [jobField, Expr.Safe, Expr.val, Op.eval, h, Limits.Addr, abs_le]
  and_intros
  all_goals first | exact hs | (push_cast; omega)

theorem ifLower_eq (x y : Expr) (yes no : Stmt) : ifLower x y yes no =
    .ite (jobField 2 x <' jobField 2 y) yes
      (.ite (jobField 2 x =' jobField 2 y) (.ite (x <' y) yes no) no) := rfl

theorem ends_ifLower {m : ℕ} {I : TardyJobs.Instance m} (hok : Ok I lim) {σ : State}
    {x y : Expr} {yes no : Stmt} {Q : State → Prop} {T : ℕ}
    (jx jy : Fin I.n) (hxs : x.Safe lim σ) (hys : y.Safe lim σ)
    (hxv : x.val σ = ((jx : ℕ) : ℤ)) (hyv : y.val σ = ((jy : ℕ) : ℤ)) (hmem : JobMem I σ.mem)
    (hT : 3 * (x.cost + y.cost) + 40 ≤ T)
    (h1 : keyF I jx < keyF I jy → Ends lim P d yes σ (T - (3 * (x.cost + y.cost) + 40)) Q)
    (h2 : ¬ keyF I jx < keyF I jy → Ends lim P d no σ (T - (3 * (x.cost + y.cost) + 40)) Q) :
    Ends lim P d (ifLower x y yes no) σ T Q := by
  have sx := jobField_safe hok 2 x σ jx jx.2 (by omega) hxs hxv
  have sy := jobField_safe hok 2 y σ jy jy.2 (by omega) hys hyv
  have vx := jobField_val 2 x σ jx hxv
  have vy := jobField_val 2 y σ jy hyv
  rw [(hmem jx).2.2] at vx
  rw [(hmem jy).2.2] at vy
  have hk := keyF_lt_iff I jx jy
  rw [ifLower_eq]
  have c1 : (jobField 2 x).cost = x.cost + 7 := jobField_cost 2 x
  have c2 : (jobField 2 y).cost = y.cost + 7 := jobField_cost 2 y
  refine ends_iteB ⟨sx, sy⟩ (by simp only [Cond.cost]; omega) ?_ ?_
  · intro hc
    simp only [Cond.Holds, vx, vy] at hc
    exact ends_mono (h1 (hk.2 (Or.inl (by exact_mod_cast hc)))) (by simp only [Cond.cost]; omega)
      (fun _ h => h)
  · intro hc
    simp only [Cond.Holds, vx, vy] at hc
    refine ends_iteB ⟨sx, sy⟩ (by simp only [Cond.cost]; omega) ?_ ?_
    · intro hc'
      simp only [Cond.Holds, vx, vy] at hc'
      refine ends_iteB ⟨hxs, hys⟩ (by simp only [Cond.cost]; omega) ?_ ?_
      · intro hc''
        simp only [Cond.Holds, hxv, hyv] at hc''
        exact ends_mono (h1 (hk.2 (Or.inr ⟨by exact_mod_cast hc',
          by rw [Fin.lt_def]; exact_mod_cast hc''⟩))) (by simp only [Cond.cost]; omega)
          (fun _ h => h)
      · intro hc''
        simp only [Cond.Holds, hxv, hyv] at hc''
        refine ends_mono (h2 (fun h => ?_)) (by simp only [Cond.cost]; omega) (fun _ h => h)
        rcases hk.1 h with h' | ⟨_, h'⟩
        · exact hc (by exact_mod_cast h')
        · exact hc'' (by rw [Fin.lt_def] at h'; exact_mod_cast h')
    · intro hc'
      simp only [Cond.Holds, vx, vy] at hc'
      refine ends_mono (h2 (fun h => ?_)) (by simp only [Cond.cost]; omega) (fun _ h => h)
      rcases hk.1 h with h' | ⟨h', _⟩
      · exact hc (by exact_mod_cast h')
      · exact hc' (by exact_mod_cast h')

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Rules

section -- Solutions.WIP_LM32H_Cells
set_option autoImplicit false

namespace LawlerCompress.LM32H
open LawlerCompress.TardyJobs

section
variable {m : ℕ} (I : TardyJobs.Instance m)

/-- Key of a job stored as an integer. -/
def keyZ (z : ℤ) : ℕ := if h : z.toNat < I.n then keyF I ⟨z.toNat, h⟩ else 0

theorem keyZ_fin (j : Fin I.n) : keyZ I ((j : ℕ) : ℤ) = keyF I j := by
  unfold keyZ
  rw [dif_pos (by simp)]
  congr 1

/-- The heap cells `1..sz` hold exactly the jobs of `S`, without repetition. -/
def HeapAt (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ sz → 0 ≤ c i ∧ c i < I.n) ∧
  (∀ i i', 1 ≤ i → i ≤ sz → 1 ≤ i' → i' ≤ sz → c i = c i' → i = i') ∧
  (∀ j : Fin I.n, j ∈ S ↔ ∃ i, 1 ≤ i ∧ i ≤ sz ∧ c i = ((j : ℕ) : ℤ)) ∧
  S.card = sz

def kc (c : ℕ → ℤ) : ℕ → ℕ := fun i => keyZ I (c i)

theorem kc_swap (c : ℕ → ℤ) (x y : ℕ) : kc I (swapF c x y) = swapF (kc I c) x y := by
  unfold kc; exact swapF_comp (keyZ I) c x y

theorem kc_update (c : ℕ → ℤ) (i : ℕ) (v : ℤ) :
    kc I (Function.update c i v) = Function.update (kc I c) i (keyZ I v) := by
  funext t; unfold kc; by_cases h : t = i
  · subst h; simp
  · simp [h]

theorem heapAt_swap (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (x y : ℕ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ sz) (hy1 : 1 ≤ y) (hy2 : y ≤ sz) (h : HeapAt I sz S c) :
    HeapAt I sz S (swapF c x y) := by
  obtain ⟨hv, hi, hr, hc⟩ := h
  refine ⟨?_, ?_, ?_, hc⟩
  · intro i h1 h2; unfold swapF
    split_ifs
    · exact hv y hy1 hy2
    · exact hv x hx1 hx2
    · exact hv i h1 h2
  · intro i i' h1 h2 h3 h4 he; unfold swapF at he
    split_ifs at he <;>
      first | omega | (have := hi _ _ (by omega) (by omega) (by omega) (by omega) he; omega)
  · intro j; rw [hr j]
    constructor
    · rintro ⟨i, h1, h2, he⟩
      by_cases hix : i = x
      · subst hix; refine ⟨y, hy1, hy2, ?_⟩; unfold swapF
        by_cases hyx : y = i
        · subst hyx; simp [he]
        · rw [if_neg hyx, if_pos rfl, he]
      · by_cases hiy : i = y
        · subst hiy; refine ⟨x, hx1, hx2, ?_⟩; unfold swapF; rw [if_pos rfl, he]
        · refine ⟨i, h1, h2, ?_⟩; unfold swapF; rw [if_neg hix, if_neg hiy, he]
    · rintro ⟨i, h1, h2, he⟩
      unfold swapF at he
      split_ifs at he
      · exact ⟨y, hy1, hy2, he⟩
      · exact ⟨x, hx1, hx2, he⟩
      · exact ⟨i, h1, h2, he⟩

theorem heapAt_insert (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (x : Fin I.n) (hx : x ∉ S)
    (h : HeapAt I sz S c) :
    HeapAt I (sz + 1) (insert x S) (Function.update c (sz + 1) ((x : ℕ) : ℤ)) := by
  obtain ⟨hv, hi, hr, hc⟩ := h
  have hxv : ∀ i, 1 ≤ i → i ≤ sz → c i ≠ ((x : ℕ) : ℤ) := by
    intro i h1 h2 he; exact hx ((hr x).2 ⟨i, h1, h2, he⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    by_cases hi' : i = sz + 1
    · subst hi'; simp
    · rw [Function.update_of_ne hi']; exact hv i h1 (by omega)
  · intro i i' h1 h2 h3 h4 he
    by_cases a1 : i = sz + 1 <;> by_cases a2 : i' = sz + 1
    · omega
    · subst a1; rw [Function.update_self, Function.update_of_ne a2] at he
      exact absurd he.symm (hxv i' h3 (by omega))
    · subst a2; rw [Function.update_self, Function.update_of_ne a1] at he
      exact absurd he (hxv i h1 (by omega))
    · rw [Function.update_of_ne a1, Function.update_of_ne a2] at he
      exact hi i i' h1 (by omega) h3 (by omega) he
  · intro j
    rw [Finset.mem_insert, hr j]
    constructor
    · rintro (rfl | ⟨i, h1, h2, he⟩)
      · exact ⟨sz + 1, by omega, le_rfl, by simp⟩
      · exact ⟨i, h1, by omega, by rw [Function.update_of_ne (by omega)]; exact he⟩
    · rintro ⟨i, h1, h2, he⟩
      by_cases hi' : i = sz + 1
      · subst hi'; rw [Function.update_self] at he
        left; ext; exact_mod_cast he.symm
      · rw [Function.update_of_ne hi'] at he
        exact Or.inr ⟨i, h1, by omega, he⟩
  · rw [Finset.card_insert_of_notMem hx, hc]

theorem heapAt_evict (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (r : Fin I.n) (hsz : 1 ≤ sz)
    (h1r : c 1 = ((r : ℕ) : ℤ)) (h : HeapAt I sz S c) :
    HeapAt I (sz - 1) (S.erase r) (Function.update c 1 (c sz)) := by
  obtain ⟨hv, hi, hr, hc⟩ := h
  have hrS : r ∈ S := (hr r).2 ⟨1, le_rfl, hsz, h1r⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    by_cases hi' : i = 1
    · subst hi'; rw [Function.update_self]; exact hv sz hsz le_rfl
    · rw [Function.update_of_ne hi']; exact hv i h1 (by omega)
  · intro i i' h1 h2 h3 h4 he
    by_cases a1 : i = 1 <;> by_cases a2 : i' = 1
    · omega
    · subst a1; rw [Function.update_self, Function.update_of_ne a2] at he
      have := hi _ _ hsz le_rfl h3 (by omega) he; omega
    · subst a2; rw [Function.update_self, Function.update_of_ne a1] at he
      have := hi _ _ h1 (by omega) hsz le_rfl he; omega
    · rw [Function.update_of_ne a1, Function.update_of_ne a2] at he
      exact hi i i' h1 (by omega) h3 (by omega) he
  · intro j
    rw [Finset.mem_erase, hr j]
    constructor
    · rintro ⟨hjr, i, h1, h2, he⟩
      have hi1 : i ≠ 1 := by
        rintro rfl; apply hjr; ext; rw [h1r] at he; exact_mod_cast he.symm
      by_cases his : i = sz
      · subst his
        exact ⟨1, le_rfl, by omega, by rw [Function.update_self]; exact he⟩
      · exact ⟨i, h1, by omega, by rw [Function.update_of_ne hi1]; exact he⟩
    · rintro ⟨i, h1, h2, he⟩
      by_cases hi' : i = 1
      · subst hi'; rw [Function.update_self] at he
        refine ⟨?_, sz, hsz, le_rfl, he⟩
        rintro rfl
        have := hi sz 1 hsz le_rfl le_rfl hsz (he.trans h1r.symm)
        omega
      · rw [Function.update_of_ne hi'] at he
        refine ⟨?_, i, h1, by omega, he⟩
        rintro rfl
        have := hi i 1 h1 (by omega) le_rfl hsz (he.trans h1r.symm)
        omega
  · rw [Finset.card_erase_of_mem hrS, hc]

theorem root_low (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (r : Fin I.n) (hsz : 1 ≤ sz)
    (h1r : c 1 = ((r : ℕ) : ℤ)) (h : HeapAt I sz S c) (hh : IsHeap (kc I c) sz) (j : Fin I.n) :
    lowOf I S j = r := by
  obtain ⟨hv, hi, hr, hc⟩ := h
  have hrS : r ∈ S := (hr r).2 ⟨1, le_rfl, hsz, h1r⟩
  apply lowOf_eq I S j r hrS
  intro y hy
  obtain ⟨i, h1, h2, he⟩ := (hr y).1 hy
  have := isHeap_root _ _ hh i h1 h2
  unfold kc at this
  rw [h1r, he, keyZ_fin, keyZ_fin] at this
  exact this

theorem heapAt_mem (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (h : HeapAt I sz S c)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ sz) : ∃ j : Fin I.n, c i = ((j : ℕ) : ℤ) := by
  obtain ⟨hv, -⟩ := h
  obtain ⟨a, b⟩ := hv i h1 h2
  exact ⟨⟨(c i).toNat, by omega⟩, by simp; omega⟩

end

/-! ### Cells in memory -/

def cellsOf (H : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun i => μ (H + i)

theorem cells_update_heap (H i : ℕ) (μ : ℕ → ℤ) (v : ℤ) :
    cellsOf H (Function.update μ (H + i) v) = Function.update (cellsOf H μ) i v := by
  funext t; unfold cellsOf
  by_cases h : t = i
  · subst h; simp
  · rw [Function.update_of_ne (by omega), Function.update_of_ne h]

theorem cells_update_low (H a : ℕ) (μ : ℕ → ℤ) (v : ℤ) (ha : a < H) :
    cellsOf H (Function.update μ a v) = cellsOf H μ := by
  funext t; unfold cellsOf; rw [Function.update_of_ne (by omega)]

theorem cells_swap (H x y : ℕ) (μ : ℕ → ℤ) :
    cellsOf H (Function.update (Function.update μ (H + y) (μ (H + x))) (H + x) (μ (H + y))) =
      swapF (cellsOf H μ) x y := by
  funext t; unfold cellsOf swapF
  by_cases h1 : t = x
  · subst h1; simp
  · rw [Function.update_of_ne (by omega), if_neg h1]
    by_cases h2 : t = y
    · subst h2; simp
    · rw [Function.update_of_ne (by omega), if_neg h2]

theorem cells_swap' (H x y : ℕ) (μ : ℕ → ℤ) :
    cellsOf H (Function.update (Function.update μ (H + x) (μ (H + y))) (H + y) (μ (H + x))) =
      swapF (cellsOf H μ) x y := by
  funext t; unfold cellsOf swapF
  by_cases h2 : t = y
  · subst h2
    by_cases h1 : t = x
    · subst h1; simp
    · simp [h1]
  · rw [Function.update_of_ne (by omega)]
    by_cases h1 : t = x
    · subst h1; simp
    · rw [Function.update_of_ne (by omega), if_neg h1, if_neg h2]

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Cells

section -- Solutions.WIP_LM32H_Up
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

@[simp] theorem toNat_natAdd (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

def siftUp : Stmt :=
  .while (v 19 =' k 1)
      (.ite (k 1 <' v 18) (statements [
          .set 20 (M (v 8 +' v 18)),
          ifLower (M (v 7 +' v 18)) (M (v 7 +' v 20))
            (statements [.set 21 (M (v 7 +' v 20)),
              .store (v 7 +' v 20) (M (v 7 +' v 18)),
              .store (v 7 +' v 18) (v 21), .set 18 (v 20)])
            (.set 19 (k 0))]) (.set 19 (k 0)))

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def UpLoop (H sz : ℕ) (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ x : ℕ, σ.loc 18 = x ∧ (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ.loc y = L0 y) ∧
    (∀ a, (a ≤ H ∨ H + sz < a) → σ.mem a = μ0 a) ∧ HeapAt I sz S (cellsOf H σ.mem) ∧
    ((σ.loc 19 = 1 ∧ UpInv (kc I (cellsOf H σ.mem)) sz x ∧ Nat.log 2 x + 1 ≤ r) ∨
     (σ.loc 19 = 0 ∧ IsHeap (kc I (cellsOf H σ.mem)) sz))

def UpPost (H sz : ℕ) (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ) (σ : State) : Prop :=
  (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ.loc y = L0 y) ∧
    (∀ a, (a ≤ H ∨ H + sz < a) → σ.mem a = μ0 a) ∧ HeapAt I sz S (cellsOf H σ.mem) ∧
    IsHeap (kc I (cellsOf H σ.mem)) sz

end

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem siftUp_spec {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (H Par sz : ℕ)
    (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ)
    (hPar : Par = H + I.n + 1) (hHsp : Par + I.n < lim.space) (hsz : sz ≤ I.n)
    (hHj : 2 + 3 * I.n ≤ H)
    (h7 : L0 7 = H) (h8 : L0 8 = Par) (hjm : JobMem I μ0)
    (hpar : ∀ i, 1 ≤ i → i ≤ I.n → μ0 (Par + i) = ((i / 2 : ℕ) : ℤ)) :
    ∀ r σ, UpLoop I H sz S L0 μ0 r σ →
      Ends lim P d siftUp σ (r * (3 + 1 + 100) + 3 + 1) (UpPost I H sz S L0 μ0) := by
  have hw := hok.hw
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.space; have := hok.hn; omega
  apply ends_while (UpLoop I H sz S L0 μ0) 100
  rintro r ⟨loc, μ⟩ ⟨x, l18, hloc, hfr, hheap, hcase⟩
  dsimp only at *
  have l7 : loc 7 = H := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega), h7]
  have l8 : loc 8 = Par := by rw [hloc 8 (by omega) (by omega) (by omega) (by omega), h8]
  have hjmμ : JobMem I μ := by
    intro j
    have := hjm j
    have hj := j.2
    rw [hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega))]
    exact this
  refine ⟨by simp <;> omega, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l19, hup, hr⟩ | ⟨l19, _⟩
    swap
    · rw [l19] at hc; simp at hc
    refine ⟨by omega, ?_⟩
    obtain ⟨hx1, hxs, -, -⟩ := id hup
    refine ends_iteB (by simp <;> omega) (by simp <;> omega) ?_ ?_
    · intro hc1
      simp only [Cond.Holds, Expr.val, l18] at hc1
      have hx2 : 2 ≤ x := by exact_mod_cast hc1
      simp only [statements_cons, statements_nil]
      have e1 : (Expr.val ⟨loc, μ⟩ (v 8 +' v 18)).toNat = Par + x := by
        simp [l8, l18]
      obtain ⟨y, hy⟩ : ∃ y, y = x / 2 := ⟨_, rfl⟩
      have hpx : μ (Par + x) = (y : ℤ) := by
        rw [hfr _ (Or.inr (by omega)), hy]; exact hpar x (by omega) (by omega)
      refine ends_setV ?_ (by simp <;> omega) ?_
      · simp [l8, l18, Limits.Addr, abs_le]; omega
      intro loc1 hloc1
      have m20 : loc1 20 = (y : ℤ) := by
        rw [hloc1, Function.update_self]; simp only [Expr.val] at e1 ⊢; rw [e1, hpx]
      have m18 : loc1 18 = x := by rw [hloc1, Function.update_of_ne (by omega), l18]
      have m7 : loc1 7 = H := by rw [hloc1, Function.update_of_ne (by omega), l7]
      obtain ⟨jx, hjx⟩ := heapAt_mem I sz S _ hheap x hx1 hxs
      obtain ⟨jy, hjy⟩ := heapAt_mem I sz S _ hheap y (by omega) (by omega)
      unfold cellsOf at hjx hjy
      refine ends_seqSkip <| ends_ifLower (σ := ⟨loc1, μ⟩) hok jx jy ?_ ?_ ?_ ?_ hjmμ ?_ ?_ ?_
      · simp [m7, m18, Limits.Addr, abs_le]; omega
      · simp [m7, m20, Limits.Addr, abs_le]; omega
      · simp only [Expr.val, Op.eval, m7, m18, toNat_natAdd]; exact hjx
      · simp only [Expr.val, Op.eval, m7, m20, toNat_natAdd]; exact hjy
      · simp
      · intro hlt
        refine ends_setV ?_ (by simp <;> omega) ?_
        · simp [m7, m20, Limits.Addr, abs_le]; omega
        intro loc2 hloc2
        have n20 : loc2 20 = (y : ℤ) := by
          rw [hloc2, Function.update_of_ne (by omega), m20]
        have n18 : loc2 18 = x := by rw [hloc2, Function.update_of_ne (by omega), m18]
        have n7 : loc2 7 = H := by rw [hloc2, Function.update_of_ne (by omega), m7]
        have n21 : loc2 21 = μ (H + y) := by
          rw [hloc2, Function.update_self]; simp [m7, m20]
        refine ends_storeV ?_ ?_ ?_ (by simp <;> omega) ?_
        · simp [n7, n20, abs_le]; omega
        · simp [n7, n18, Limits.Addr, abs_le]; omega
        · simp [n7, n20, Limits.Addr]; omega
        intro μ1 hμ1
        refine ends_storeV ?_ (by simp <;> omega) ?_ (by simp <;> omega) ?_
        · simp [n7, n18, abs_le]; omega
        · simp [n7, n18, Limits.Addr]; omega
        intro μ2 hμ2
        refine ends_setB (by simp <;> omega) (by simp <;> omega) ?_
        refine ends_skip ⟨y, ?_, ?_, ?_, ?_, ?_⟩
        · simp [n20]
        · intro z h1 h2 h3 h4
          dsimp only
          rw [Function.update_of_ne h1, hloc2, Function.update_of_ne h4, hloc1,
            Function.update_of_ne h3]
          exact hloc z h1 h2 h3 h4
        · have hμ2' : μ2 = Function.update (Function.update μ (H + y) (μ (H + x)))
              (H + x) (μ (H + y)) := by
            rw [hμ2, hμ1]; simp [n7, n18, n20, n21]
          intro a ha
          dsimp only
          rw [hμ2', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hfr a ha
        · have : cellsOf H μ2 = swapF (cellsOf H μ) x y := by
            rw [← cells_swap, hμ2, hμ1]; simp [n7, n18, n20, n21]
          dsimp only
          rw [this]
          exact heapAt_swap I sz S _ x y hx1 hxs (by omega) (by omega) hheap
        · left
          have : cellsOf H μ2 = swapF (cellsOf H μ) x y := by
            rw [← cells_swap, hμ2, hμ1]; simp [n7, n18, n20, n21]
          dsimp only
          rw [this, kc_swap, hy]
          refine ⟨by simp [hloc2, hloc1, l19], upInv_step _ sz x hup hx2 ?_, ?_⟩
          · unfold kc cellsOf; rw [hjx, ← hy, hjy, keyZ_fin, keyZ_fin]; exact hlt
          · rw [Nat.log_div_base]
            have : 1 ≤ Nat.log 2 x := Nat.log_pos (by norm_num) hx2
            omega
      · intro hge
        refine ends_set (by simp <;> omega) (by simp <;> omega) ?_
        refine ⟨x, ?_, ?_, hfr, hheap, Or.inr ⟨by simp, ?_⟩⟩
        · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 19 by omega)]; exact m18
        · intro y h1 h2 h3 h4
          simp only [Function.update_of_ne h2]
          rw [hloc1, Function.update_of_ne h3]
          exact hloc y h1 h2 h3 h4
        · refine upInv_end _ sz x hup (Or.inr ?_)
          unfold kc cellsOf; dsimp only; rw [← hy, hjx, hjy, keyZ_fin, keyZ_fin]; omega
    · intro hc1
      simp only [Cond.Holds, Expr.val, l18] at hc1
      have hx : x = 1 := by push_cast at hc1; omega
      refine ends_set (by simp <;> omega) (by simp <;> omega) ?_
      refine ⟨x, ?_, ?_, hfr, hheap, Or.inr ⟨by simp, ?_⟩⟩
      · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 19 by omega)]; exact l18
      · intro y h1 h2 h3 h4
        simp only [Function.update_of_ne h2]
        exact hloc y h1 h2 h3 h4
      · exact upInv_end _ sz x hup (Or.inl hx)
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l19, -⟩ | ⟨l19, hh⟩
    · exact absurd l19 (by simpa using hc)
    · exact ⟨hloc, hfr, hheap, hh⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Up

section -- Solutions.WIP_LM32H_Down
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

def siftDown : Stmt :=
  .while (v 19 =' k 1) (statements [
          .set 20 (k 2 *' v 18),
          .ite (v 20 ≤' v 13) (statements [
            .ite (v 20 <' v 13)
              (ifLower (M (v 7 +' v 20 +' k 1)) (M (v 7 +' v 20)) (increment 20) .skip) .skip,
            ifLower (M (v 7 +' v 20)) (M (v 7 +' v 18))
              (statements [.set 21 (M (v 7 +' v 18)),
                .store (v 7 +' v 18) (M (v 7 +' v 20)),
                .store (v 7 +' v 20) (v 21), .set 18 (v 20)])
              (.set 19 (k 0))]) (.set 19 (k 0))])

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def DownLoop (H sz : ℕ) (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ x : ℕ, σ.loc 18 = x ∧ (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ.loc y = L0 y) ∧
    (∀ a, (a ≤ H ∨ H + sz < a) → σ.mem a = μ0 a) ∧ HeapAt I sz S (cellsOf H σ.mem) ∧
    ((σ.loc 19 = 1 ∧ DownInv (kc I (cellsOf H σ.mem)) sz x ∧ x ≤ max sz 1 ∧
        Nat.log 2 sz + 1 ≤ r + Nat.log 2 x) ∨
     (σ.loc 19 = 0 ∧ IsHeap (kc I (cellsOf H σ.mem)) sz))

end

theorem log_child (x c : ℕ) (hx : 1 ≤ x) (hc : c / 2 = x) : Nat.log 2 c = Nat.log 2 x + 1 := by
  have h1 := Nat.log_div_base 2 c
  rw [hc] at h1
  have : 1 ≤ Nat.log 2 c := Nat.log_pos (by norm_num) (by omega)
  omega

variable {lim : Limits} {P : Program} {d : ℕ}

theorem siftDown_spec {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (H Par sz : ℕ)
    (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ)
    (hPar : Par = H + I.n + 1) (hHsp : Par + I.n < lim.space) (hsz : sz ≤ I.n)
    (hHj : 2 + 3 * I.n ≤ H)
    (h7 : L0 7 = H) (h13 : L0 13 = sz) (hjm : JobMem I μ0) :
    ∀ r σ, DownLoop I H sz S L0 μ0 r σ →
      Ends lim P d siftDown σ (r * (3 + 1 + 200) + 3 + 1) (UpPost I H sz S L0 μ0) := by
  have hw := hok.hw
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.space; have := hok.hn; omega
  apply ends_while (DownLoop I H sz S L0 μ0) 200
  rintro r ⟨loc, μ⟩ ⟨x, l18, hloc, hfr, hheap, hcase⟩
  dsimp only at *
  have l7 : loc 7 = H := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega), h7]
  have l13 : loc 13 = sz := by rw [hloc 13 (by omega) (by omega) (by omega) (by omega), h13]
  have hjmμ : JobMem I μ := by
    intro j
    have := hjm j
    have hj := j.2
    rw [hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega))]
    exact this
  refine ⟨by simp <;> omega, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l19, hdn, hxm, hr⟩ | ⟨l19, _⟩
    swap
    · rw [l19] at hc; simp at hc
    have hx1 : 1 ≤ x := hdn.1
    have hr0 : 0 < r := by
      by_contra h0
      have h1 : Nat.log 2 x ≤ Nat.log 2 (max sz 1) := Nat.log_mono_right hxm
      have h2 : Nat.log 2 (max sz 1) = Nat.log 2 sz := by
        rcases Nat.eq_zero_or_pos sz with h | h
        · subst h; simp
        · rw [max_eq_left h]
      omega
    refine ⟨hr0, ?_⟩
    simp only [statements_cons, statements_nil]
    refine ends_setV ?_ (by simp <;> omega) ?_
    · simp [l18, abs_le]; omega
    intro loc1 hloc1
    have m20 : loc1 20 = ((2 * x : ℕ) : ℤ) := by rw [hloc1]; simp [l18]
    have mo : ∀ y, y ≠ 20 → loc1 y = loc y := by
      intro y hy; rw [hloc1, Function.update_of_ne hy]
    have m18 : loc1 18 = x := by rw [mo 18 (by omega), l18]
    have m7 : loc1 7 = H := by rw [mo 7 (by omega), l7]
    have m13 : loc1 13 = sz := by rw [mo 13 (by omega), l13]
    have m19 : loc1 19 = 1 := by rw [mo 19 (by omega), l19]
    set g := kc I (cellsOf H μ) with hg
    refine ends_seqSkip <| ends_iteB (by simp [m13, m20, abs_le]; omega) (by simp) ?_ ?_
    · intro hc1
      simp only [Cond.le, Cond.Holds, Expr.val, Op.eval, m20, m13] at hc1
      have h2x : 2 * x ≤ sz := by push_cast at hc1; omega
      obtain ⟨hcx, hcs, hmin⟩ := minChild g sz x h2x
      set c := if 2 * x < sz ∧ g (2 * x + 1) < g (2 * x) then 2 * x + 1 else 2 * x with hcdef
      obtain ⟨jx, hjx⟩ := heapAt_mem I sz S _ hheap x hx1 (by omega)
      obtain ⟨j2, hj2⟩ := heapAt_mem I sz S _ hheap (2 * x) (by omega) h2x
      unfold cellsOf at hjx hj2
      refine ends_seqB 100 (R := fun σ => σ.mem = μ ∧ σ.loc 20 = (c : ℤ) ∧
          ∀ y, y ≠ 20 → σ.loc y = loc1 y) ?_ ?_ (by simp <;> omega)
      · refine ends_iteB (by simp) (by simp <;> omega) ?_ ?_
        · intro hc2
          simp only [Cond.Holds, Expr.val, m20, m13] at hc2
          have h2x' : 2 * x < sz := by push_cast at hc2; omega
          obtain ⟨j3, hj3⟩ := heapAt_mem I sz S _ hheap (2 * x + 1) (by omega) (by omega)
          unfold cellsOf at hj3
          refine ends_ifLower (σ := ⟨loc1, μ⟩) hok j3 j2 ?_ ?_ ?_ ?_ hjmμ ?_ ?_ ?_
          · simp [m7, m20, Limits.Addr, abs_le]; omega
          · simp [m7, m20, Limits.Addr, abs_le]; omega
          · simp only [Expr.val, Op.eval, m7, m20]
            rw [show ((H : ℤ) + ((2 * x : ℕ) : ℤ) + ((1 : ℕ) : ℤ)).toNat = H + (2 * x + 1) by omega]
            exact hj3
          · simp only [Expr.val, Op.eval, m7, m20, toNat_natAdd]; exact hj2
          · simp
          · intro hlt
            have hlt' : g (2 * x + 1) < g (2 * x) := by
              rw [hg]; unfold kc cellsOf; rw [hj3, hj2, keyZ_fin, keyZ_fin]; exact hlt
            have hcv : c = 2 * x + 1 := by rw [hcdef, if_pos ⟨h2x', hlt'⟩]
            refine ends_set (by simp [m20, abs_le]; omega) (by simp <;> omega) ⟨rfl, ?_, ?_⟩
            · simp [m20, hcv]
            · intro y hy; simp [Function.update_of_ne hy]
          · intro hge
            have hcv : c = 2 * x := by
              rw [hcdef, if_neg]
              rintro ⟨-, h⟩
              rw [hg] at h; unfold kc cellsOf at h; rw [hj3, hj2, keyZ_fin, keyZ_fin] at h
              exact hge h
            exact ends_skip ⟨rfl, by dsimp only; rw [m20, hcv], fun _ _ => rfl⟩
        · intro hc2
          simp only [Cond.Holds, Expr.val, m20, m13] at hc2
          have hcv : c = 2 * x := by
            rw [hcdef, if_neg]; rintro ⟨h, -⟩; push_cast at hc2; omega
          exact ends_skip ⟨rfl, by dsimp only; rw [m20, hcv], fun _ _ => rfl⟩
      · rintro ⟨loc2, μ'⟩ ⟨hμ', n20, n_o⟩
        dsimp only at hμ' n20 n_o
        subst μ'
        have n18 : loc2 18 = x := by rw [n_o 18 (by omega), m18]
        have n7 : loc2 7 = H := by rw [n_o 7 (by omega), m7]
        obtain ⟨jc, hjc⟩ := heapAt_mem I sz S _ hheap c (by omega) hcs
        unfold cellsOf at hjc
        refine ends_seqSkip <| ends_ifLower (σ := ⟨loc2, μ⟩) hok jc jx ?_ ?_ ?_ ?_ hjmμ ?_ ?_ ?_
        · simp [n7, n20, Limits.Addr, abs_le]; omega
        · simp [n7, n18, Limits.Addr, abs_le]; omega
        · simp only [Expr.val, Op.eval, n7, n20, toNat_natAdd]; exact hjc
        · simp only [Expr.val, Op.eval, n7, n18, toNat_natAdd]; exact hjx
        · simp
        · intro hlt
          refine ends_setV ?_ (by simp <;> omega) ?_
          · simp [n7, n18, Limits.Addr, abs_le]; omega
          intro loc3 hloc3
          have p20 : loc3 20 = (c : ℤ) := by rw [hloc3, Function.update_of_ne (by omega), n20]
          have p18 : loc3 18 = x := by rw [hloc3, Function.update_of_ne (by omega), n18]
          have p7 : loc3 7 = H := by rw [hloc3, Function.update_of_ne (by omega), n7]
          have p21 : loc3 21 = μ (H + x) := by
            rw [hloc3, Function.update_self]; simp [n7, n18]
          refine ends_storeV ?_ ?_ ?_ (by simp <;> omega) ?_
          · simp [p7, p18, abs_le]; omega
          · simp [p7, p20, Limits.Addr, abs_le]; omega
          · simp [p7, p18, Limits.Addr]; omega
          intro μ1 hμ1
          refine ends_storeV ?_ (by simp <;> omega) ?_ (by simp <;> omega) ?_
          · simp [p7, p20, abs_le]; omega
          · simp [p7, p20, Limits.Addr]; omega
          intro μ2 hμ2
          have hμ2' : μ2 = Function.update (Function.update μ (H + x) (μ (H + c)))
              (H + c) (μ (H + x)) := by
            rw [hμ2, hμ1]; simp [p7, p18, p20, p21]
          have hcell : cellsOf H μ2 = swapF (cellsOf H μ) x c := by
            rw [hμ2']; exact cells_swap' H x c μ
          refine ends_setB (by simp <;> omega) (by simp <;> omega) ?_
          refine ends_skip ⟨c, ?_, ?_, ?_, ?_, ?_⟩
          · simp [p20]
          · intro z h1 h2 h3 h4
            dsimp only
            rw [Function.update_of_ne h1, hloc3, Function.update_of_ne h4, n_o z h3,
              mo z h3]
            exact hloc z h1 h2 h3 h4
          · intro a ha
            dsimp only
            rw [hμ2', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hfr a ha
          · dsimp only
            rw [hcell]
            exact heapAt_swap I sz S _ x c hx1 (by omega) (by omega) hcs hheap
          · left
            dsimp only
            rw [hcell, kc_swap, ← hg]
            refine ⟨by simp [hloc3, n_o, m19], downInv_step g sz x c hdn hcx hcs hmin ?_,
              by omega, ?_⟩
            · rw [hg]; unfold kc cellsOf; rw [hjc, hjx, keyZ_fin, keyZ_fin]; exact hlt
            · rw [log_child x c hx1 hcx]; omega
        · intro hge
          refine ends_set (by simp <;> omega) (by simp <;> omega) ?_
          refine ⟨x, ?_, ?_, hfr, hheap, Or.inr ⟨by simp, ?_⟩⟩
          · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 19 by omega)]; exact n18
          · intro z h1 h2 h3 h4
            simp only [Function.update_of_ne h2]
            rw [n_o z h3, mo z h3]
            exact hloc z h1 h2 h3 h4
          · refine downInv_end g sz x hdn ?_
            intro i hi1 hi2 hi3
            refine le_trans ?_ (hmin i hi2 hi3)
            rw [hg]; unfold kc cellsOf; rw [hjc, hjx, keyZ_fin, keyZ_fin]; omega
    · intro hc1
      simp only [Cond.le, Cond.Holds, Expr.val, Op.eval, m20, m13] at hc1
      have h2x : sz < 2 * x := by push_cast at hc1; omega
      refine ends_set (by simp <;> omega) (by simp <;> omega) ?_
      refine ⟨x, ?_, ?_, hfr, hheap, Or.inr ⟨by simp, ?_⟩⟩
      · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 19 by omega)]; exact m18
      · intro z h1 h2 h3 h4
        simp only [Function.update_of_ne h2]
        rw [mo z h3]
        exact hloc z h1 h2 h3 h4
      · refine downInv_end g sz x hdn ?_
        intro i hi1 hi2 hi3; omega
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l19, -⟩ | ⟨l19, hh⟩
    · exact absurd l19 (by simpa using hc)
    · exact ⟨hloc, hfr, hheap, hh⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Down

section -- Solutions.WIP_LM32H_JobDefs
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-! Program pieces of the heap phase. -/

def insL : List Stmt := [
  .set 16 (v 16 -' k 1), .set 17 (M (v 5 +' v 16)),
  increment 13, increment 15,
  .ite (v 15 =' v 1) (statements [increment 14, .set 15 (k 0)]) .skip,
  .store (v 7 +' v 13) (v 17), .set 18 (v 13),
  .set 19 (k 1), siftUp]

def evictL : List Stmt := [
  .set 18 (M (v 7 +' k 1)),
  .store (v 4 +' v 18) (jobField 1 (v 17) +' k 1),
  .store (v 7 +' k 1) (M (v 7 +' v 13)),
  .set 13 (v 13 -' k 1),
  .ite (v 15 =' k 0)
    (statements [.set 14 (v 14 -' k 1), .set 15 (v 1 -' k 1)])
    (.set 15 (v 15 -' k 1)),
  .set 18 (k 1), .set 19 (k 1), siftDown]

def capL : List Stmt := [
  .set 18 (v 14),
  .ite (k 0 <' v 15) (increment 18) .skip,
  .ite (v 9 <' v 18 *' v 11) (statements evictL) .skip]

def jobBody : Stmt := statements (insL ++ capL)

def scanLoop : Stmt :=
  .while (v 13 =' k 1)
      (.ite (v 12 <' v 2)
        (.ite (jobField 0 (M (v 5 +' v 12)) =' v 11) (increment 12) (.set 13 (k 0)))
        (.set 13 (k 0)))

def blockL : List Stmt := [
    .set 11 (jobField 0 (M (v 5 +' v 10))),
    .set 12 (v 10 +' k 1), .set 13 (k 1),
    scanLoop,
    .set 13 (k 0), .set 14 (k 0), .set 15 (k 0),
    .set 16 (v 12),
    .while (v 10 <' v 16) jobBody,
    .set 10 (v 12)]

theorem heapPhase_eq : heapPhase = [.set 10 (k 0), .while (v 10 <' v 2) (statements blockL),
    .set 0 (v 4)] := rfl

/-! State predicates. -/

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def Regs (loc : ℕ → ℤ) : Prop :=
  loc 1 = m ∧ loc 2 = I.n ∧ loc 4 = ((18 + 3 * I.n : ℕ) : ℤ) ∧
  loc 5 = ((18 + 4 * I.n : ℕ) : ℤ) ∧ loc 7 = ((18 + 6 * I.n : ℕ) : ℤ) ∧
  loc 8 = ((19 + 7 * I.n : ℕ) : ℤ) ∧ loc 9 = dmax I

theorem regs_update (loc : ℕ → ℤ) (x : ℕ) (w : ℤ) (h : Regs I loc) (hx : 10 ≤ x) :
    Regs I (Function.update loc x w) := by
  obtain ⟨h1, h2, h4, h5, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

theorem regs_congr (loc loc' : ℕ → ℤ) (h : Regs I loc) (he : ∀ y, y < 10 → loc' y = loc y) :
    Regs I loc' := by
  obtain ⟨h1, h2, h4, h5, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [he _ (by omega)] <;> assumption

/-- Memory outside the endpoint array and the heap. -/
def Fx (μB μ : ℕ → ℤ) : Prop :=
  ∀ a, (a < 18 + 3 * I.n ∨ (18 + 4 * I.n ≤ a ∧ a ≤ 18 + 6 * I.n) ∨ 18 + 7 * I.n < a) →
    μ a = μB a

def Static (π : List (Fin I.n)) (μ : ℕ → ℤ) : Prop :=
  JobMem I μ ∧ (∀ i (hi : i < π.length), μ (18 + 4 * I.n + i) = (((π[i]'hi : Fin I.n) : ℕ) : ℤ)) ∧
  (∀ i, 1 ≤ i → i ≤ I.n → μ (19 + 7 * I.n + i) = ((i / 2 : ℕ) : ℤ))

theorem static_of_fx (π : List (Fin I.n)) (hl : π.length = I.n) (μB μ : ℕ → ℤ)
    (hs : Static I π μB) (hf : Fx I μB μ) : Static I π μ := by
  obtain ⟨hj, hp, hq⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have := j.2
    rw [hf _ (Or.inl (by omega)), hf _ (Or.inl (by omega)), hf _ (Or.inl (by omega))]
    exact hj j
  · intro i hi
    rw [hf _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hp i hi
  · intro i h1 h2
    rw [hf _ (Or.inr (Or.inr (by omega)))]; exact hq i h1 h2

theorem fx_trans (μ1 μ2 μ3 : ℕ → ℤ) (h1 : Fx I μ1 μ2) (h2 : Fx I μ2 μ3) : Fx I μ1 μ3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

def sOf (p0 : ℕ) (L : List (Fin I.n)) (t : ℕ) : Finset (Fin I.n) × (Fin I.n → ℕ) :=
  (L.take t).foldl (heapStep I p0) (∅, fun j => I.d j + 1)

theorem sOf_zero (p0 : ℕ) (L : List (Fin I.n)) : sOf I p0 L 0 = (∅, fun j => I.d j + 1) := by
  simp [sOf]

theorem sOf_succ (p0 : ℕ) (L : List (Fin I.n)) (t : ℕ) (ht : t < L.length) :
    sOf I p0 L (t + 1) = heapStep I p0 (sOf I p0 L t) L[t] := by
  unfold sOf
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append]
  rfl

theorem sOf_full (p0 : ℕ) (L : List (Fin I.n)) :
    sOf I p0 L L.length = L.foldl (heapStep I p0) (∅, fun j => I.d j + 1) := by
  simp [sOf]

theorem notin_take (L : List (Fin I.n)) (hnd : L.Nodup) (t : ℕ) (ht : t < L.length) :
    L[t] ∉ L.take t := by
  have h := hnd.sublist (List.take_sublist (t + 1) L)
  rw [List.take_succ_eq_append_getElem ht, List.nodup_append] at h
  intro hm
  exact h.2.2 _ hm _ List.mem_cons_self rfl

theorem mem_take_succ (L : List (Fin I.n)) (t : ℕ) (ht : t < L.length) (j : Fin I.n) :
    j ∈ L.take (t + 1) ↔ j ∈ L.take t ∨ j = L[t] := by
  rw [List.take_succ_eq_append_getElem ht, List.mem_append, List.mem_singleton]

theorem card_le_n (S : Finset (Fin I.n)) : S.card ≤ I.n := by
  have := Finset.card_le_univ S; simpa using this

end

theorem dm_succ (sz m : ℕ) (hm : 1 ≤ m) :
    (sz % m + 1 = m → (sz + 1) / m = sz / m + 1 ∧ (sz + 1) % m = 0) ∧
    (sz % m + 1 ≠ m → (sz + 1) / m = sz / m ∧ (sz + 1) % m = sz % m + 1) := by
  have hdm := Nat.div_add_mod sz m
  have hlt := Nat.mod_lt sz (show 0 < m by omega)
  constructor
  · intro h
    rw [Nat.div_mod_unique (by omega)]
    constructor
    · rw [Nat.mul_add]; omega
    · omega
  · intro h
    rw [Nat.div_mod_unique (by omega)]
    constructor
    · omega
    · omega

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_JobDefs

section -- Solutions.WIP_LM32H_Insert
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem job_insert {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (loc μ : ℕ → ℤ)
    (u sz : ℕ) (S : Finset (Fin I.n)) (x : Fin I.n)
    (hR : Regs I loc) (l16 : loc 16 = u) (hu : 1 ≤ u) (hun : u ≤ I.n) (l13 : loc 13 = sz)
    (l14 : loc 14 = ((sz / m : ℕ) : ℤ)) (l15 : loc 15 = ((sz % m : ℕ) : ℤ))
    (hxμ : μ (18 + 4 * I.n + (u - 1)) = ((x : ℕ) : ℤ))
    (hheap : HeapAt I sz S (cellsOf (18 + 6 * I.n) μ))
    (hh : IsHeap (kc I (cellsOf (18 + 6 * I.n) μ)) sz)
    (hxS : x ∉ S) (hszn : sz + 1 ≤ I.n) (hjm : JobMem I μ)
    (hpar : ∀ i, 1 ≤ i → i ≤ I.n → μ (19 + 7 * I.n + i) = ((i / 2 : ℕ) : ℤ)) :
    Ends lim P d (statements insL) ⟨loc, μ⟩ (100 + (Nat.log 2 I.n + 1) * 104 + 4) (fun σ =>
      (∀ y, y < 13 ∨ 21 < y → σ.loc y = loc y) ∧ σ.loc 16 = ((u - 1 : ℕ) : ℤ) ∧
      σ.loc 17 = ((x : ℕ) : ℤ) ∧
      σ.loc 13 = ((sz + 1 : ℕ) : ℤ) ∧ σ.loc 14 = (((sz + 1) / m : ℕ) : ℤ) ∧
      σ.loc 15 = (((sz + 1) % m : ℕ) : ℤ) ∧
      HeapAt I (sz + 1) (insert x S) (cellsOf (18 + 6 * I.n) σ.mem) ∧
      IsHeap (kc I (cellsOf (18 + 6 * I.n) σ.mem)) (sz + 1) ∧
      ∀ a, (a ≤ 18 + 6 * I.n ∨ 18 + 7 * I.n < a) → σ.mem a = μ a) := by
  have hw := hok.hw
  have hsp := hok.space
  have hm := hok.hm
  have hmn := hok.mn
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.hn; omega
  obtain ⟨l1, l2, l4, l5, l7, l8, l9⟩ := hR
  simp only [insL, statements_cons, statements_nil]
  -- set 16
  refine ends_setV (by simp [l16, abs_le]; omega) (by simp <;> omega) ?_
  intro loc1 hloc1
  have a16 : loc1 16 = ((u - 1 : ℕ) : ℤ) := by
    rw [hloc1, Function.update_self]; simp [l16]; omega
  have a_o : ∀ y, y ≠ 16 → loc1 y = loc y := fun y hy => by
    rw [hloc1, Function.update_of_ne hy]
  -- set 17
  refine ends_setV ?_ (by simp <;> omega) ?_
  · simp [a_o 5 (by omega), a16, l5, Limits.Addr, abs_le]; omega
  intro loc2 hloc2
  have b17 : loc2 17 = ((x : ℕ) : ℤ) := by
    rw [hloc2, Function.update_self]
    simp only [Expr.val, Op.eval, a_o 5 (by omega), a16, l5, toNat_natAdd]
    exact hxμ
  have b_o : ∀ y, y ≠ 16 → y ≠ 17 → loc2 y = loc y := fun y h1 h2 => by
    rw [hloc2, Function.update_of_ne h2, a_o y h1]
  have b16 : loc2 16 = ((u - 1 : ℕ) : ℤ) := by rw [hloc2, Function.update_of_ne (by omega), a16]
  -- increment 13
  unfold increment
  refine ends_setV (by simp [b_o 13 (by omega) (by omega), l13, abs_le]; omega) (by simp <;> omega) ?_
  intro loc3 hloc3
  -- increment 15
  refine ends_setV ?_ (by simp <;> omega) ?_
  · simp [hloc3, Function.update_apply, b_o 15 (by omega) (by omega), l15, abs_le]
    have := Nat.mod_lt sz (show 0 < m by omega)
    omega
  intro loc4 hloc4
  have c13 : loc4 13 = ((sz + 1 : ℕ) : ℤ) := by
    simp [hloc4, hloc3, Function.update_apply, b_o 13 (by omega) (by omega), l13]
  have c15 : loc4 15 = ((sz % m + 1 : ℕ) : ℤ) := by
    simp [hloc4, Function.update_apply, hloc3, b_o 15 (by omega) (by omega), l15]
  have c14 : loc4 14 = ((sz / m : ℕ) : ℤ) := by
    simp [hloc4, Function.update_apply, hloc3, b_o 14 (by omega) (by omega), l14]
  have c1 : loc4 1 = m := by
    simp [hloc4, Function.update_apply, hloc3, b_o 1 (by omega) (by omega), l1]
  have c_o : ∀ y, y ≠ 13 → y ≠ 15 → loc4 y = loc2 y := fun y h1 h2 => by
    simp [hloc4, Function.update_apply, hloc3, h1, h2]
  obtain ⟨dA, dB⟩ := dm_succ sz m hm
  have hmlt := Nat.mod_lt sz (show 0 < m by omega)
  refine ends_seqB 20 (R := fun σ => σ.mem = μ ∧ σ.loc 14 = (((sz + 1) / m : ℕ) : ℤ) ∧
      σ.loc 15 = (((sz + 1) % m : ℕ) : ℤ) ∧ ∀ y, y ≠ 14 → y ≠ 15 → σ.loc y = loc4 y)
    ?_ ?_ (by simp <;> omega)
  · refine ends_iteB (by simp <;> omega) (by simp <;> omega) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val, c15, c1] at hc
      have he : sz % m + 1 = m := by exact_mod_cast hc
      obtain ⟨q1, q2⟩ := dA he
      obtain ⟨q, hq⟩ : ∃ q, q = sz / m := ⟨_, rfl⟩
      have hqs : q ≤ sz := hq ▸ Nat.div_le_self sz m
      rw [← hq] at c14 q1
      refine ends_setV (by simp [c14, abs_le]; omega) (by simp) ?_
      intro loc5 hloc5
      refine ends_setV (by simp <;> omega) (by simp <;> omega) ?_
      intro loc6 hloc6
      refine ends_skip ⟨rfl, ?_, ?_, ?_⟩
      · simp [hloc6, hloc5, Function.update_apply, c14, q1]
      · simp [hloc6, q2]
      · intro y h1 h2; simp [hloc6, hloc5, Function.update_apply, h1, h2]
    · intro hc
      simp only [Cond.Holds, Expr.val, c15, c1] at hc
      have he : sz % m + 1 ≠ m := by intro h; apply hc; exact_mod_cast h
      obtain ⟨q1, q2⟩ := dB he
      exact ends_skip ⟨rfl, by dsimp only; rw [c14, q1], by dsimp only; rw [c15, q2], fun _ _ _ => rfl⟩
  rintro ⟨loc5, μ5⟩ ⟨hμ5, d14, d15, d_o⟩
  dsimp only at hμ5 d14 d15 d_o
  subst μ5
  have d13 : loc5 13 = ((sz + 1 : ℕ) : ℤ) := by rw [d_o 13 (by omega) (by omega), c13]
  have d17 : loc5 17 = ((x : ℕ) : ℤ) := by
    rw [d_o 17 (by omega) (by omega), c_o 17 (by omega) (by omega), b17]
  have d7 : loc5 7 = ((18 + 6 * I.n : ℕ) : ℤ) := by
    rw [d_o 7 (by omega) (by omega), c_o 7 (by omega) (by omega), b_o 7 (by omega) (by omega), l7]
  -- store
  refine ends_storeV ?_ (by simp <;> omega) ?_ (by simp <;> omega) ?_
  · simp [d7, d13, abs_le]; omega
  · simp [d7, d13, Limits.Addr]; omega
  intro μ6 hμ6
  have hμ6' : μ6 = Function.update μ (18 + 6 * I.n + (sz + 1)) ((x : ℕ) : ℤ) := by
    rw [hμ6]; simp [d7, d13, d17]; congr 1
  refine ends_setV (by simp <;> omega) (by simp <;> omega) ?_
  intro loc7 hloc7
  refine ends_setV (by simp <;> omega) (by simp <;> omega) ?_
  intro loc8 hloc8
  have e18 : loc8 18 = ((sz + 1 : ℕ) : ℤ) := by simp [hloc8, hloc7, d13]
  have e19 : loc8 19 = 1 := by simp [hloc8]
  have e_o : ∀ y, y ≠ 18 → y ≠ 19 → loc8 y = loc5 y := fun y h1 h2 => by
    simp [hloc8, hloc7, Function.update_apply, h1, h2]
  have hcell : cellsOf (18 + 6 * I.n) μ6 =
      Function.update (cellsOf (18 + 6 * I.n) μ) (sz + 1) ((x : ℕ) : ℤ) := by
    rw [hμ6']; exact cells_update_heap _ _ _ _
  have hheap6 : HeapAt I (sz + 1) (insert x S) (cellsOf (18 + 6 * I.n) μ6) := by
    rw [hcell]; exact heapAt_insert I sz S _ x hxS hheap
  have hup : UpInv (kc I (cellsOf (18 + 6 * I.n) μ6)) (sz + 1) (sz + 1) := by
    apply upInv_start
    apply isHeap_congr _ _ sz hh
    intro i h1 h2
    rw [hcell, kc_update, Function.update_of_ne (by omega)]
  have hjm6 : JobMem I μ6 := by
    intro j; have := hjm j; have := j.2
    rw [hμ6', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hjm j
  have hpar6 : ∀ i, 1 ≤ i → i ≤ I.n → μ6 (18 + 6 * I.n + I.n + 1 + i) = ((i / 2 : ℕ) : ℤ) := by
    intro i h1 h2
    rw [hμ6', Function.update_of_ne (by omega), show 18 + 6 * I.n + I.n + 1 + i =
      19 + 7 * I.n + i by omega]
    exact hpar i h1 h2
  have hlog : Nat.log 2 (sz + 1) ≤ Nat.log 2 I.n := Nat.log_mono_right hszn
  refine ends_seqSkip (ends_mono (siftUp_spec I hok (18 + 6 * I.n) (18 + 6 * I.n + I.n + 1)
    (sz + 1) (insert x S) loc8 μ6 rfl (by omega) hszn (by omega)
    (by rw [e_o 7 (by omega) (by omega), d7]) (by
      rw [e_o 8 (by omega) (by omega), d_o 8 (by omega) (by omega), c_o 8 (by omega) (by omega),
        b_o 8 (by omega) (by omega), l8]; push_cast; ring)
    hjm6 hpar6 (Nat.log 2 (sz + 1) + 1) ⟨loc8, μ6⟩
    ⟨sz + 1, e18, fun _ _ _ _ _ => rfl, fun _ _ => rfl, hheap6, Or.inl ⟨e19, hup, le_rfl⟩⟩)
    (by simp; have := Nat.mul_le_mul_right 104 (Nat.succ_le_succ hlog); omega) ?_)
  rintro ⟨loc9, μ9⟩ ⟨f_o, f_m, f_heap, f_h⟩
  dsimp only at f_o f_m f_heap f_h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, f_heap, f_h, ?_⟩
  · intro y hy
    rw [f_o y (by omega) (by omega) (by omega) (by omega), e_o y (by omega) (by omega),
      d_o y (by omega) (by omega), c_o y (by omega) (by omega), b_o y (by omega) (by omega)]
  · rw [f_o 16 (by omega) (by omega) (by omega) (by omega), e_o 16 (by omega) (by omega),
      d_o 16 (by omega) (by omega), c_o 16 (by omega) (by omega), b16]
  · rw [f_o 17 (by omega) (by omega) (by omega) (by omega), e_o 17 (by omega) (by omega), d17]
  · rw [f_o 13 (by omega) (by omega) (by omega) (by omega), e_o 13 (by omega) (by omega), d13]
  · rw [f_o 14 (by omega) (by omega) (by omega) (by omega), e_o 14 (by omega) (by omega), d14]
  · rw [f_o 15 (by omega) (by omega) (by omega) (by omega), e_o 15 (by omega) (by omega), d15]
  · intro a ha
    rw [f_m a (by omega), hμ6', Function.update_of_ne (by omega)]

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Insert

section -- Solutions.WIP_LM32H_Cap
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem job_cap {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (loc μ : ℕ → ℤ)
    (sz p0 : ℕ) (S : Finset (Fin I.n)) (x : Fin I.n) (s2 : Fin I.n → ℕ)
    (hp0 : 1 ≤ p0) (hp0d : p0 ≤ dmax I)
    (hR : Regs I loc) (l11 : loc 11 = p0) (l17 : loc 17 = ((x : ℕ) : ℤ))
    (l13 : loc 13 = ((sz + 1 : ℕ) : ℤ)) (l14 : loc 14 = (((sz + 1) / m : ℕ) : ℤ))
    (l15 : loc 15 = (((sz + 1) % m : ℕ) : ℤ))
    (hheap : HeapAt I (sz + 1) (insert x S) (cellsOf (18 + 6 * I.n) μ))
    (hh : IsHeap (kc I (cellsOf (18 + 6 * I.n) μ)) (sz + 1))
    (hszn : sz + 1 ≤ I.n) (hjm : JobMem I μ) :
    Ends lim P d (statements capL) ⟨loc, μ⟩ (200 + (Nat.log 2 I.n + 1) * 204 + 4) (fun σ =>
      (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ.loc y = loc y) ∧
      σ.loc 13 = (((heapStep I p0 (S, s2) x).1.card : ℕ) : ℤ) ∧
      σ.loc 14 = (((heapStep I p0 (S, s2) x).1.card / m : ℕ) : ℤ) ∧
      σ.loc 15 = (((heapStep I p0 (S, s2) x).1.card % m : ℕ) : ℤ) ∧
      HeapAt I (heapStep I p0 (S, s2) x).1.card (heapStep I p0 (S, s2) x).1
        (cellsOf (18 + 6 * I.n) σ.mem) ∧
      IsHeap (kc I (cellsOf (18 + 6 * I.n) σ.mem)) (heapStep I p0 (S, s2) x).1.card ∧
      (∀ a, (a < 18 + 3 * I.n ∨ (18 + 4 * I.n ≤ a ∧ a ≤ 18 + 6 * I.n) ∨ 18 + 7 * I.n < a) →
        σ.mem a = μ a) ∧
      (∀ j : Fin I.n, j ∈ insert x S → j ∉ (heapStep I p0 (S, s2) x).1 →
        σ.mem (18 + 3 * I.n + j) = (heapStep I p0 (S, s2) x).2 j) ∧
      (∀ j : Fin I.n, (j ∈ (heapStep I p0 (S, s2) x).1 ∨ j ∉ insert x S) →
        σ.mem (18 + 3 * I.n + j) = μ (18 + 3 * I.n + j)) ∧
      (∀ j : Fin I.n, j ∉ insert x S → (heapStep I p0 (S, s2) x).2 j = s2 j) ∧
      (heapStep I p0 (S, s2) x).1 ⊆ insert x S) := by
  have hw := hok.hw
  have hsp := hok.space
  have hm := hok.hm
  have hmn := hok.mn
  have hnd := hok.nd
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.hn; omega
  obtain ⟨l1, l2, l4, l5, l7, l8, l9⟩ := hR
  obtain ⟨q, hq⟩ : ∃ q, q = (sz + 1) / m := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (sz + 1) % m := ⟨_, rfl⟩
  rw [← hq] at l14
  rw [← hr] at l15
  have hdm : r + m * q = sz + 1 := by rw [hq, hr]; exact Nat.mod_add_div _ _
  have hrm : r < m := by rw [hr]; exact Nat.mod_lt _ (by omega)
  have hqs : q ≤ sz + 1 := by nlinarith
  set cc := q + (if 0 < r then 1 else 0) with hcc
  have hccs : cc ≤ sz + 1 := by
    rw [hcc]; split_ifs with h
    · nlinarith
    · omega
  have hcap : kappa I p0 < (insert x S).card ↔ dmax I < cc * p0 := by
    have hc : (insert x S).card = sz + 1 := hheap.2.2.2
    rw [hc, hcc, hq, hr]; unfold kappa
    exact cap_iff m p0 (dmax I) (sz + 1) hm hp0
  simp only [capL, statements_cons, statements_nil]
  refine ends_setV (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_
  intro loc1 hloc1
  have a18 : loc1 18 = (q : ℤ) := by rw [hloc1]; simp [l14]
  have a_o : ∀ y, y ≠ 18 → loc1 y = loc y := fun y hy => by rw [hloc1, Function.update_of_ne hy]
  refine ends_seqB 10 (R := fun σ => σ.mem = μ ∧ σ.loc 18 = (cc : ℤ) ∧
      ∀ y, y ≠ 18 → σ.loc y = loc1 y) ?_ ?_ (by simp <;> omega)
  · refine ends_iteB (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val, a_o 15 (by omega), l15] at hc
      have hr0 : 0 < r := by exact_mod_cast hc
      unfold increment
      refine ends_set (by simp [a18, abs_le]; omega) (by simp [jobField_cost] <;> omega) ⟨rfl, ?_, ?_⟩
      · simp [a18, hcc, hr0]
      · intro y hy; simp [Function.update_of_ne hy]
    · intro hc
      simp only [Cond.Holds, Expr.val, a_o 15 (by omega), l15] at hc
      have hr0 : ¬ 0 < r := by intro h; exact hc (by exact_mod_cast h)
      exact ends_skip ⟨rfl, by dsimp only; rw [a18, hcc, if_neg hr0]; simp, fun _ _ => rfl⟩
  rintro ⟨loc2, μ2⟩ ⟨hμ2, b18, b_o⟩
  dsimp only at hμ2 b18 b_o
  subst μ2
  have b9 : loc2 9 = dmax I := by rw [b_o 9 (by omega), a_o 9 (by omega), l9]
  have b11 : loc2 11 = p0 := by rw [b_o 11 (by omega), a_o 11 (by omega), l11]
  have hprod : ((cc : ℤ) * (p0 : ℤ)) ≤ lim.word := by
    have h1 : (cc : ℤ) ≤ I.n := by exact_mod_cast (le_trans hccs hszn)
    have h2 : (p0 : ℤ) ≤ dmax I := by exact_mod_cast hp0d
    have : (cc : ℤ) * p0 ≤ ((I.n : ℤ) + 1) * ((dmax I : ℤ) + 1) := by
      apply mul_le_mul <;> omega
    omega
  have hcc0 : (0 : ℤ) ≤ (cc : ℤ) * (p0 : ℤ) := by positivity
  refine ends_seqSkip (ends_iteB (by simp [b18, b11, b9, abs_le]; omega) (by simp [jobField_cost] <;> omega) ?_ ?_)
  · -- eviction
    intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, b18, b11, b9] at hc
    have hk : kappa I p0 < (insert x S).card := hcap.2 (by exact_mod_cast hc)
    obtain ⟨root, hroot⟩ := heapAt_mem I (sz + 1) (insert x S) _ hheap 1 le_rfl (by omega)
    have hlow : lowOf I (insert x S) x = root := root_low I (sz + 1) (insert x S) _ root
      (by omega) hroot hheap hh x
    have hstep : heapStep I p0 (S, s2) x = ((insert x S).erase root,
        Function.update s2 root (I.d x + 1)) := by
      rw [heapStep_eq, if_pos hk, hlow]
    rw [hstep]
    have hrootS : root ∈ insert x S := (hheap.2.2.1 root).2 ⟨1, le_rfl, by omega, hroot⟩
    have hcard : ((insert x S).erase root).card = sz := by
      rw [Finset.card_erase_of_mem hrootS, hheap.2.2.2]; rfl
    rw [hcard]
    unfold cellsOf at hroot
    simp only [evictL, statements_cons, statements_nil]
    refine ends_setV (by simp [b_o 7 (by omega), a_o 7 (by omega), l7, Limits.Addr, abs_le]; omega)
      (by simp [jobField_cost] <;> omega) ?_
    intro loc3 hloc3
    have c18 : loc3 18 = ((root : ℕ) : ℤ) := by
      rw [hloc3, Function.update_self]
      simp only [Expr.val, Op.eval, b_o 7 (by omega), a_o 7 (by omega), l7, toNat_natAdd]
      exact hroot
    have c_o : ∀ y, y ≠ 18 → loc3 y = loc y := fun y hy => by
      rw [hloc3, Function.update_of_ne hy, b_o y hy, a_o y hy]
    have hrt := root.2
    have hxd := (hjm x).2.1
    have hdx : (I.d x : ℤ) ≤ dmax I := hok.dd x
    refine ends_storeV (by simp [c_o 4 (by omega), l4, c18, abs_le]; omega) ?_
      (by simp [c_o 4 (by omega), l4, c18, Limits.Addr]; omega) (by simp [jobField_cost] <;> omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval]
      refine ⟨jobField_safe hok 1 (v 17) _ x x.2 (by omega) (by simp [jobField_cost] <;> omega) (by
        simp [c_o 17 (by omega), l17]), by simp; omega, ?_⟩
      rw [jobField_val 1 (v 17) _ x (by simp [c_o 17 (by omega), l17])]
      simp only [hxd, abs_le]; push_cast; omega
    intro μ1 hμ1
    have hμ1' : μ1 = Function.update μ (18 + 3 * I.n + root) ((I.d x : ℤ) + 1) := by
      rw [hμ1]
      have := jobField_val 1 (v 17) ⟨loc3, μ⟩ x (by simp [c_o 17 (by omega), l17])
      simp only [Expr.val, Op.eval] at this ⊢
      rw [this, hxd, c_o 4 (by omega), l4, c18, toNat_natAdd]; simp
    have hc1 : cellsOf (18 + 6 * I.n) μ1 = cellsOf (18 + 6 * I.n) μ := by
      rw [hμ1']; exact cells_update_low _ _ _ _ (by omega)
    refine ends_storeV (by simp [c_o 7 (by omega), l7, abs_le]; omega)
      (by simp [c_o 7 (by omega), c_o 13 (by omega), l7, l13, Limits.Addr, abs_le]; omega)
      (by simp [c_o 7 (by omega), l7, Limits.Addr]; omega) (by simp [jobField_cost] <;> omega) ?_
    intro μ3 hμ3
    have hμ3' : μ3 = Function.update μ1 (18 + 6 * I.n + 1)
        (cellsOf (18 + 6 * I.n) μ (sz + 1)) := by
      rw [hμ3]; simp only [Expr.val, Op.eval, c_o 7 (by omega), c_o 13 (by omega), l7, l13]
      rw [toNat_natAdd, toNat_natAdd, ← hc1]; rfl
    have hc3 : cellsOf (18 + 6 * I.n) μ3 =
        Function.update (cellsOf (18 + 6 * I.n) μ) 1 (cellsOf (18 + 6 * I.n) μ (sz + 1)) := by
      rw [hμ3', cells_update_heap, hc1]
    refine ends_setV (by simp [c_o 13 (by omega), l13, abs_le]; omega) (by simp [jobField_cost] <;> omega) ?_
    intro loc4 hloc4
    have d13 : loc4 13 = (sz : ℤ) := by simp [hloc4, c_o 13 (by omega), l13]
    have d_o : ∀ y, y ≠ 13 → loc4 y = loc3 y := fun y hy => by
      rw [hloc4, Function.update_of_ne hy]
    obtain ⟨dA, dB⟩ := dm_succ sz m hm
    have hsm := Nat.mod_lt sz (show 0 < m by omega)
    refine ends_seqB 20 (R := fun σ => σ.mem = μ3 ∧ σ.loc 14 = ((sz / m : ℕ) : ℤ) ∧
        σ.loc 15 = ((sz % m : ℕ) : ℤ) ∧ ∀ y, y ≠ 14 → y ≠ 15 → σ.loc y = loc4 y)
      ?_ ?_ (by simp [jobField_cost] <;> omega)
    · refine ends_iteB (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_ ?_
      · intro hc
        simp only [Cond.Holds, Expr.val, d_o 15 (by omega), c_o 15 (by omega), l15] at hc
        have hr0 : r = 0 := by exact_mod_cast hc
        have he : sz % m + 1 = m := by
          by_contra hne; have := (dB hne).2; rw [← hr] at this; omega
        have hq1 := (dA he).1
        rw [← hq] at hq1
        refine ends_setV (by simp [d_o 14 (by omega), c_o 14 (by omega), l14, abs_le]; omega)
          (by simp [jobField_cost] <;> omega) ?_
        intro loc5 hloc5
        refine ends_setV (by simp [hloc5, d_o 1 (by omega), c_o 1 (by omega), l1, abs_le]; omega)
          (by simp [jobField_cost] <;> omega) ?_
        intro loc6 hloc6
        refine ends_skip ⟨rfl, ?_, ?_, ?_⟩
        · simp [hloc6, hloc5, d_o 14 (by omega), c_o 14 (by omega), l14]; omega
        · simp [hloc6, hloc5, Function.update_apply, d_o 1 (by omega), c_o 1 (by omega), l1]
          omega
        · intro y h1 h2; simp [hloc6, hloc5, Function.update_apply, h1, h2]
      · intro hc
        simp only [Cond.Holds, Expr.val, d_o 15 (by omega), c_o 15 (by omega), l15] at hc
        have hr0 : r ≠ 0 := by intro h; exact hc (by exact_mod_cast h)
        have he : sz % m + 1 ≠ m := by
          intro he; have := (dA he).2; rw [← hr] at this; omega
        obtain ⟨hq1, hr1⟩ := dB he
        rw [← hq] at hq1; rw [← hr] at hr1
        refine ends_set (by simp [d_o 15 (by omega), c_o 15 (by omega), l15, abs_le]; omega)
          (by simp [jobField_cost] <;> omega) ⟨rfl, ?_, ?_, ?_⟩
        · simp [d_o 14 (by omega), c_o 14 (by omega), l14, hq1]
        · simp [d_o 15 (by omega), c_o 15 (by omega), l15]; omega
        · intro y h1 h2; simp [Function.update_of_ne h2]
    rintro ⟨loc5, μ5⟩ ⟨hμ5, e14, e15, e_o⟩
    dsimp only at hμ5 e14 e15 e_o
    subst μ5
    refine ends_setV (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_
    intro loc6 hloc6
    refine ends_setV (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_
    intro loc7 hloc7
    have f_o : ∀ y, y ≠ 18 → y ≠ 19 → loc7 y = loc5 y := fun y h1 h2 => by
      simp [hloc7, hloc6, Function.update_apply, h1, h2]
    have f13 : loc7 13 = sz := by
      rw [f_o 13 (by omega) (by omega), e_o 13 (by omega) (by omega), d13]
    have f7 : loc7 7 = ((18 + 6 * I.n : ℕ) : ℤ) := by
      rw [f_o 7 (by omega) (by omega), e_o 7 (by omega) (by omega), d_o 7 (by omega),
        c_o 7 (by omega), l7]
    have hheap3 : HeapAt I sz ((insert x S).erase root) (cellsOf (18 + 6 * I.n) μ3) := by
      rw [hc3]
      have := heapAt_evict I (sz + 1) (insert x S) _ root (by omega) hroot hheap
      simpa using this
    have hdown : DownInv (kc I (cellsOf (18 + 6 * I.n) μ3)) sz 1 := by
      apply downInv_start _ _ sz (isHeap_mono _ _ _ hh (by omega))
      intro i hi
      rw [hc3, kc_update, Function.update_of_ne (by omega)]
    have hjm3 : JobMem I μ3 := by
      intro j; have := j.2
      rw [hμ3', hμ1', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hjm j
    have hlog : Nat.log 2 sz ≤ Nat.log 2 I.n := Nat.log_mono_right (by omega)
    refine ends_seqSkip (ends_mono (siftDown_spec I hok (18 + 6 * I.n) (18 + 6 * I.n + I.n + 1)
      sz ((insert x S).erase root) loc7 μ3 rfl (by omega) (by omega) (by omega) f7
      (by rw [f13]) hjm3 (Nat.log 2 sz + 1) ⟨loc7, μ3⟩
      ⟨1, by simp [hloc7, hloc6], fun _ _ _ _ _ => rfl, fun _ _ => rfl, hheap3,
        Or.inl ⟨by simp [hloc7], hdown, by omega, by simp⟩⟩)
      (by simp [jobField_cost]; have := Nat.mul_le_mul_right 204 (Nat.succ_le_succ hlog); omega) ?_)
    rintro ⟨loc8, μ8⟩ ⟨g_o, g_m, g_heap, g_h⟩
    dsimp only at g_o g_m g_heap g_h
    dsimp only
    have hroot_ne : ∀ j : Fin I.n, j ≠ root → (18 + 3 * I.n + (j : ℕ)) ≠ 18 + 3 * I.n + root := by
      intro j hj h; apply hj; ext; omega
    refine ⟨?_, ?_, ?_, ?_, g_heap, g_h, ?_, ?_, ?_, ?_, Finset.erase_subset _ _⟩
    · intro y y1 y2 y3 y4 y5 y6 y7
      rw [g_o y (by omega) (by omega) (by omega) (by omega), f_o y (by omega) (by omega),
        e_o y (by omega) (by omega), d_o y (by omega), c_o y (by omega)]
    · rw [g_o 13 (by omega) (by omega) (by omega) (by omega), f13]
    · rw [g_o 14 (by omega) (by omega) (by omega) (by omega), f_o 14 (by omega) (by omega), e14]
    · rw [g_o 15 (by omega) (by omega) (by omega) (by omega), f_o 15 (by omega) (by omega), e15]
    · intro a ha
      rw [g_m a (by omega), hμ3', hμ1', Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · intro j hj hj'
      have : j = root := by
        by_contra hne; exact hj' (Finset.mem_erase.2 ⟨hne, hj⟩)
      subst this
      rw [g_m _ (by omega), hμ3', hμ1', Function.update_of_ne (by omega),
        Function.update_self, Function.update_self]
      push_cast; ring
    · intro j hj
      have hne : j ≠ root := by
        rcases hj with hj | hj
        · exact Finset.ne_of_mem_erase hj
        · rintro rfl; exact hj hrootS
      rw [g_m _ (by omega), hμ3', hμ1', Function.update_of_ne (by omega),
        Function.update_of_ne (hroot_ne j hne)]
    · intro j hj
      have hne : j ≠ root := by rintro rfl; exact hj hrootS
      simp [Function.update_of_ne hne]
  · -- no eviction
    intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, b18, b11, b9] at hc
    have hk : ¬ kappa I p0 < (insert x S).card := fun h => hc (by exact_mod_cast hcap.1 h)
    have hstep : heapStep I p0 (S, s2) x = (insert x S, s2) := by
      rw [heapStep_eq, if_neg hk]
    rw [hstep, hheap.2.2.2]
    refine ends_skip ?_
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, hheap, hh, fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl,
      subset_refl _⟩
    · intro y y1 y2 y3 y4 y5 y6 y7; rw [b_o y (by omega), a_o y (by omega)]
    · rw [b_o 13 (by omega), a_o 13 (by omega), l13]
    · rw [b_o 14 (by omega), a_o 14 (by omega), l14, hq]
    · rw [b_o 15 (by omega), a_o 15 (by omega), l15, hr]
    · intro j hj hj'; exact absurd hj hj'

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Cap

section -- Solutions.WIP_LM32H_JobLoop
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def JobInv (L : List (Fin I.n)) (a b p0 : ℕ) (μB : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ u, r = u - a ∧ a ≤ u ∧ u ≤ b ∧ σ.loc 16 = u ∧ Regs I σ.loc ∧ σ.loc 10 = a ∧
    σ.loc 11 = p0 ∧ σ.loc 12 = b ∧
    σ.loc 13 = (((sOf I p0 L (b - u)).1.card : ℕ) : ℤ) ∧
    σ.loc 14 = (((sOf I p0 L (b - u)).1.card / m : ℕ) : ℤ) ∧
    σ.loc 15 = (((sOf I p0 L (b - u)).1.card % m : ℕ) : ℤ) ∧
    HeapAt I (sOf I p0 L (b - u)).1.card (sOf I p0 L (b - u)).1 (cellsOf (18 + 6 * I.n) σ.mem) ∧
    IsHeap (kc I (cellsOf (18 + 6 * I.n) σ.mem)) (sOf I p0 L (b - u)).1.card ∧
    (∀ j ∈ (sOf I p0 L (b - u)).1, j ∈ L.take (b - u)) ∧ Fx I μB σ.mem ∧
    ∀ j : Fin I.n, σ.mem (18 + 3 * I.n + j) =
      if j ∈ L.take (b - u) ∧ j ∉ (sOf I p0 L (b - u)).1 then
        (((sOf I p0 L (b - u)).2 j : ℕ) : ℤ) else μB (18 + 3 * I.n + j)

end

variable {lim : Limits} {P : Program} {d : ℕ}

def jobCost (n : ℕ) : ℕ := (100 + (Nat.log 2 n + 1) * 104 + 4) + (200 + (Nat.log 2 n + 1) * 204 + 4)

theorem job_loop {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (π : List (Fin I.n))
    (hl : π.length = I.n) (L : List (Fin I.n)) (a b p0 : ℕ) (μB : ℕ → ℤ)
    (hst : Static I π μB) (hLlen : L.length = b - a)
    (hLπ : ∀ t (ht : t < L.length) (h' : b - 1 - t < π.length), L[t] = π[b - 1 - t])
    (hLnd : L.Nodup) (hb : b ≤ I.n) (hp0 : 1 ≤ p0) (hp0d : p0 ≤ dmax I) :
    ∀ r σ, JobInv I L a b p0 μB r σ →
      Ends lim P d (.while (v 10 <' v 16) jobBody) σ (r * (3 + 1 + jobCost I.n) + 3 + 1)
        (JobInv I L a b p0 μB 0) := by
  apply ends_while (JobInv I L a b p0 μB) (jobCost I.n)
  rintro r ⟨loc, μ⟩ ⟨u, hr, hau, hub, l16, hR, l10, l11, l12, l13, l14, l15, hheap, hh, hsub,
    hfx, hend⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l16] at hc
    have hau' : a < u := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    set t := b - u with ht
    have htL : t < L.length := by omega
    set s := sOf I p0 L t with hs
    set x := L[t] with hx
    have hstμ := static_of_fx I π hl μB μ hst hfx
    obtain ⟨hjm, hπμ, hpar⟩ := hstμ
    have hxμ : μ (18 + 4 * I.n + (u - 1)) = ((x : ℕ) : ℤ) := by
      have h1 : u - 1 < π.length := by omega
      rw [hπμ (u - 1) h1, hx, hLπ t htL (by omega)]
      congr 3; omega
    have hxS : x ∉ s.1 := fun h => notin_take I L hLnd t htL (hsub x h)
    have hcardn : s.1.card + 1 ≤ I.n := by
      have := card_le_n I (insert x s.1)
      rwa [Finset.card_insert_of_notMem hxS] at this
    unfold jobBody
    apply ends_statements_append
    refine ends_mono (job_insert I hok loc μ u s.1.card s.1 x hR l16 (by omega) (by omega) l13 l14
      l15 hxμ hheap hh hxS hcardn hjm hpar) le_rfl ?_
    rintro ⟨loc1, μ1⟩ ⟨i_o, i16, i17, i13, i14, i15, iheap, ih, imem⟩
    dsimp only at i_o i16 i17 i13 i14 i15 iheap ih imem
    have hR1 : Regs I loc1 := regs_congr I loc loc1 hR (fun y hy => i_o y (by omega))
    have hjm1 : JobMem I μ1 := by
      intro j; have := j.2
      rw [imem _ (by omega), imem _ (by omega), imem _ (by omega)]; exact hjm j
    refine ends_mono (job_cap I hok loc1 μ1 s.1.card p0 s.1 x s.2 hp0 hp0d hR1
      (by rw [i_o 11 (by omega), l11]) i17 i13 i14 i15 iheap ih hcardn hjm1) le_rfl ?_
    rintro ⟨loc2, μ2⟩ ⟨c_o, c13, c14, c15, cheap, ch, cfr, cev, ckeep, cs2, csub⟩
    dsimp only at c_o c13 c14 c15 cheap ch cfr cev ckeep cs2 csub
    have hs' : sOf I p0 L (b - (u - 1)) = heapStep I p0 (s.1, s.2) x := by
      rw [show b - (u - 1) = t + 1 by omega, sOf_succ I p0 L t htL]
    have hmt : ∀ j, j ∈ L.take (b - (u - 1)) ↔ j ∈ L.take t ∨ j = x := by
      intro j; rw [show b - (u - 1) = t + 1 by omega]; exact mem_take_succ I L t htL j
    refine ⟨u - 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    all_goals try dsimp only
    · rw [c_o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), i16]
    · exact regs_congr I loc1 loc2 hR1 (fun y hy => c_o y (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    · rw [c_o 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        i_o 10 (by omega), l10]
    · rw [c_o 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        i_o 11 (by omega), l11]
    · rw [c_o 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        i_o 12 (by omega), l12]
    · rw [hs', c13]
    · rw [hs', c14]
    · rw [hs', c15]
    · rw [hs']; exact cheap
    · rw [hs']; exact ch
    · intro j hj
      rw [hs'] at hj
      rw [hmt]
      rcases Finset.mem_insert.1 (csub hj) with h | h
      · exact Or.inr h
      · exact Or.inl (hsub j h)
    · intro a' ha'
      rw [cfr a' (by omega), imem a' (by omega)]
      exact hfx a' ha'
    · intro j
      rw [hs']
      by_cases hj : j ∈ insert x s.1 ∧ j ∉ (heapStep I p0 (s.1, s.2) x).1
      · have hmem : j ∈ L.take (b - (u - 1)) := by
          rw [hmt]
          rcases Finset.mem_insert.1 hj.1 with h | h
          · exact Or.inr h
          · exact Or.inl (hsub j h)
        rw [cev j hj.1 hj.2, if_pos ⟨hmem, hj.2⟩]
      · have hj' : j ∈ (heapStep I p0 (s.1, s.2) x).1 ∨ j ∉ insert x s.1 := by tauto
        rw [ckeep j hj', imem _ (by omega), hend j]
        rcases hj' with h | h
        · have hB : ¬ (j ∈ L.take (b - (u - 1)) ∧ j ∉ (heapStep I p0 (s.1, s.2) x).1) :=
            fun h' => h'.2 h
          have hA : ¬ (j ∈ L.take t ∧ j ∉ s.1) := by
            rintro ⟨h4, h5⟩
            rcases Finset.mem_insert.1 (csub h) with h3 | h3
            · rw [h3] at h4; exact notin_take I L hLnd t htL h4
            · exact h5 h3
          rw [if_neg hA, if_neg hB]
        · have hjx : j ≠ x := fun e => h (Finset.mem_insert.2 (Or.inl e))
          have hjs : j ∉ s.1 := fun e => h (Finset.mem_insert.2 (Or.inr e))
          have hjs' : j ∉ (heapStep I p0 (s.1, s.2) x).1 := fun e => h (csub e)
          rw [cs2 j h]
          by_cases ht' : j ∈ L.take t
          · rw [if_pos ⟨ht', hjs⟩, if_pos ⟨(hmt j).2 (Or.inl ht'), hjs'⟩]
          · rw [if_neg (fun e => ht' e.1), if_neg]
            rintro ⟨e, -⟩
            rcases (hmt j).1 e with e | e
            · exact ht' e
            · exact hjx e
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l16] at hc
    have : u = a := by push_cast at hc; omega
    subst this
    refine ⟨u, by omega, hau, hub, l16, hR, l10, l11, l12, l13, l14, l15, hheap, hh, hsub, hfx,
      hend⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_JobLoop

section -- Solutions.WIP_LM32H_Scan
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def ScanInv (a b : ℕ) (L0 μ : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  σ.mem = μ ∧ (∀ y, y ≠ 12 → y ≠ 13 → σ.loc y = L0 y) ∧ ∃ c : ℕ, σ.loc 12 = c ∧ a < c ∧ c ≤ b ∧
    ((σ.loc 13 = 1 ∧ r = b - c + 1) ∨ (σ.loc 13 = 0 ∧ c = b))

end

variable {lim : Limits} {P : Program} {d : ℕ}

theorem scan_loop {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (π : List (Fin I.n))
    (hl : π.length = I.n) (a b p0 : ℕ) (L0 μ : ℕ → ℤ) (hst : Static I π μ) (hR : Regs I L0)
    (l11 : L0 11 = p0) (hab : a < b) (hbn : b ≤ I.n)
    (hin : ∀ i, a < i → i < b → ∃ h : i < π.length, I.p (π[i]'h) = p0)
    (hend : ∀ h : b < π.length, I.p (π[b]'h) ≠ p0) :
    ∀ r σ, ScanInv a b L0 μ r σ → Ends lim P d scanLoop σ (r * (3 + 1 + 40) + 3 + 1)
      (fun σ => σ.mem = μ ∧ σ.loc 12 = b ∧ σ.loc 13 = 0 ∧
        ∀ y, y ≠ 12 → y ≠ 13 → σ.loc y = L0 y) := by
  have hw := hok.hw
  have hsp := hok.space
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.hn; omega
  obtain ⟨hjm, hπμ, -⟩ := hst
  obtain ⟨-, l2, -, l5, -, -, -⟩ := hR
  apply ends_while (ScanInv a b L0 μ) 40
  rintro r ⟨loc, μ'⟩ ⟨hμ, hloc, c, l12, hac, hcb, hcase⟩
  dsimp only at *
  subst μ'
  have m2 : loc 2 = I.n := by rw [hloc 2 (by omega) (by omega), l2]
  have m5 : loc 5 = ((18 + 4 * I.n : ℕ) : ℤ) := by rw [hloc 5 (by omega) (by omega), l5]
  have m11 : loc 11 = p0 := by rw [hloc 11 (by omega) (by omega), l11]
  refine ⟨by simp <;> omega, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l13, hr⟩ | ⟨l13, _⟩
    swap
    · rw [l13] at hc; simp at hc
    refine ⟨by omega, ?_⟩
    refine ends_iteB (by simp [l12, m2]) (by simp) ?_ ?_
    · intro hc1
      simp only [Cond.Holds, Expr.val, l12, m2] at hc1
      have hcn : c < I.n := by exact_mod_cast hc1
      have hcπ : c < π.length := by omega
      have hval : (M (v 5 +' v 12)).val ⟨loc, μ⟩ = (((π[c]'hcπ : Fin I.n) : ℕ) : ℤ) := by
        simp only [Expr.val, Op.eval, m5, l12, toNat_natAdd]; exact hπμ c hcπ
      have hjf := jobField_val 0 (M (v 5 +' v 12)) ⟨loc, μ⟩ _ hval
      dsimp only at hjf
      rw [show 2 + 3 * ((π[c]'hcπ : Fin I.n) : ℕ) + 0 = 2 + 3 * ((π[c]'hcπ : Fin I.n) : ℕ) by
        rfl, (hjm _).1] at hjf
      refine ends_iteB ⟨jobField_safe hok 0 _ _ _ (π[c]'hcπ).2 (by omega)
        (by simp [m5, l12, Limits.Addr, abs_le]; omega) hval, by simp⟩
        (by simp [jobField_cost]) ?_ ?_
      · intro hc2
        simp only [Cond.Holds, hjf, Expr.val, m11] at hc2
        have hcb' : c < b := by
          rcases Nat.lt_or_ge c b with h | h
          · exact h
          · exfalso; have : c = b := by omega
            subst this; exact hend hcπ (by exact_mod_cast hc2)
        unfold increment
        refine ends_set (by simp [l12, abs_le]; omega) (by simp [jobField_cost]) ⟨rfl, ?_, c + 1,
          ?_, by omega, by omega, Or.inl ⟨?_, by omega⟩⟩
        · intro y h1 h2; simp [Function.update_of_ne h1, hloc y h1 h2]
        · simp [l12]
        · simp [Function.update_of_ne (show (13 : ℕ) ≠ 12 by omega), l13]
      · intro hc2
        simp only [Cond.Holds, hjf, Expr.val, m11] at hc2
        have hcb' : c = b := by
          rcases Nat.lt_or_ge c b with h | h
          · exfalso; obtain ⟨h', hp⟩ := hin c hac h
            exact hc2 (by exact_mod_cast hp)
          · omega
        refine ends_set (by simp <;> omega) (by simp [jobField_cost]) ⟨rfl, ?_, c, ?_, hac, hcb,
          Or.inr ⟨by simp, hcb'⟩⟩
        · intro y h1 h2; simp [Function.update_of_ne h2, hloc y h1 h2]
        · simp [Function.update_of_ne (show (12 : ℕ) ≠ 13 by omega), l12]
    · intro hc1
      simp only [Cond.Holds, Expr.val, l12, m2] at hc1
      have hcb' : c = b := by push_cast at hc1; omega
      refine ends_set (by simp <;> omega) (by simp) ⟨rfl, ?_, c, ?_, hac, hcb, Or.inr ⟨by simp, hcb'⟩⟩
      · intro y h1 h2; simp [Function.update_of_ne h2, hloc y h1 h2]
      · simp [Function.update_of_ne (show (12 : ℕ) ≠ 13 by omega), l12]
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l13, -⟩ | ⟨l13, hcb'⟩
    · rw [l13] at hc; simp at hc
    · subst hcb'
      exact ⟨rfl, l12, l13, hloc⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Scan

section -- Solutions.WIP_LM32H_BlockFacts
set_option autoImplicit false

namespace LawlerCompress.LM32H
open LawlerCompress.TardyJobs

section
variable {m : ℕ} (I : TardyJobs.Instance m)

theorem mem_take_iff (π : List (Fin I.n)) (k : ℕ) (j : Fin I.n) :
    j ∈ π.take k ↔ ∃ i, ∃ h : i < π.length, i < k ∧ π[i] = j := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_take] at hi
    exact ⟨i, by omega, by omega, by rw [List.getElem_take]⟩
  · rintro ⟨i, hi, hik, rfl⟩
    exact ⟨i, by simp; omega, by rw [List.getElem_take]⟩

theorem block_choice (π : List (Fin I.n)) (hl : π.length = I.n) (a p0 : ℕ) (ha : a < I.n) :
    ∃ b, a < b ∧ b ≤ I.n ∧ (∀ i, a < i → i < b → ∃ h : i < π.length, I.p (π[i]'h) = p0) ∧
      (∀ h : b < π.length, I.p (π[b]'h) ≠ p0) := by
  classical
  have H : ∃ i, a < i ∧ ∀ h : i < π.length, I.p (π[i]'h) ≠ p0 :=
    ⟨I.n, ha, fun h => absurd h (by omega)⟩
  refine ⟨Nat.find H, (Nat.find_spec H).1, Nat.find_min' H ⟨ha, fun h => absurd h (by omega)⟩,
    ?_, (Nat.find_spec H).2⟩
  intro i hai hib
  have := Nat.find_min H hib
  push_neg at this
  exact this hai

/-- The facts about one block `[a, b)` of the sorted permutation. -/
theorem block_facts (π : List (Fin I.n)) (hl : π.length = I.n) (hnd : π.Nodup)
    (hs : π.Pairwise (SortR I)) (a b : ℕ) (ha : a < π.length) (hab : a < b) (hbn : b ≤ I.n)
    (hlt : ∀ i (hi : i < π.length), i < a → I.p π[i] < I.p (π[a]'ha))
    (hin : ∀ i, a < i → i < b → ∃ h : i < π.length, I.p (π[i]'h) = I.p (π[a]'ha))
    (hend : ∀ h : b < π.length, I.p (π[b]'h) ≠ I.p (π[a]'ha)) :
    let L := ((List.finRange I.n).filter (fun j => I.p j = I.p (π[a]'ha))).reverse
    L.length = b - a ∧
    (∀ t (ht : t < L.length) (h' : b - 1 - t < π.length), L[t] = π[b - 1 - t]) ∧
    L.Nodup ∧ (∀ j, j ∈ L ↔ I.p j = I.p (π[a]'ha)) ∧
    (∀ i (hi : i < π.length), a ≤ i → i < b → I.p π[i] = I.p (π[a]'ha)) ∧
    (∀ i (hi : i < π.length), b ≤ i → I.p (π[a]'ha) < I.p π[i]) := by
  intro L
  set p0 := I.p (π[a]'ha) with hp0
  have heq : ∀ i (hi : i < π.length), a ≤ i → i < b → I.p π[i] = p0 := by
    intro i hi h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; rfl
    · obtain ⟨_, hp⟩ := hin i h h2; exact hp
  have hgt : ∀ i (hi : i < π.length), b ≤ i → p0 < I.p π[i] := by
    intro i hi hbi
    have hbπ : b < π.length := by omega
    have h1 := sorted_mono I π hs a b ha hbπ (by omega)
    have h2 := sorted_mono I π hs b i hbπ hi hbi
    have h3 := hend hbπ
    omega
  have hblk := block_eq I π hl hnd hs a b p0 hlt heq hgt
  have hL : L = ((π.drop a).take (b - a)).reverse := by
    show ((List.finRange I.n).filter (fun j => I.p j = p0)).reverse = _
    rw [hblk]
  refine ⟨?_, ?_, ?_, ?_, heq, hgt⟩
  · rw [hL]; simp; omega
  · intro t ht h'
    have hlen : L.length = b - a := by rw [hL]; simp; omega
    simp only [hL, List.getElem_reverse, List.getElem_take, List.getElem_drop]
    congr 1
    simp only [List.length_take, List.length_drop]
    omega
  · exact List.nodup_reverse.2 ((List.nodup_finRange I.n).filter _)
  · intro j; simp [L, hp0]

end

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_BlockFacts

section -- Solutions.WIP_LM32H_Outer
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def OutInv (π : List (Fin I.n)) (μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ a, r = I.n - a ∧ a ≤ I.n ∧ σ.loc 10 = a ∧ Regs I σ.loc ∧ Fx I μ0 σ.mem ∧
    (∀ i i' (hi : i < π.length) (hi' : i' < π.length), i < a → a ≤ i' →
      I.p (π[i]'hi) < I.p (π[i']'hi')) ∧
    ∀ j : Fin I.n, σ.mem (18 + 3 * I.n + j) =
      if j ∈ π.take a then ((heapEndpoints I j : ℕ) : ℤ) else ((I.p j : ℕ) : ℤ)

theorem heapAt_empty (c : ℕ → ℤ) : HeapAt I 0 ∅ c := by
  refine ⟨fun i h1 h2 => by omega, fun i i' h1 h2 => by omega, ?_, by simp⟩
  intro j; simp only [Finset.notMem_empty, false_iff]; rintro ⟨i, h1, h2, -⟩; omega

end

def blockCost (n : ℕ) : ℕ := jobCost n + 200

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem outer_loop {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (π : List (Fin I.n))
    (hl : π.length = I.n) (hnd : π.Nodup) (hs : π.Pairwise (SortR I)) (μ0 : ℕ → ℤ)
    (hst : Static I π μ0) :
    ∀ r σ, OutInv I π μ0 r σ →
      Ends lim P d (.while (v 10 <' v 2) (statements blockL)) σ
        (r * (3 + 1 + blockCost I.n) + 3 + 1) (OutInv I π μ0 0) := by
  have hw := hok.hw
  have hsp := hok.space
  have hmn := hok.mn
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.hn; omega
  apply ends_whileV (OutInv I π μ0) (blockCost I.n)
  rintro r ⟨loc, μ⟩ ⟨a, hr, han, l10, hR, hfx, hbd, hend⟩
  dsimp only at *
  have hR' := hR
  obtain ⟨l1, l2, l4, l5, l7, l8, l9⟩ := hR'
  refine ⟨by simp [l10, l2], ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l2] at hc
    have ha : a < I.n := by exact_mod_cast hc
    have haπ : a < π.length := by omega
    obtain ⟨b, hab, hbn, hin, hendb⟩ := block_choice I π hl a (I.p (π[a]'haπ)) ha
    obtain ⟨hLlen, hLπ, hLnd, hLmem, heq, hgt⟩ := block_facts I π hl hnd hs a b haπ hab hbn
      (fun i hi hia => hbd i a hi haπ hia le_rfl) hin hendb
    set p0 := I.p (π[a]'haπ) with hp0
    set L := ((List.finRange I.n).filter (fun j => I.p j = p0)).reverse with hL
    have hp0pos : 1 ≤ p0 := I.p_pos _
    have hp0d : p0 ≤ dmax I := le_trans (I.p_le_d _) (dmax_ge I _)
    refine ⟨I.n - b, by omega, ?_⟩
    -- budget bookkeeping
    set J := jobCost I.n with hJ
    set k := b - a with hk
    have hk1 : 1 ≤ k := by omega
    have hcost : (r - (I.n - b)) * blockCost I.n = k * J + 200 * k := by
      rw [show r - (I.n - b) = k by omega]; unfold blockCost; ring
    rw [hcost]
    have hstμ := static_of_fx I π hl μ0 μ hst hfx
    have hstμ' := hstμ
    obtain ⟨hjm, hπμ, -⟩ := hstμ'
    simp only [blockL, statements_cons, statements_nil]
    -- set 11
    have hval : (M (v 5 +' v 10)).val ⟨loc, μ⟩ = (((π[a]'haπ : Fin I.n) : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, l5, l10, toNat_natAdd]; exact hπμ a haπ
    refine ends_setV (jobField_safe hok 0 _ _ _ (π[a]'haπ).2 (by omega)
      (by simp [l5, l10, Limits.Addr, abs_le]; omega) hval) (by simp [jobField_cost]; omega) ?_
    intro loc1 hloc1
    have a11 : loc1 11 = p0 := by
      rw [hloc1, Function.update_self, jobField_val 0 _ _ _ hval]
      exact (hjm _).1
    refine ends_setV (by simp [hloc1, l10, abs_le]; omega) (by simp [jobField_cost]; omega) ?_
    intro loc2 hloc2
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc3 hloc3
    have hR3 : Regs I loc3 := by
      rw [hloc3, hloc2, hloc1]
      exact regs_update I _ _ _ (regs_update I _ _ _ (regs_update I _ _ _ hR (by omega))
        (by omega)) (by omega)
    have b11 : loc3 11 = p0 := by rw [hloc3, hloc2]; simp [a11]
    have b12 : loc3 12 = ((a + 1 : ℕ) : ℤ) := by rw [hloc3, hloc2]; simp [hloc1, l10]
    have b13 : loc3 13 = 1 := by rw [hloc3]; simp
    have b10 : loc3 10 = a := by rw [hloc3, hloc2, hloc1]; simp [l10]
    have e1 : (b - (a + 1) + 1) * (3 + 1 + 40) + 3 + 1 = 44 * k + 4 := by
      rw [show b - (a + 1) + 1 = k by omega]; ring
    have e2 : (b - a) * (3 + 1 + J) + 3 + 1 = k * J + 4 * k + 4 := by rw [← hk]; ring
    refine ends_seqB (44 * k + 4) (R := fun σ => σ.mem = μ ∧
        σ.loc 12 = b ∧ σ.loc 13 = 0 ∧ ∀ y, y ≠ 12 → y ≠ 13 → σ.loc y = loc3 y)
      (ends_mono (scan_loop I hok π hl a b p0 loc3 μ hstμ hR3 b11 hab hbn hin hendb _ _
        ⟨rfl, fun _ _ _ => rfl, a + 1, b12, by omega, by omega, Or.inl ⟨b13, rfl⟩⟩)
        (le_of_eq (by rw [show b - (a + 1) + 1 = k by omega]; ring)) (fun _ h => h)) ?_
      (by simp [jobField_cost]; omega)
    rintro ⟨loc4, μ4⟩ ⟨hμ4, c12, c13, c_o⟩
    dsimp only at hμ4 c12 c13 c_o
    subst μ4
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc5 hloc5
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc6 hloc6
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc7 hloc7
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc8 hloc8
    have d_o : ∀ y, y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → loc8 y = loc3 y := by
      intro y h1 h2 h3 h4 h5
      simp [hloc8, hloc7, hloc6, hloc5, Function.update_apply, h2, h3, h4, h5, c_o y h1 h2]
    have hR8 : Regs I loc8 := regs_congr I loc3 loc8 hR3 (fun y hy => d_o y (by omega)
      (by omega) (by omega) (by omega) (by omega))
    have hsb : sOf I p0 L (b - b) = (∅, fun j => I.d j + 1) := by
      rw [Nat.sub_self]; exact sOf_zero I p0 L
    refine ends_seqB (k * J + 4 * k + 4) (R := JobInv I L a b p0 μ 0)
      (ends_mono (job_loop I hok π hl L a b p0 μ hstμ hLlen hLπ hLnd hbn hp0pos hp0d (b - a) _
        ⟨b, by omega, by omega, le_rfl, ?_, hR8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          fun _ _ => rfl, ?_⟩) (le_of_eq (by ring)) (fun _ h => h)) ?_
      (by simp [jobField_cost]; omega)
    all_goals try dsimp only
    · simp [hloc8, hloc7, hloc6, hloc5, c12]
    · rw [d_o 10 (by omega) (by omega) (by omega) (by omega) (by omega), b10]
    · rw [d_o 11 (by omega) (by omega) (by omega) (by omega) (by omega), b11]
    · simp [hloc8, hloc7, hloc6, hloc5, c12]
    · rw [hsb]; simp [hloc8, hloc7, hloc6, hloc5]
    · rw [hsb]; simp [hloc8, hloc7, hloc6]
    · rw [hsb]; simp [hloc8, hloc7]
    · rw [hsb]; exact heapAt_empty I _
    · rw [hsb]; intro i h1 h2; simp at h2; omega
    · rw [hsb]; intro j hj; simp at hj
    · intro j; rw [hsb]; simp
    rintro ⟨loc9, μ9⟩ ⟨u, hu0, hau, hub, e16, hR9, e10, e11, e12, -, -, -, -, -, -, efx, eend⟩
    dsimp only at hu0 hau hub e16 hR9 e10 e11 e12 efx eend
    have hua : u = a := by omega
    subst hua
    refine ends_setV (by simp) (by simp [jobField_cost]; omega) ?_
    intro loc10 hloc10
    refine ends_skip ?_
    -- the new invariant
    have hbaL : u - u = 0 := Nat.sub_self u
    have htake : L.take (b - u) = L := by rw [show b - u = L.length by omega]; exact List.take_length
    have hsfull : sOf I p0 L (b - u) = L.foldl (heapStep I p0) (∅, fun j => I.d j + 1) := by
      rw [show b - u = L.length by omega]; exact sOf_full I p0 L
    have hposL : ∀ j : Fin I.n, I.p j = p0 → j ∈ π.take b ∧ j ∉ π.take u := by
      intro j hj
      obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.1 (mem_of_perm I π hl hnd j)
      have hia : u ≤ i := by
        by_contra h
        have := hbd i u hi haπ (by omega) le_rfl
        rw [hij] at this; omega
      have hib : i < b := by
        by_contra h
        have := hgt i hi (by omega)
        rw [hij] at this; omega
      refine ⟨(mem_take_iff I π b j).2 ⟨i, hi, hib, hij⟩, ?_⟩
      intro hm
      obtain ⟨i', hi', hi'a, hij'⟩ := (mem_take_iff I π u j).1 hm
      have := hnd.getElem_inj_iff.1 (hij.trans hij'.symm)
      omega
    have hnegL : ∀ j : Fin I.n, I.p j ≠ p0 → (j ∈ π.take b ↔ j ∈ π.take u) := by
      intro j hj
      rw [mem_take_iff, mem_take_iff]
      constructor
      · rintro ⟨i, hi, hib, rfl⟩
        refine ⟨i, hi, ?_, rfl⟩
        by_contra h
        exact hj (heq i hi (by omega) hib)
      · rintro ⟨i, hi, hia, rfl⟩
        exact ⟨i, hi, by omega, rfl⟩
    refine ⟨b, by omega, hbn, by simp [hloc10, e12], ?_, ?_, ?_, ?_⟩
    · rw [hloc10]; exact regs_update I _ _ _ hR9 (by omega)
    · exact fx_trans I μ0 μ μ9 hfx efx
    · intro i i' hi hi' hib hbi'
      by_cases hiu : i < u
      · exact hbd i i' hi hi' hiu (by omega)
      · rw [heq i hi (by omega) hib]
        exact hgt i' hi' hbi'
    · intro j
      dsimp only
      rw [eend j, htake, hsfull]
      by_cases hpj : I.p j = p0
      · obtain ⟨hjb, hju⟩ := hposL j hpj
        have hjL : j ∈ L := (hLmem j).2 hpj
        rw [if_pos hjb, hend j, if_neg hju, heapEndpoints_eq]
        dsimp only
        rw [hpj, ← hL]
        by_cases hjs : j ∈ (L.foldl (heapStep I p0) (∅, fun j => I.d j + 1)).1
        · rw [if_neg (fun h => h.2 hjs), if_pos hjs]
        · rw [if_pos ⟨hjL, hjs⟩, if_neg hjs]
      · have hjL : j ∉ L := fun h => hpj ((hLmem j).1 h)
        rw [if_neg (fun h => hjL h.1), hend j]
        by_cases hju : j ∈ π.take u
        · rw [if_pos hju, if_pos ((hnegL j hpj).2 hju)]
        · rw [if_neg hju, if_neg (fun h => hju ((hnegL j hpj).1 h))]
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l2] at hc
    have : a = I.n := by push_cast at hc; omega
    subst this
    exact ⟨I.n, by omega, le_rfl, l10, hR, hfx, hbd, hend⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Outer

section -- Solutions.WIP_LM32H_Spec
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- Child 3: the heap phase computes the reverse-heap endpoints `heapEndpoints`. -/
theorem heap_spec : ∃ K : ℕ, ∀ (m : ℕ), 1 ≤ m → ∀ (I : TardyJobs.Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (P : Program) (d : ℕ),
    (lim.space : ℤ) ≤ lim.word → ((wordBase I : ℤ) ^ 2) ≤ lim.word →
    header I + 16 + 5 * I.n + 2 ≤ lim.space →
    ∀ (loc μ : ℕ → ℤ) (π : List (Fin I.n)), π.length = I.n → π.Nodup →
      π.Pairwise (fun i j => I.p i < I.p j ∨ (I.p i = I.p j ∧ i < j)) →
      loc 1 = m → loc 2 = I.n → loc 4 = header I + 16 → loc 5 = header I + 16 + I.n →
      loc 7 = header I + 16 + 3 * I.n → loc 8 = header I + 16 + 4 * I.n + 1 →
      loc 9 = dmax I →
      (∀ a < header I, μ a = memOf (encode I) a) →
      (∀ i : Fin I.n, μ (header I + 16 + i) = I.p i) →
      (∀ i (hi : i < π.length), μ (header I + 16 + I.n + i) = (π[i] : ℕ)) →
      (∀ i, 1 ≤ i → i ≤ I.n → μ (header I + 16 + 4 * I.n + 1 + i) = (i / 2 : ℕ)) →
    Ends lim P d (statements heapPhase) ⟨loc, μ⟩ (K * I.n * (Nat.clog 2 I.n + 1)) fun σ =>
      σ.loc 0 = header I + 16 ∧
      (∀ j : Fin I.n, σ.mem (header I + 16 + j) = heapEndpoints I j) ∧
      ∀ a < header I + 16, σ.mem a = μ a := by
  refine ⟨1000, ?_⟩
  intro m hm I hn lim P d hw hw2 hsp loc μ π hl hnd hs l1 l2 l4 l5 l7 l8 l9 hin hA hπ hpar
  have hh : header I = 2 + 3 * I.n := rfl
  have hok : Ok I lim := ⟨hm, hn, hw, hw2, hsp⟩
  have hR : Regs I loc := by
    refine ⟨l1, l2, ?_, ?_, ?_, ?_, l9⟩
    · rw [l4, hh]; push_cast; ring
    · rw [l5, hh]; push_cast; ring
    · rw [l7, hh]; push_cast; ring
    · rw [l8, hh]; push_cast; ring
  have hst : Static I π μ := by
    refine ⟨jobMem_of I μ hin, ?_, ?_⟩
    · intro i hi
      have := hπ i hi
      rw [hh] at this
      rw [show 18 + 4 * I.n + i = 2 + 3 * I.n + 16 + I.n + i by omega]; exact this
    · intro i h1 h2
      have := hpar i h1 h2
      rw [hh] at this
      rw [show 19 + 7 * I.n + i = 2 + 3 * I.n + 16 + 4 * I.n + 1 + i by omega]; exact this
  have hs' : π.Pairwise (SortR I) := hs
  rw [heapPhase_eq]
  simp only [statements_cons, statements_nil]
  set B := blockCost I.n with hB
  have hBle : B ≤ 900 * (Nat.clog 2 I.n + 1) := by
    rw [hB]; unfold blockCost jobCost
    have := Nat.log_le_clog 2 I.n
    nlinarith
  have hT : 2 + (I.n * (3 + 1 + B) + 3 + 1) + 4 ≤ 1000 * I.n * (Nat.clog 2 I.n + 1) := by
    have h1 : I.n * B ≤ I.n * (900 * (Nat.clog 2 I.n + 1)) := Nat.mul_le_mul_left _ hBle
    nlinarith
  refine ends_mono (T := 2 + (I.n * (3 + 1 + B) + 3 + 1) + 4) ?_ hT (fun _ h => h)
  refine ends_setV (by simp; omega) (by simp) ?_
  intro loc1 hloc1
  refine ends_seqB (I.n * (3 + 1 + B) + 3 + 1) (R := OutInv I π μ 0)
    (outer_loop I hok π hl hnd hs' μ hst I.n _ ⟨0, by omega, by omega, by simp [hloc1],
      by rw [hloc1]; exact regs_update I _ _ _ hR (by omega), fun _ _ => rfl,
      fun i i' _ _ h => absurd h (by omega), ?_⟩) ?_ (by simp; omega)
  · intro j
    simp only [List.take_zero, List.not_mem_nil, if_false]
    have := hA j
    rw [hh] at this
    rw [show 18 + 3 * I.n + (j : ℕ) = 2 + 3 * I.n + 16 + j by omega]; exact this
  rintro ⟨loc2, μ2⟩ ⟨a, ha0, han, -, hR2, hfx, -, hend⟩
  dsimp only at ha0 han hR2 hfx hend
  have : a = I.n := by omega
  subst this
  obtain ⟨-, -, r4, -, -, -, -⟩ := hR2
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc3 hloc3
  refine ends_skip ?_
  refine ⟨?_, ?_, ?_⟩
  · simp [hloc3, r4, hh]; ring
  · intro j
    dsimp only
    have := hend j
    rw [if_pos (by rw [List.take_of_length_le (by omega)]; exact mem_of_perm I π hl hnd j)]
      at this
    rw [hh, show 2 + 3 * I.n + 16 + (j : ℕ) = 18 + 3 * I.n + j by omega]; exact this
  · intro a ha
    exact hfx a (Or.inl (by rw [hh] at ha; omega))

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Spec

section -- Solutions.WIP_LM32F_Final
set_option autoImplicit false

namespace LawlerCompress.LM32F
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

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

theorem wordBase_ge {m : ℕ} (hm : 1 ≤ m) (I : TardyJobs.Instance m) (hn : 1 ≤ I.n) :
    2 * I.n + 4 ≤ wordBase I := by
  have hW : I.n ≤ totalWeight I := by
    unfold totalWeight
    calc I.n = ∑ _j : Fin I.n, 1 := by simp
      _ ≤ ∑ j, I.w j := Finset.sum_le_sum fun j _ => I.w_pos j
  have hd : 1 ≤ dmax I := by
    have j : Fin I.n := ⟨0, hn⟩
    exact le_trans (I.p_pos j) (le_trans (I.p_le_d j)
      (Finset.le_sup (f := I.d) (Finset.mem_univ j)))
  unfold wordBase
  omega

set_option maxHeartbeats 1000000 in
theorem lemma_3_2 :
    ∃ P : Light.Program, ∃ D C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ m : ℕ, 1 ≤ m → ∀ I : TardyJobs.Instance m, 1 ≤ I.n → EDD I →
      ∃ S : ℕ, S ≤ C * I.n ∧
        Light.Ends (limits I c S D) P 0 entry (start I)
          ⌊(C : ℝ) * I.n * (1 + Real.log I.n)⌋₊ (EndpointOutput I S) := by
  obtain ⟨K1, h1⟩ := LM32I.init_spec
  obtain ⟨K2, h2⟩ := LM32S.sort_spec
  obtain ⟨K3, h3⟩ := LM32H.heap_spec
  refine ⟨endpointProgram, 1, K1 + 2 * K2 + 2 * K3 + 30, 2, by omega, by omega, ?_⟩
  intro m hm I hn hedd
  set n := I.n with hn_def
  set S := header I + 16 + 5 * n + 2 with hS
  have hhead : header I = 2 + 3 * n := rfl
  refine ⟨S, ?_, ?_⟩
  · rw [hS, hhead]; nlinarith
  set lim := limits I 2 S 1 with hlim
  have hB := wordBase_ge hm I hn
  have hw : (lim.space : ℤ) ≤ lim.word := by
    simp only [hlim, limits, hS, hhead]
    have : ((2 + 3 * n + 16 + 5 * n + 2 : ℕ) : ℤ) ≤ ((2 * n + 4 : ℕ) : ℤ) ^ 2 := by
      push_cast; nlinarith
    calc ((2 + 3 * n + 16 + 5 * n + 2 : ℕ) : ℤ) ≤ ((2 * n + 4 : ℕ) : ℤ) ^ 2 := this
      _ ≤ (wordBase I : ℤ) ^ 2 := by gcongr
  have hw2 : ((wordBase I : ℤ) ^ 2) ≤ lim.word := le_rfl
  have hsp : header I + 16 + 5 * n + 2 ≤ lim.space := le_rfl
  set cl := Nat.clog 2 n
  -- time budget
  set T := K1 * n + K2 * n * (cl + 1) + K3 * n * (cl + 1) with hT
  have hTle : 2 + T ≤ ⌊((K1 + 2 * K2 + 2 * K3 + 30 : ℕ) : ℝ) * n * (1 + Real.log n)⌋₊ := by
    apply Nat.le_floor
    have hb := nclog_le n hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e1 : ((K2 * n * (cl + 1) : ℕ) : ℝ) = K2 * ((n * (cl + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have e2 : ((K3 * n * (cl + 1) : ℕ) : ℝ) = K3 * ((n * (cl + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have hK2 : (0 : ℝ) ≤ K2 := by positivity
    have hK3 : (0 : ℝ) ≤ K3 := by positivity
    have hK1 : (0 : ℝ) ≤ K1 := by positivity
    have : ((2 + T : ℕ) : ℝ) = 2 + K1 * n + ((K2 * n * (cl + 1) : ℕ) : ℝ)
        + ((K3 * n * (cl + 1) : ℕ) : ℝ) := by
      rw [hT]; push_cast; ring
    rw [this, e1, e2]
    have hx : (n : ℝ) ≤ n * (1 + Real.log n) := by nlinarith
    have h2le := mul_le_mul_of_nonneg_left hb hK2
    have h3le := mul_le_mul_of_nonneg_left hb hK3
    have h1le := mul_le_mul_of_nonneg_left hx hK1
    have hY : 1 ≤ (n : ℝ) * (1 + Real.log n) := by nlinarith
    have hR : (((K1 + 2 * K2 + 2 * K3 + 30 : ℕ) : ℝ) * n * (1 + Real.log n)) =
        K1 * (n * (1 + Real.log n)) + 2 * (K2 * (n * (1 + Real.log n)))
        + 2 * (K3 * (n * (1 + Real.log n))) + 30 * (n * (1 + Real.log n)) := by push_cast; ring
    rw [hR]
    nlinarith
  refine ends_call T (by simp) rfl (by simp [hlim, limits]) ?_ (by simpa using hTle)
  simp only [List.map_nil, start]
  have hsplit : intervalBody = statements (initPhase ++ (sortPhase ++ heapPhase)) :=
    intervalBody_eq
  rw [hsplit, hT, Nat.add_assoc]
  apply ends_statements_append
  refine ends_mono (h1 m I hn lim endpointProgram 1 hw hw2 hsp) le_rfl ?_
  rintro ⟨loc, μ⟩ ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, hin, hd0, hd1, hAP, hpar⟩
  apply ends_statements_append
  refine ends_mono (h2 m I hn lim endpointProgram 1 hw hw2 hsp loc μ l2 l5 l6 hin
    (fun i hi => (hAP ⟨i, hi⟩).2)) le_rfl ?_
  rintro ⟨loc', μ'⟩ ⟨hloc', hmem', π, hπl, hπn, hπs, hπ⟩
  dsimp only at hloc' hmem' hπ
  have hlt : ∀ a, a < header I + 16 + n → μ' a = μ a := fun a ha => hmem' a (Or.inl ha)
  refine ends_mono (h3 m hm I hn lim endpointProgram 1 hw hw2 hsp loc' μ' π hπl hπn hπs
    ((hloc' 1 (by omega)).trans l1) ((hloc' 2 (by omega)).trans l2)
    ((hloc' 4 (by omega)).trans l4) ((hloc' 5 (by omega)).trans l5)
    ((hloc' 7 (by omega)).trans l7) ((hloc' 8 (by omega)).trans l8)
    ((hloc' 9 (by omega)).trans l9)
    (fun a ha => (hlt a (by omega)).trans (hin a ha))
    (fun i => (hlt _ (by omega)).trans (hAP i).1) hπ
    (fun i hi1 hi2 => (hmem' _ (Or.inr (by omega))).trans (hpar i hi1 hi2))) le_rfl ?_
  rintro ⟨loc'', μ''⟩ ⟨h0, hend, -⟩
  dsimp only at h0 hend
  refine ⟨?_, ?_, ?_⟩
  · simp only [Function.update_self, h0]; positivity
  · have hc : ((header I : ℤ) + 16).toNat = header I + 16 := by
      rw [show ((header I : ℤ) + 16) = ((header I + 16 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    simp only [Function.update_self, h0, hc, hS]; omega
  · intro j
    have hc : ((header I : ℤ) + 16).toNat = header I + 16 := by
      rw [show ((header I : ℤ) + 16) = ((header I + 16 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    simp only [Function.update_self, h0]
    rw [hc, hend j]
    exact_mod_cast lemma_3_1 hm I hn hedd j

end LawlerCompress.LM32F

end -- Solutions.WIP_LM32F_Final

open LawlerCompress.TardyJobs in
theorem solution :
    ∃ P : Light.Program, ∃ D C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ m : ℕ, 1 ≤ m → ∀ I : Instance m, 1 ≤ I.n → EDD I →
      ∃ S : ℕ, S ≤ C * I.n ∧
        Light.Ends (limits I c S D) P 0 entry (start I)
          ⌊(C : ℝ) * I.n * (1 + Real.log I.n)⌋₊ (EndpointOutput I S) :=
  LawlerCompress.LM32F.lemma_3_2
