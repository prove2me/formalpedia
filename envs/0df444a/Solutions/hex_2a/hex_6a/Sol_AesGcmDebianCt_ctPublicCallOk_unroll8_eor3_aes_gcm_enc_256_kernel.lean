-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_unroll8_eor3_aes_gcm_enc_256_kernel
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:28:47.648221+00:00
-- url     : https://prove2.me/submissions/9971c28b-3710-4812-bdf6-8f7d09b6f73e

import Definitions.hex_14.hex_ce.Def_Arm64_Leakage
import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

section
/-! # Two runs in lock step: the rules behind every constant-time proof of this mission

`Leakage.ObsEquiv prog arity stop₁ stop₂ s₁ s₂` says the runs from `s₁` and `s₂` reveal the same
observations and stop together. It is proved backwards, one step of both runs at a time:

* `oe_stop`: both runs have stopped;
* `oe_exec`: both runs fetch the same instruction at the same `pc`, it reveals the same values in
  both (`leakedValues`), and the successors are again observationally equivalent;
* `oe_hook`: both runs enter the same hooked function with the same revealed arguments, and the
  hook's results are observationally equivalent;
* `ct_of_rel`: a lemma of the shape "for every pair of related entry states and every continuation
  that is fine on related return states, the pair is fine" gives `ct_subroutine_ok`.

Stop conditions only need to agree on states with equal `pc`, `sp` and status (`StopCompat`);
`SubroutineStop a₁`, `SubroutineStop a₂` do when `a₁`, `a₂` agree on `lr` and `sp`
(`stopCompat_sub`). Loops are plain induction over the iteration index, and a call to a function of
the library is the callee's relational lemma applied with the caller's continuation. -/

set_option autoImplicit false

namespace AesGcmCtLock

open Arm64 Leakage

/-! ## Determinism of a step -/

theorem externAt_none_of_fetch {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : p.fetchMem m pc = some i) : p.externAt? pc = none := by
  unfold Program.fetchMem at h
  cases hx : p.externAt? pc with
  | none => rfl
  | some f => simp [hx] at h

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

/-! ## The observation of one step -/

theorem hookName_none {p : Program} {pc : BitVec 64} (h : p.externAt? pc = none) :
    hookName? p pc = none := by
  unfold Program.externAt? Program.hookAtOff? at h
  rw [Option.or_eq_none_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.findSome?_eq_none_iff] at h1 h2
  unfold hookName?
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro ⟨n, o⟩ hx
    have := h1 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all
  · rintro ⟨n, o⟩ hx
    have := h2 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all

theorem stepObs_exec {p : Program} {ar : String → Nat} {s : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) : stepObs p ar s = (s.pc, leakedValues i s) := by
  unfold stepObs
  rw [hookName_none (externAt_none_of_fetch hf), hf]

/-! ## Stop conditions -/

/-- `stop₁` and `stop₂` agree on states with equal `pc`, `sp` and status. -/
def StopCompat (stop₁ stop₂ : State → Prop) : Prop :=
  ∀ s₁ s₂ : State, s₁.pc = s₂.pc → s₁.sp = s₂.sp → s₁.status = s₂.status → (stop₁ s₁ ↔ stop₂ s₂)

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


/-- One step of the simulation: the stops agree, the observations agree, and each step of the
first run is matched by a step of the second to states again included. -/
theorem obsIncluded_of_step {s₁ s₂ : State} (hstop : stop₁ s₁ ↔ stop₂ s₂)
    (hobs : stepObs p ar s₁ = stepObs p ar s₂)
    (hstep : ∀ s₁', Step p s₁ s₁' → ∃ s₂', Step p s₂ s₂' ∧ ObsIncluded p ar stop₁ stop₂ s₁' s₂') :
    ObsIncluded p ar stop₁ stop₂ s₁ s₂ := by
  intro t f₁ hr
  cases hr with
  | refl => exact ⟨s₂, ObsUntil.refl s₂, hstop⟩
  | @step _ s₁' _ t' hc hs hrest =>
    obtain ⟨s₂', hs₂, hinc⟩ := hstep s₁' hs
    obtain ⟨f₂, hr₂, hiff⟩ := hinc t' f₁ hrest
    refine ⟨f₂, ?_, hiff⟩
    rw [hobs]
    exact ObsUntil.step (fun h => hc (hstop.mpr h)) hs₂ hr₂

/-- Both runs execute instruction `i`, fetched at the same `pc`, revealing the same values. -/
theorem oe_exec (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {i : Instr}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (hf1 : p.fetchMem s₁.mem s₁.pc = some i) (hf2 : p.fetchMem s₂.mem s₂.pc = some i)
    (hl : leakedValues i s₁ = leakedValues i s₂)
    (h : ObsEquiv p ar stop₁ stop₂ (p.evalInst i s₁) (p.evalInst i s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := by
    rw [stepObs_exec hf1, stepObs_exec hf2, hpc, hl]
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_exec_eq hf1 hs]
    exact ⟨_, Step.exec hr2 hf2, h.1⟩
  · intro s₂' hs
    rw [step_exec_eq hf2 hs]
    exact ⟨_, Step.exec hr1 hf1, h.2⟩

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesGcmCtLock
end

section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

end Arm64
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmCtFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmCtFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmCtFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `AesGcmDebianCt.opensslDebianAesGcmCtLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebian

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  AesGcmDebianCt.opensslDebianAesGcmCtLib.program pl ex

theorem lib_text : AesGcmDebianCt.opensslDebianAesGcmCtLib.text = AesGcmDebianCt.opensslDebianAesGcmCtText := by
  unfold AesGcmDebianCt.opensslDebianAesGcmCtLib; rfl

theorem text_code : AesGcmDebianCt.opensslDebianAesGcmCtText.code = AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode := by
  unfold AesGcmDebianCt.opensslDebianAesGcmCtText; rfl

theorem code_length : AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : AesGcmDebianCt.opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_align : AesGcmDebianCt.opensslDebianAesGcmCtText.align = 32 := by unfold AesGcmDebianCt.opensslDebianAesGcmCtText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (AesGcmDebianCt.opensslDebianAesGcmCtLib.text.patched pl).length = 67272 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = AesGcmDebianCt.opensslDebianAesGcmCtLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem textPlaceable {pl : Placement} (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) :
    AesGcmDebianCt.opensslDebianAesGcmCtText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat + 67272 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) (e : String)
    (he : e ∈ AesGcmDebianCt.opensslDebianAesGcmCtText.externs) : 67272 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((AesGcmDebianCt.opensslDebianAesGcmCtText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (AesGcmDebianCt.opensslDebianAesGcmCtText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 67272) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (AesGcmDebianCt.opensslDebianAesGcmCtLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 67272 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := AesGcmDebianCt.opensslDebianAesGcmCtLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((AesGcmDebianCt.opensslDebianAesGcmCtLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (AesGcmDebianCt.opensslDebianAesGcmCtText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 67272 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : AesGcmDebianCt.opensslDebianAesGcmCtText.relocAt? off = none) :
    AesGcmDebianCt.opensslDebianAesGcmCtText.patchedWord pl off = AesGcmDebianCt.opensslDebianAesGcmCtText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : AesGcmDebianCt.opensslDebianAesGcmCtText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : AesGcmDebianCt.opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : AesGcmDebianCt.opensslDebianAesGcmCtText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name AesGcmDebianCt.opensslDebianAesGcmCtText.symbols = some off) :
    AesGcmDebianCt.opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmCtFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega

end AesGcmCtFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

/-- `REV64 Vd.16B`. -/
def rev64 (v : BitVec 128) : BitVec 128 := revD (v.extractLsb' 64 64) ++ revD (v.truncate 64)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmCtFw
end

section
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

def isMem : Instr → Bool
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .simdLdSt1Multi .. => true
  | _ => false

/-- The successful branch of a memory instruction; any other instruction runs as it is. -/
def eff (i : Instr) (s : State) : State :=
  match i with
  | .ldpSimd sz vt1 vt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeVReg128 vt1
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
      (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + stepBytes sz))).advancePC
  | .stpSimd sz vt1 vt2 addr =>
    (wbk (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized sz
      ((evalAddrMode s addr).1 + stepBytes sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC
  | .ldrSimd sz vt addr =>
    ((wbk s (evalAddrMode s addr).2).writeVReg128 vt
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC
  | .strSimd sz vt addr =>
    (wbk (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
      (evalAddrMode s addr).2).advancePC
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let sz := SimdMemSize.ofQ q
    let ea := s.readReg64 rn
    let total := nregs * sz.bytes
    let finish (s' : State) : State :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
        (s'.writeReg64 rn (ea + inc)).advancePC
      else s'.advancePC
    if isLoad then finish (simdLoadRegs sz s.mem nregs vt ea s)
    else finish (s.setMem (simdStoreRegs sz s.readVReg128 nregs vt ea s.mem))
  | i => execInstWithSvc id i s

/-- The accesses of `i` in `s` are permitted. -/
def Ok (i : Instr) (s : State) : Prop :=
  match i with
  | .ldpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .stpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .ldrSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | .strSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _ =>
    checkRegSPAligned s rn = true ∧
      (if isLoad then s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
       else s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
  | _ => True

/-- What every instruction of a block satisfies. -/
def Good (i : Instr) : Prop :=
  ∀ (svc : State → State) (s : State), Ok i s →
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64

def chain (Q : State → Prop) : List Instr → State → Prop
  | [], s => Q s
  | i :: is, s => Ok i s ∧ chain Q is (eff i s)

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

theorem good_ldr (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.ldrSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_str (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.strSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem simdLoadRegs_status_pc (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).status = s.status ∧ (simdLoadRegs sz m n vt ea s).pc = s.pc
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_status_pc sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_multi (l q : Bool) (size : BitVec 2) (n : Nat) (rn : Reg) (post : Bool) (rm vt : BitVec 5) :
    Good (.simdLdSt1Multi l q size n rn post rm vt) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 67272)
    (hrel : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 67272 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : AesGcmDebianCt.opensslDebianAesGcmCtText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

/-- `m'` permits every access that `m` permits. -/
def Mono (m m' : Memory) : Prop :=
  ∀ a n, (m.canRead a n = true → m'.canRead a n = true) ∧
    (m.canWrite a n = true → m'.canWrite a n = true)

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-- The state after running a block. -/
def runI (is : List Instr) (s : State) : State := is.foldl (fun s i => eff i s) s

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

structure Acc where
  base : Option (BitVec 5)
  off : Nat
  len : Nat
  wr : Bool

def baseVal (s : State) : Option (BitVec 5) → BitVec 64
  | some n => s.regs.regs n
  | none => s.sp

def Perm0 (s0 : State) (a : Acc) : Prop :=
  if a.wr then s0.mem.canWrite (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true
  else s0.mem.canRead (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true

/-- `s` relates to the entry state `s0`: base register `n ∈ B` has advanced by `d n`. -/
structure Rel (B : List (BitVec 5)) (s0 : State) (d : BitVec 5 → Nat) (s : State) : Prop where
  regs : ∀ n ∈ B, s.regs.regs n = s0.regs.regs n + BitVec.ofNat 64 (d n)
  sp : s.sp = s0.sp
  al : s.spAligned = true
  mono : Mono s0.mem s.mem

def One (B : List (BitVec 5)) (i : Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) → Ok i s ∧ Rel B s0 d' (eff i s)

def Sim (B : List (BitVec 5)) : List Instr → (BitVec 5 → Nat) → (BitVec 5 → Nat) → List Acc → Prop
  | [], d, d', acc => d = d' ∧ acc = []
  | i :: is, d, d', acc => ∃ d1 a1 a2, One B i d d1 a1 ∧ Sim B is d1 d' a2 ∧ acc = a1 ++ a2

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AesGcmCtFw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AesGcmCtFw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AesGcmCtFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AesGcmCtFw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AesGcmCtFw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem one_ldr_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldrd_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .D64 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldr_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

theorem one_str_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.strSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_ldp_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 16, false⟩, ⟨some n, d n + off.toNat + 16, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (addr_off r hn h31 off),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + off + 16#64 = _
    rw [addr_off r hn h31 off, BitVec.add_assoc, BitVec.ofNat_add (d n + off.toNat) 16]
  · exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldp_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldpSimd .Q128 a b (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩, ⟨some n, d n + 16, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 16#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 16]
  · exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

theorem one_stp_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.stpSimd .Q128 a b (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, true⟩, ⟨some n, d n + 16, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_wr r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 16#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 16]
  · have r1 : Rel B s0 d (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.readVReg128 b))) :=
      rel_of r rfl rfl (Mono.trans (mono_write128 _ _ _) (mono_write128 _ _ _))
    exact rel_of (rel_write r1 hn h31 off) rfl rfl (Mono.refl _)

theorem one_ld1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_st1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_st1_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 vt) d (upd d n (d n + (16#64).toNat))
      [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 vt))) :=
    rel_of r rfl rfl (mono_write128 _ _ _)
  exact rel_of (rel_write r1 hn h31 16#64) rfl rfl (Mono.refl _)

/-- The `n` bytes at `b` may be read. -/
def Rd (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canRead (b + BitVec.ofNat 64 k) len = true

/-- The `n` bytes at `b` may be written. -/
def Wr (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canWrite (b + BitVec.ofNat 64 k) len = true

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-- The bytes `[b + 32, b + 224)` may be read. -/
def RdT (m : Memory) (b : BitVec 64) : Prop :=
  ∀ k len : Nat, 32 ≤ k → k + len ≤ 224 → m.canRead (b + BitVec.ofNat 64 k) len = true

theorem RdT.perm {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
    (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩ := h o len h1 h2

end AesGcmCtKenc
end

section
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 67272)
    (hrel : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-! ## The signed conditions after `cmp a, b` -/

theorem cond_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt ≤ a.toInt) := by
  have h : (AddWithCarry64 a (~~~b) true).2.n = (a - b).msb := by
    show (AddWithCarry64 a (~~~b) true).1.msb = _
    rw [awc_sub]
  have hv : (AddWithCarry64 a (~~~b) true).2.v =
      ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) := by
    show (_ != (AddWithCarry64 a (~~~b) true).1.msb) = _
    rw [awc_sub]; rfl
  have hs : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) =
      a.signExtend 65 - b.signExtend 65 := by
    rw [BitVec.signExtend_not (by omega : 0 < 64), BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have hw : (a.signExtend 65 - b.signExtend 65).toInt = a.toInt - b.toInt := by
    have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
    have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  show ((AddWithCarry64 a (~~~b) true).2.n == (AddWithCarry64 a (~~~b) true).2.v) = _
  rw [h, hv, hs]
  have m65 : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt - b.toInt < 0) := by
    rw [BitVec.msb_eq_toInt, hw]
  have m64 : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [m65, m64, BitVec.toInt_sub]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have key : (decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) ==
      (decide (a.toInt - b.toInt < 0) != decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0))) =
      !(decide (a.toInt - b.toInt < 0)) := by
    cases decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) <;>
      cases decide (a.toInt - b.toInt < 0) <;> rfl
  rw [key, ← decide_not, decide_eq_decide]
  omega

theorem cond_lt (a b : BitVec 64) :
    ConditionHolds .LT (AddWithCarry64 a (~~~b) true).2 = decide (a.toInt < b.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .LT ps = !(ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, ← decide_not, decide_eq_decide]
  omega

theorem cond_gt (a b : BitVec 64) :
    ConditionHolds .GT (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt < a.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .GT ps = (!ps.z && ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, res_eq]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AesGcmCtKenc
end

section
/-! # Two runs through a straight-line block

`PEq s₁ s₂`: equal `pc`, `sp`, general registers and flags. For the instructions this kernel
executes (`pubOk`), `PEq` states leak the same values and stay `PEq`: no instruction moves memory or
vector contents into a general register or the flags. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtLock

/-- The registers, `sp` and flags of the results agree. -/
structure QEq (s₁ s₂ : State) : Prop where
  sp : s₁.sp = s₂.sp
  regs : s₁.regs = s₂.regs
  pstate : s₁.pstate = s₂.pstate

/-- The instructions of the kernel's blocks. -/
def pubOk : Instr → Bool
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .simdLdSt1Multi .. => true
  | .aes .. | .cryptoSha3FourReg .. | .simdExt .. | .simdImmShift ..
  | .simdPermute .. | .simdPmull .. | .simdThreeSame .. | .simdTwoRegMisc .. => true
  | .simdInsDup _ op _ imm4 _ _ => op || imm4 == 3#4
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift .. | .logicalImm .. | .bitfield ..
  | .condSelect .. | .dataProc2 _ .LSRV .. | .hint .. => true
  | _ => false

theorem readReg64_peq {s₁ s₂ : State} (h : QEq s₁ s₂) (r : Reg) : s₁.readReg64 r = s₂.readReg64 r := by
  unfold State.readReg64; rw [h.regs, h.sp]

theorem readReg32_peq {s₁ s₂ : State} (h : QEq s₁ s₂) (r : Reg) : s₁.readReg32 r = s₂.readReg32 r := by
  unfold State.readReg32; rw [readReg64_peq h]

theorem readReg_peq {s₁ s₂ : State} (h : QEq s₁ s₂) (w : RegWidth) (r : Reg) :
    s₁.readReg w r = s₂.readReg w r := by
  unfold State.readReg; cases w <;> simp only [readReg64_peq h, readReg32_peq h]

theorem addr_peq {s₁ s₂ : State} (h : QEq s₁ s₂) (a : AddrMode) :
    evalAddrMode s₁ a = evalAddrMode s₂ a := by
  cases a <;> simp [evalAddrMode, readReg64_peq h, readReg32_peq h]

/-- The same registers, stack pointer and flags. -/
def Same (s t : State) : Prop :=
  t.regs = s.regs ∧ t.sp = s.sp ∧ t.pstate = s.pstate ∧ t.mem = s.mem

theorem simdLoadRegs_same (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State), Same s (simdLoadRegs sz m n vt ea s)
  | 0, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_same sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem same_ite {s a b : State} {c : Prop} [Decidable c] (h1 : Same s a) (h2 : Same s b) :
    Same s (if c then a else b) := by split <;> assumption

/-- Vector instructions other than loads and stores leave registers, `sp` and flags alone. -/
def isVec : Instr → Bool
  | .simdInsDup _ op _ imm4 _ _ => op || imm4 == 3#4
  | .aes .. | .cryptoSha3FourReg .. | .simdExt .. | .simdImmShift ..
  | .simdPermute .. | .simdPmull .. | .simdThreeSame .. | .simdTwoRegMisc .. => true
  | _ => false

set_option maxHeartbeats 4000000 in
theorem same_aes (op a b) (s : State) : Same s (execInstWithSvc id (.aes op a b) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_cryptoSha3FourReg (x a b c d) (s : State) : Same s (execInstWithSvc id (.cryptoSha3FourReg x a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdExt (q a b c d) (s : State) : Same s (execInstWithSvc id (.simdExt q a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdImmShift (q a b c d e f) (s : State) : Same s (execInstWithSvc id (.simdImmShift q a b c d e f) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

theorem same_simdInsDup (q op : Bool) (b : BitVec 5) (c : BitVec 4) (d e : BitVec 5)
    (h : (op || c == 3#4) = true) (s : State) :
    Same s (execInstWithSvc id (.simdInsDup q op b c d e) s) := by
  have h1 : (!op && c == 0b0111#4) = false := by
    cases op <;> simp_all
  have h2 : (!op && c == 0b0101#4) = false := by
    cases op <;> simp_all
  simp only [execInstWithSvc, h1, h2, Bool.false_and, Bool.false_eq_true, if_false]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split)

set_option maxHeartbeats 4000000 in
theorem same_simdPermute (q a b c d e) (s : State) : Same s (execInstWithSvc id (.simdPermute q a b c d e) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdPmull (q a b c d) (s : State) : Same s (execInstWithSvc id (.simdPmull q a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdThreeSame (q a b c d e f) (s : State) : Same s (execInstWithSvc id (.simdThreeSame q a b c d e f) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdTwoRegMisc (q a b c d e) (s : State) : Same s (execInstWithSvc id (.simdTwoRegMisc q a b c d e) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

theorem vec_same (i : Instr) (hi : isVec i = true) (s : State) : Same s (execInstWithSvc id i s) := by
  cases i <;> simp only [isVec, Bool.false_eq_true] at hi
  case aes => exact same_aes ..
  case cryptoSha3FourReg => exact same_cryptoSha3FourReg ..
  case simdExt => exact same_simdExt ..
  case simdImmShift => exact same_simdImmShift ..
  case simdInsDup => exact same_simdInsDup _ _ _ _ _ _ hi _
  case simdPermute => exact same_simdPermute ..
  case simdPmull => exact same_simdPmull ..
  case simdThreeSame => exact same_simdThreeSame ..
  case simdTwoRegMisc => exact same_simdTwoRegMisc ..


theorem qeq_write {s₁ s₂ : State} (h : QEq s₁ s₂) (r : Reg) (v : BitVec 64) :
    QEq (s₁.writeReg64 r v) (s₂.writeReg64 r v) := by
  cases r <;> simp only [State.writeReg64] <;> (try split)
  all_goals first
    | exact h
    | exact ⟨rfl, h.regs, h.pstate⟩
    | exact ⟨h.sp, by show _ = _; rw [h.regs], h.pstate⟩

theorem qeq_wbk {s₁ s₂ : State} (h : QEq s₁ s₂) (wb : Option (Reg × BitVec 64)) :
    QEq (wbk s₁ wb) (wbk s₂ wb) := by
  rcases wb with _ | ⟨r, v⟩
  · exact h
  · exact qeq_write h r v

theorem qeq_writeReg {s₁ s₂ : State} (h : QEq s₁ s₂) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    QEq (s₁.writeReg w r v) (s₂.writeReg w r v) := by
  unfold State.writeReg; exact qeq_write h r _

theorem qeq_adv {s₁ s₂ : State} (h : QEq s₁ s₂) : QEq s₁.advancePC s₂.advancePC :=
  ⟨h.sp, h.regs, h.pstate⟩

theorem qeq_same {s₁ s₂ t₁ t₂ : State} (h : QEq s₁ s₂) (h1 : Same s₁ t₁) (h2 : Same s₂ t₂) :
    QEq t₁ t₂ :=
  ⟨by rw [h1.2.1, h2.2.1, h.sp], by rw [h1.1, h2.1, h.regs], by rw [h1.2.2.1, h2.2.2.1, h.pstate]⟩

theorem qeq_setP {s₁ s₂ : State} (h : QEq s₁ s₂) (ps : PState) :
    QEq (s₁.setPState ps) (s₂.setPState ps) := ⟨h.sp, h.regs, rfl⟩

/-- Integer instructions. -/
def isInt : Instr → Bool
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift .. | .logicalImm .. | .bitfield ..
  | .condSelect .. | .dataProc2 _ .LSRV .. | .hint .. => true
  | _ => false

set_option maxHeartbeats 4000000 in
theorem int_qeq (i : Instr) (hi : isInt i = true) {s₁ s₂ : State} (h : QEq s₁ s₂) :
    QEq (execInstWithSvc id i s₁) (execInstWithSvc id i s₂) := by
  cases i <;> simp only [isInt, Bool.false_eq_true] at hi
  all_goals
    simp only [execInstWithSvc, execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execCondSelect, execDataProc2, readReg_peq h,
      readReg64_peq h, readReg32_peq h, h.pstate]
  all_goals
    repeat' (first | exact h | apply qeq_adv | apply qeq_setP | apply qeq_writeReg | apply qeq_write | split | exact ⟨h.sp, h.regs, rfl⟩)

end AesGcmCtKenc
end

section
/-! # The block rule

Two runs in `PEq` states, both permitted to run the block `is` (`chain`), reveal the same
observations through it and are again `PEq` after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtLock

theorem qeq_vreg {s₁ s₂ : State} (h : QEq s₁ s₂) (i : BitVec 5) (a b : BitVec 128) :
    QEq (s₁.writeVReg128 i a) (s₂.writeVReg128 i b) := ⟨h.sp, h.regs, h.pstate⟩

theorem eff_qeq (i : Instr) (hi : pubOk i = true) {s₁ s₂ : State} (h : QEq s₁ s₂) :
    QEq (eff i s₁) (eff i s₂) := by
  by_cases hv : isVec i = true
  · have e : ∀ s : State, eff i s = execInstWithSvc id i s := by
      intro s; cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
    rw [e, e]; exact qeq_same h (vec_same i hv _) (vec_same i hv _)
  by_cases hn : isInt i = true
  · have e : ∀ s : State, eff i s = execInstWithSvc id i s := by
      intro s; cases i <;> first | rfl | (simp only [isInt, Bool.false_eq_true] at hn)
    rw [e, e]; exact int_qeq i hn h
  cases i with
  | ldpSimd sz a b addr =>
    simp only [eff, addr_peq h addr]
    exact qeq_adv (qeq_vreg (qeq_vreg (qeq_wbk h _) _ _ _) _ _ _)
  | ldrSimd sz a addr =>
    simp only [eff, addr_peq h addr]
    exact qeq_adv (qeq_vreg (qeq_wbk h _) _ _ _)
  | stpSimd sz a b addr =>
    simp only [eff, addr_peq h addr]
    refine qeq_adv (qeq_wbk ?_ _)
    exact ⟨h.sp, h.regs, h.pstate⟩
  | strSimd sz a addr =>
    simp only [eff, addr_peq h addr]
    refine qeq_adv (qeq_wbk ?_ _)
    exact ⟨h.sp, h.regs, h.pstate⟩
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    simp only [eff, readReg64_peq h]
    cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact ⟨h.sp, h.regs, h.pstate⟩
    · refine qeq_adv (qeq_write ?_ _ _)
      exact ⟨h.sp, h.regs, h.pstate⟩
    all_goals
      have h1 := simdLoadRegs_same (SimdMemSize.ofQ q) s₁.mem nregs vt (s₂.readReg64 rn) s₁
      have h2 := simdLoadRegs_same (SimdMemSize.ofQ q) s₂.mem nregs vt (s₂.readReg64 rn) s₂
      have h3 := qeq_same h h1 h2
    · exact qeq_adv h3
    · exact qeq_adv (qeq_write h3 _ _)
  | dataProc2 w op rd rn rm => cases op <;> simp_all [pubOk, isInt]
  | _ => simp_all [pubOk, isVec, isInt]

section
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}

end
end AesGcmCtKenc
end

section
/-! # Computed side conditions of the straight-line blocks

* `checkSeg`: every access of a block lies in one of the given regions, relative to the base
  registers (computed from the instruction list), so the block is permitted (`chain_fast`).
* `runI_regs`: a register no instruction writes is unchanged.
* `runI_filter`: registers, `sp` and flags after a block are those after its non-vector
  instructions.
* `slice_sub`: a part of a code slice. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw Leakage

/-! ## Register frames -/

def intDest : Instr → Option Reg
  | .addSubImm _ _ rd _ _ _ => some rd
  | .addSubShift _ _ rd _ _ _ _ => some rd
  | .moveWide _ _ rd _ _ => some rd
  | .logicalShift _ _ rd _ _ _ _ => some rd
  | .logicalImm _ _ rd _ _ => some rd
  | .bitfield _ _ rd _ _ _ => some rd
  | .condSelect _ _ rd _ _ _ => some rd
  | .dataProc2 _ _ rd _ _ => some rd
  | _ => none

/-- `t` has the memory of `s`, and its `sp` and register `n` unless `r` names them. -/
def Fr1 (r : Option Reg) (s t : State) : Prop :=
  t.mem = s.mem ∧ (r ≠ some .sp → t.sp = s.sp) ∧
    ∀ n : BitVec 5, r ≠ some (.gpr n) → t.regs.regs n = s.regs.regs n

theorem fr1_refl (r : Option Reg) (s : State) : Fr1 r s s := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem writeReg64_fr (s : State) (r : Reg) (v : BitVec 64) : Fr1 (some r) s (s.writeReg64 r v) := by
  cases r with
  | gpr i =>
    simp only [State.writeReg64]
    split
    · exact fr1_refl _ _
    · refine ⟨rfl, fun _ => rfl, fun n hn => ?_⟩
      have hne : n ≠ i := fun e => hn (by rw [e])
      have := AesGcmCtFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs i v
      rw [AesGcmCtFw.mkS_self, if_neg (by simp_all)] at this
      have e : s.writeReg64 (.gpr i) v = { s with regs := ⟨upd s.regs.regs i v⟩ } := this
      simp only [State.writeReg64] at e
      rw [if_neg (by simp_all)] at e
      rw [e]; exact upd_ne _ _ hne
  | sp => exact ⟨rfl, fun h => absurd rfl h, fun _ _ => rfl⟩
  | xzr => exact fr1_refl _ _

set_option maxHeartbeats 4000000 in
theorem int_frame (i : Instr) (hi : isInt i = true) (s : State) : Fr1 (intDest i) s (eff i s) := by
  have e : eff i s = execInstWithSvc id i s := by
    cases i <;> first | rfl | (simp only [isInt, Bool.false_eq_true] at hi)
  rw [e]
  have w : ∀ (t : State) (r : Reg) (wd : RegWidth) (v : BitVec 64), Fr1 (some r) s t →
      Fr1 (some r) s (t.writeReg wd r v) := fun t r wd v h => by
    have k := writeReg64_fr t r (match wd with | .W32 => (v.truncate 32).zeroExtend 64 | .W64 => v)
    exact ⟨k.1.trans h.1, fun x => (k.2.1 x).trans (h.2.1 x),
      fun n x => (k.2.2 n x).trans (h.2.2 n x)⟩
  have a : ∀ (t : State) (r : Option Reg), Fr1 r s t → Fr1 r s t.advancePC := fun _ _ h => h
  have p : ∀ (t : State) (r : Option Reg) (ps : PState), Fr1 r s t → Fr1 r s (t.setPState ps) :=
    fun _ _ _ h => h
  cases i <;> simp only [isInt, Bool.false_eq_true] at hi
  all_goals
    simp only [execInstWithSvc, execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execCondSelect, execDataProc2, intDest]
  all_goals
    repeat' (first
      | with_reducible apply a | with_reducible apply p | with_reducible apply w
      | with_reducible exact writeReg64_fr _ _ _ | with_reducible exact fr1_refl _ _ | split)

def isGpr (d : Option Reg) (r : BitVec 5) : Bool :=
  match d with | some (.gpr n) => n == r | _ => false

def notSp (d : Option Reg) : Bool := match d with | some .sp => false | _ => true

theorem notSp_ne {d : Option Reg} (h : notSp d = true) : d ≠ some .sp := by
  intro e; rw [e] at h; cases h

/-- `i` may change general register `r`. -/
def writesReg (i : Instr) (r : BitVec 5) : Bool :=
  if isVec i then false
  else if isInt i then isGpr (intDest i) r
  else match i with
    | .ldrSimd _ _ a | .strSimd _ _ a | .ldpSimd _ _ _ a | .stpSimd _ _ _ a =>
      match a with
      | .Offset .. => false
      | .PostIndex (.gpr n) _ => n == r
      | .PreIndex (.gpr n) _ => n == r
      | .PostIndex .sp _ => false
      | .PreIndex .sp _ => false
      | _ => true
    | .simdLdSt1Multi _ _ _ _ rn postIdx _ _ =>
      if postIdx then (match rn with | .gpr n => n == r | .sp => false | .xzr => false) else false
    | _ => true

theorem wbk_regs (s : State) (b : Reg) (v : BitVec 64) (r : BitVec 5) (h : b ≠ .gpr r) :
    (wbk s (some (b, v))).regs.regs r = s.regs.regs r :=
  (writeReg64_fr s b v).2.2 r (fun e => h (Option.some.inj e))

theorem eff_regs (i : Instr) (r : BitVec 5) (h : writesReg i r = false) (s : State) :
    (eff i s).regs.regs r = s.regs.regs r := by
  by_cases hv : isVec i = true
  · have e : eff i s = execInstWithSvc id i s := by
      cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
    rw [e, (vec_same i hv s).1]
  by_cases hn : isInt i = true
  · refine (int_frame i hn s).2.2 r (fun e => ?_)
    unfold writesReg at h
    rw [if_neg hv, if_pos hn, e] at h
    simp [isGpr] at h
  unfold writesReg at h
  rw [if_neg hv, if_neg hn] at h
  have addr : ∀ a : AddrMode, (match a with
      | .Offset .. => false
      | .PostIndex (.gpr n) _ => n == r
      | .PreIndex (.gpr n) _ => n == r
      | .PostIndex .sp _ => false
      | .PreIndex .sp _ => false
      | _ => true) = false → ∀ t : State,
      (wbk t (evalAddrMode t a).2).regs.regs r = t.regs.regs r := by
    intro a ha t
    cases a with
    | Offset b o => rfl
    | PostIndex b o =>
      cases b with
      | gpr n => exact wbk_regs _ _ _ _ (fun e => by cases e; simp at ha)
      | sp => exact wbk_regs _ _ _ _ (fun e => by cases e)
      | xzr => simp at ha
    | PreIndex b o =>
      cases b with
      | gpr n => exact wbk_regs _ _ _ _ (fun e => by cases e; simp at ha)
      | sp => exact wbk_regs _ _ _ _ (fun e => by cases e)
      | xzr => simp at ha
    | UnscaledOffset => simp at ha
    | RegOffset => simp at ha
  cases i with
  | ldpSimd sz a b ad => exact addr ad h s
  | ldrSimd sz a ad => exact addr ad h s
  | stpSimd sz a b ad =>
    exact addr ad h (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s ad).1
      (s.readVReg128 a)).writeSimdSized sz ((evalAddrMode s ad).1 + stepBytes sz)
      (s.readVReg128 b)))
  | strSimd sz a ad =>
    exact addr ad h (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s ad).1 (s.readVReg128 a)))
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    have fin : ∀ t : State, t.regs = s.regs → ∀ v : BitVec 64,
        ((if postIdx then (t.writeReg64 rn v).advancePC else t.advancePC) : State).regs.regs r =
          s.regs.regs r := by
      intro t ht v
      cases postIdx with
      | false => show t.regs.regs r = _; rw [ht]
      | true =>
        show (t.writeReg64 rn v).regs.regs r = _
        rw [(writeReg64_fr t rn v).2.2 r (fun e => ?_), ht]
        cases Option.some.inj e
        simp at h
    cases isLoad with
    | true =>
      exact fin _ (simdLoadRegs_same (SimdMemSize.ofQ q) s.mem nregs vt (s.readReg64 rn) s).1 _
    | false =>
      exact fin (s.setMem (simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 nregs vt
        (s.readReg64 rn) s.mem)) rfl _
  | _ => simp [isVec, isInt] at h hv hn ⊢ <;> simp_all

theorem runI_cons (i : Instr) (is : List Instr) (s : State) :
    runI (i :: is) s = runI is (eff i s) := rfl

theorem runI_regs (r : BitVec 5) : ∀ (is : List Instr) (s : State),
    is.all (fun i => !writesReg i r) = true → (runI is s).regs.regs r = s.regs.regs r
  | [], _, _ => rfl
  | i :: is, s, h => by
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [runI_cons, runI_regs r is _ h.2, eff_regs i r h.1]

theorem runI_filter : ∀ (is : List Instr) (s t : State), is.all pubOk = true → QEq s t →
    QEq (runI is s) (runI (is.filter fun i => !isVec i) t)
  | [], _, _, _, h => h
  | i :: is, s, t, hp, h => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    by_cases hv : isVec i = true
    · rw [List.filter_cons_of_neg (by simp [hv]), runI_cons]
      refine runI_filter is _ t hp.2 ?_
      have e : eff i s = execInstWithSvc id i s := by
        cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
      have S := vec_same i hv s
      rw [← e] at S
      exact ⟨S.2.1.trans h.sp, S.1.trans h.regs, S.2.2.1.trans h.pstate⟩
    · rw [List.filter_cons_of_pos (by simp [hv]), runI_cons, runI_cons]
      exact runI_filter is _ _ hp.2 (eff_qeq i hp.1 h)

/-! ## Permissions of a block -/

def pureOk (B : List (BitVec 5)) (i : Instr) : Bool :=
  (isVec i || (isInt i && notSp (intDest i))) && B.all (fun n => !writesReg i n)

abbrev Disp := BitVec 5 → Nat

def pureStep (B : List (BitVec 5)) (i : Instr) (d : Disp) : Option (Disp × List Acc) :=
  if pureOk B i then some (d, []) else none

def based (B : List (BitVec 5)) (n : BitVec 5) : Bool := decide (n ∈ B) && n != 31#5

def stepD (B : List (BitVec 5)) (i : Instr) (d : Disp) : Option (Disp × List Acc) :=
  match i with
  | .ldrSimd .Q128 _ (.Offset (.gpr n) off) =>
    if based B n then some (d, [⟨some n, d n + off.toNat, 16, false⟩]) else none
  | .ldrSimd .D64 _ (.Offset (.gpr n) off) =>
    if based B n then some (d, [⟨some n, d n + off.toNat, 8, false⟩]) else none
  | .ldrSimd .Q128 _ (.PostIndex (.gpr n) off) =>
    if based B n then some (upd d n (d n + off.toNat), [⟨some n, d n, 16, false⟩]) else none
  | .strSimd .Q128 _ (.Offset (.gpr n) off) =>
    if based B n then some (d, [⟨some n, d n + off.toNat, 16, true⟩]) else none
  | .ldpSimd .Q128 _ _ (.Offset (.gpr n) off) =>
    if based B n then some (d, [⟨some n, d n + off.toNat, 16, false⟩,
      ⟨some n, d n + off.toNat + 16, 16, false⟩]) else none
  | .ldpSimd .Q128 _ _ (.PostIndex (.gpr n) off) =>
    if based B n then some (upd d n (d n + off.toNat), [⟨some n, d n, 16, false⟩,
      ⟨some n, d n + 16, 16, false⟩]) else none
  | .stpSimd .Q128 _ _ (.PostIndex (.gpr n) off) =>
    if based B n then some (upd d n (d n + off.toNat), [⟨some n, d n, 16, true⟩,
      ⟨some n, d n + 16, 16, true⟩]) else none
  | .simdLdSt1Multi true true _ 1 (.gpr n) false _ _ =>
    if based B n then some (d, [⟨some n, d n, 16, false⟩]) else none
  | .simdLdSt1Multi false true _ 1 (.gpr n) false _ _ =>
    if based B n then some (d, [⟨some n, d n, 16, true⟩]) else none
  | .simdLdSt1Multi false true _ 1 (.gpr n) true rm _ =>
    if based B n && rm == 31#5 then
      some (upd d n (d n + (16#64).toNat), [⟨some n, d n, 16, true⟩]) else none
  | i => pureStep B i d

theorem pure_one {B : List (BitVec 5)} {i : Instr} {d d' : Disp} {acc : List Acc}
    (h : pureStep B i d = some (d', acc)) : One B i d d' acc := by
  unfold pureStep at h
  split at h
  case isFalse => cases h
  case isTrue hp =>
    cases h
    unfold pureOk at hp
    rw [Bool.and_eq_true, Bool.or_eq_true] at hp
    obtain ⟨hk, hB⟩ := hp
    have regs : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n := fun s n hn =>
      eff_regs i n (by simpa using List.all_eq_true.mp hB n hn) s
    refine one_pure (fun s => ?_) (fun s => ?_) regs
    · rcases hk with hv | hn
      · cases i <;> first | trivial | (simp only [isVec, Bool.false_eq_true] at hv)
      · rw [Bool.and_eq_true] at hn
        have hn := hn.1
        cases i <;> first | trivial | (simp only [isInt, Bool.false_eq_true] at hn)
    · rcases hk with hv | hn
      · have e : eff i s = execInstWithSvc id i s := by
          cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
        have S := vec_same i hv s
        rw [← e] at S
        exact ⟨S.2.1, S.2.2.2⟩
      · rw [Bool.and_eq_true] at hn
        have F := int_frame i hn.1 s
        exact ⟨F.2.1 (notSp_ne hn.2), F.1⟩

theorem based_spec {B : List (BitVec 5)} {n : BitVec 5} (h : based B n = true) :
    n ∈ B ∧ n ≠ 31#5 := by
  unfold based at h
  rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact h

theorem stepD_one {B : List (BitVec 5)} {i : Instr} {d d' : Disp} {acc : List Acc}
    (h : stepD B i d = some (d', acc)) : One B i d d' acc := by
  unfold stepD at h
  split at h
  all_goals first
    | exact pure_one h
    | skip
  all_goals
    split at h
    case isFalse => cases h
  all_goals rename_i hb
  all_goals cases h
  all_goals first
    | exact one_ldr_off _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ldrd_off _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ldr_post _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_str_off _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ldp_off _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ldp_post _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_stp_post _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ld1 _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_st1 _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | skip
  · rw [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨hb, rfl⟩ := hb
    exact one_st1_post _ _ _ (based_spec hb).1 (based_spec hb).2

def simD (B : List (BitVec 5)) : List Instr → Disp → Option (Disp × List Acc)
  | [], d => some (d, [])
  | i :: is, d =>
    match stepD B i d with
    | some (d1, a1) =>
      match simD B is d1 with
      | some (d2, a2) => some (d2, a1 ++ a2)
      | none => none
    | none => none

theorem simD_sim {B : List (BitVec 5)} : ∀ (is : List Instr) (d d' : Disp) (acc : List Acc),
    simD B is d = some (d', acc) → Sim B is d d' acc
  | [], d, d', acc, h => by
    cases h; exact Sim.nil _ _
  | i :: is, d, d', acc, h => by
    unfold simD at h
    split at h
    case h_2 => cases h
    case h_1 d1 a1 e1 =>
      split at h
      case h_2 => cases h
      case h_1 x y e2 =>
        cases h
        exact Sim.cons (stepD_one e1) (simD_sim is _ _ _ e2)

/-- Offsets `[lo, hi)` from register `base` may be read (`wr = false`) or written. -/
structure Rg where
  base : BitVec 5
  lo : Nat
  hi : Nat
  wr : Bool

def Rg.Ok (s : State) (r : Rg) : Prop :=
  ∀ off len : Nat, r.lo ≤ off → off + len ≤ r.hi → Perm0 s ⟨some r.base, off, len, r.wr⟩

def covers (r : Rg) (a : Acc) : Bool :=
  a.base == some r.base && a.wr == r.wr && decide (r.lo ≤ a.off) && decide (a.off + a.len ≤ r.hi)

def checkSeg (B : List (BitVec 5)) (R : List Rg) (is : List Instr) : Bool :=
  match simD B is (fun _ => 0) with
  | some (_, acc) => acc.all fun a => R.any fun r => covers r a
  | none => false

/-- The final displacements of a block. -/
def dispOf (B : List (BitVec 5)) (is : List Instr) : Disp :=
  match simD B is (fun _ => 0) with
  | some (d, _) => d
  | none => fun _ => 0

theorem chain_fast (B : List (BitVec 5)) (R : List Rg) (is : List Instr) (s : State)
    (Q : State → Prop) (hal : s.spAligned = true) (hr : ∀ r ∈ R, r.Ok s)
    (hc : checkSeg B R is = true)
    (h : Rel B s (dispOf B is) (runI is s) → Q (runI is s)) : chain Q is s := by
  unfold checkSeg at hc
  unfold dispOf at h
  cases e : simD B is (fun _ => 0) with
  | none => rw [e] at hc; cases hc
  | some x =>
    obtain ⟨d, acc⟩ := x
    rw [e] at hc h
    refine sim_chain is _ d acc s (simD_sim is _ d acc e) (fun a ha => ?_) (rel_self _ s hal) h
    have := List.all_eq_true.mp hc a ha
    obtain ⟨r, hr', hcov⟩ := List.any_eq_true.mp this
    unfold covers at hcov
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcov
    obtain ⟨⟨⟨hb, hw⟩, hl⟩, hh⟩ := hcov
    have := hr r hr' a.off a.len hl hh
    rw [← hb, ← hw] at this
    exact this

theorem rg_rd {s : State} {b : BitVec 5} {n : Nat} (h : Rd s.mem (baseVal s (some b)) n) :
    Rg.Ok s ⟨b, 0, n, false⟩ := fun off len _ hh => h.perm hh

theorem rg_wr {s : State} {b : BitVec 5} {n : Nat} (h : Wr s.mem (baseVal s (some b)) n) :
    Rg.Ok s ⟨b, 0, n, true⟩ := fun off len _ hh => h.perm hh

theorem rg_rdt {s : State} {b : BitVec 5} (h : RdT s.mem (baseVal s (some b))) :
    Rg.Ok s ⟨b, 32, 224, false⟩ := fun off len hl hh => RdT.perm h hl hh

/-! ## Slices -/

theorem take_drop_flat {W : List (BitVec 32)} :
    ∀ (k : Nat) (W : List (BitVec 32)),
      (W.flatMap bytesOfWordLE).drop (4 * k) = (W.drop k).flatMap bytesOfWordLE
  | 0, W => by simp
  | k + 1, [] => by simp
  | k + 1, w :: W => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (bytesOfWordLE w).length + 4 * k by
        rw [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left, List.drop_succ_cons]
    exact take_drop_flat (W := W) k W

theorem take_flat :
    ∀ (k : Nat) (W : List (BitVec 32)),
      (W.flatMap bytesOfWordLE).take (4 * k) = (W.take k).flatMap bytesOfWordLE
  | 0, W => by simp
  | k + 1, [] => by simp
  | k + 1, w :: W => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (bytesOfWordLE w).length + 4 * k by
        rw [length_bytesOfWordLE]; omega,
      List.take_length_add_append, List.take_succ_cons, List.flatMap_cons, take_flat k W]

theorem slice_sub {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k : Nat)
    (V : List (BitVec 32)) {G : Nat} (hG : G = F + 4 * k) (hk : k + V.length ≤ W.length)
    (hV : (W.drop k).take V.length = V) : Slice G V := by
  unfold Slice at S ⊢
  have e : (AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode.drop G).take (4 * V.length) =
      (((AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length)).drop
        (4 * k)).take (4 * V.length) := by
    rw [List.drop_take, List.take_take, List.drop_drop, ← hG,
      Nat.min_eq_left (by omega)]
  rw [e, S, take_drop_flat (W := W), take_flat, hV]

end AesGcmCtKenc
end

section
/-! # Two runs agreeing on public registers

`Ag P fl s₁ s₂`: equal `sp`, equal general registers in `P`, and equal flags when `fl`. An
instruction passes `checkStep P fl` when everything it reads (the registers that decide an address
or a result, and the flags if it uses them) is public; it then leaks the same values in both runs,
and its results are public again (`ag_step`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtLock

structure Ag (P : List (BitVec 5)) (fl : Bool) (s t : State) : Prop where
  sp : s.sp = t.sp
  regs : ∀ n ∈ P, s.regs.regs n = t.regs.regs n
  flags : fl = true → s.pstate = t.pstate

def addrRegs : AddrMode → List Reg
  | .Offset b _ => [b]
  | .UnscaledOffset b _ => [b]
  | .PreIndex b _ => [b]
  | .PostIndex b _ => [b]
  | .RegOffset b i _ _ => [b, i]

/-- The general registers whose values an instruction's address or integer result depends on. -/
def srcs : Instr → List Reg
  | .ldrSimd _ _ a | .strSimd _ _ a | .ldpSimd _ _ _ a | .stpSimd _ _ _ a => addrRegs a
  | .simdLdSt1Multi _ _ _ _ rn post rm _ =>
    rn :: (if post && rm != 31#5 then [Reg.fromZRBits rm] else [])
  | .addSubImm _ _ _ rn _ _ => [rn]
  | .addSubShift _ _ _ rn rm _ _ => [rn, rm]
  | .moveWide _ _ rd _ _ => [rd]
  | .logicalShift _ _ _ rn rm _ _ => [rn, rm]
  | .logicalImm _ _ _ rn _ => [rn]
  | .bitfield _ _ rd rn _ _ => [rd, rn]
  | .condSelect _ _ _ rn rm _ => [rn, rm]
  | .dataProc2 _ _ _ rn rm => [rn, rm]
  | _ => []

/-- Sources that need to be public: a move or bit-field that overwrites its destination does not
read it. -/
def reads : Instr → List Reg
  | .moveWide _ .MOVZ _ _ _ => []
  | .bitfield _ .UBFM _ rn _ _ => [rn]
  | i => srcs i

def usesF : Instr → Bool
  | .condSelect .. => true
  | _ => false

def setsF : Instr → Bool
  | .addSubImm _ op _ _ _ _ => op == .SUBS
  | .addSubShift _ op _ _ _ _ _ => op == .SUBS
  | _ => false

def regPub (P : List (BitVec 5)) : Reg → Bool
  | .gpr n => decide (n ∈ P) || n == 31#5
  | _ => true

def newPub : Reg → List (BitVec 5)
  | .gpr n => if n = 31#5 then [] else [n]
  | _ => []

def destP (i : Instr) : List (BitVec 5) :=
  match intDest i with
  | some r => newPub r
  | none => []

/-- No logical instruction that reads the flags back into them. -/
def logicOk : Instr → Bool
  | .logicalShift _ op _ _ _ _ _ => op != .ANDS && op != .BICS
  | .logicalImm _ op _ _ _ => op != .ANDS && op != .BICS
  | _ => true

def checkStep (P : List (BitVec 5)) (fl : Bool) (i : Instr) : Option (List (BitVec 5) × Bool) :=
  if pubOk i && logicOk i && (reads i).all (regPub P) && (!usesF i || fl) then
    some (destP i ++ P, fl || setsF i) else none

def checkRun (P : List (BitVec 5)) (fl : Bool) : List Instr → Option (List (BitVec 5) × Bool)
  | [] => some (P, fl)
  | i :: is =>
    match checkStep P fl i with
    | some (P', fl') => checkRun P' fl' is
    | none => none

theorem read_pub {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (r : Reg)
    (hr : regPub P r = true) : s.readReg64 r = t.readReg64 r := by
  cases r with
  | gpr n =>
    unfold State.readReg64
    simp only
    by_cases e : n = 31#5
    · subst e; rfl
    · unfold regPub at hr
      rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      have := h.regs n (hr.resolve_right e)
      simp only [RegFile.read, this]
  | sp => exact h.sp
  | xzr => rfl

theorem ag_write {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (r : Reg)
    (v : BitVec 64) : Ag (newPub r ++ P) fl (s.writeReg64 r v) (t.writeReg64 r v) := by
  cases r with
  | gpr d =>
    by_cases e31 : d = 31#5
    · have z : ∀ u : State, u.writeReg64 (.gpr d) v = u := fun u => by
        simp [State.writeReg64, e31]
      rw [z, z]
      simpa [newPub, e31] using h
    have F1 := writeReg64_fr s (.gpr d) v
    have F2 := writeReg64_fr t (.gpr d) v
    refine ⟨?_, ?_, ?_⟩
    · rw [F1.2.1 (by simp), F2.2.1 (by simp)]; exact h.sp
    · intro n hn
      by_cases e : d = n
      · subst e
        have w : ∀ u : State, (u.writeReg64 (.gpr d) v).regs.regs d = v := fun u => by
          have := AesGcmCtFw.mkS_writeGpr u u.pc u.regs.regs u.sp u.pstate u.mem u.vregs.regs d v
          rw [AesGcmCtFw.mkS_self, if_neg e31] at this
          rw [this]; exact upd_same _ _ _
        rw [w, w]
      · rw [F1.2.2 n (by simp [e]), F2.2.2 n (by simp [e])]
        simp only [newPub, if_neg e31, List.singleton_append, List.mem_cons] at hn
        exact h.regs n (hn.resolve_left (Ne.symm e))
    · intro hf
      have p : ∀ u : State, (u.writeReg64 (.gpr d) v).pstate = u.pstate := fun u => by
        simp [State.writeReg64, apply_ite State.pstate]
      rw [p, p]; exact h.flags hf
  | sp => exact ⟨rfl, h.regs, h.flags⟩
  | xzr => exact h

theorem ag_writeW {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (w : RegWidth)
    (r : Reg) (v : BitVec 64) : Ag (newPub r ++ P) fl (s.writeReg w r v) (t.writeReg w r v) := by
  unfold State.writeReg; exact ag_write h r _

theorem ag_adv {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) :
    Ag P fl s.advancePC t.advancePC := ⟨h.sp, h.regs, h.flags⟩

theorem ag_setP {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (ps : PState) :
    Ag P true (s.setPState ps) (t.setPState ps) := ⟨h.sp, h.regs, fun _ => rfl⟩

theorem ag_same {P : List (BitVec 5)} {fl : Bool} {s t s' t' : State} (h : Ag P fl s t)
    (h1 : Same s s') (h2 : Same t t') : Ag P fl s' t' :=
  ⟨by rw [h1.2.1, h2.2.1]; exact h.sp, fun n hn => by rw [h1.1, h2.1]; exact h.regs n hn,
    fun hf => by rw [h1.2.2.1, h2.2.2.1]; exact h.flags hf⟩

theorem ag_wbk {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t)
    (wb : Option (Reg × BitVec 64)) : Ag P fl (wbk s wb) (wbk t wb) := by
  rcases wb with _ | ⟨r, v⟩
  · exact h
  · have k := ag_write h r v
    exact ⟨k.sp, fun n hn => k.regs n (List.mem_append_right _ hn), k.flags⟩

theorem ag_weaken {P Q : List (BitVec 5)} {fl fl' : Bool} {s t : State} (h : Ag P fl s t)
    (hs : ∀ n ∈ Q, n ∈ P) (hf : fl' = true → fl = true) : Ag Q fl' s t :=
  ⟨h.sp, fun n hn => h.regs n (hs n hn), fun x => h.flags (hf x)⟩

theorem addr_ag {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (a : AddrMode)
    (hr : (addrRegs a).all (regPub P) = true) : evalAddrMode s a = evalAddrMode t a := by
  have k := List.all_eq_true.mp hr
  cases a <;> simp only [addrRegs, List.mem_cons, List.not_mem_nil, or_false] at k
  all_goals
    first
    | (have e := read_pub h _ (k _ rfl); simp only [evalAddrMode, e])
    | (have e1 := read_pub h _ (k _ (Or.inl rfl)); have e2 := read_pub h _ (k _ (Or.inr rfl))
       simp only [evalAddrMode, e1, e2])

set_option maxHeartbeats 4000000 in
theorem ag_int {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (i : Instr)
    (hi : isInt i = true) (ho : logicOk i = true) (hr : (reads i).all (regPub P) = true) (hf : usesF i = true → fl = true) :
    Ag (destP i ++ P) (fl || setsF i) (execInstWithSvc id i s) (execInstWithSvc id i t) := by
  have k := List.all_eq_true.mp hr
  have r64 : ∀ r ∈ reads i, t.readReg64 r = s.readReg64 r := fun r hm =>
    (read_pub h r (k r hm)).symm
  have rw_ : ∀ r ∈ reads i, ∀ w, t.readReg w r = s.readReg w r := fun r hm w => by
    unfold State.readReg State.readReg32; cases w <;> simp only [r64 r hm]
  have keep : ∀ b : Bool, b = false → (fl || b) = true → fl = true := fun b hb x => by
    rw [hb, Bool.or_false] at x; exact x
  cases i with
  | addSubImm w op rd rn imm12 sh =>
    have e := rw_ rn (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execAddSubImm, e, destP, intDest]
    cases op <;> simp only [evalAddSub] <;> cases w <;>
      first
      | exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
      | exact ag_weaken (ag_adv (ag_setP (ag_writeW h _ _ _) _)) (fun _ x => x) (fun _ => rfl)
      | exact ag_weaken (ag_setP (ag_adv (ag_writeW h _ _ _)) _) (fun _ x => x) (fun _ => rfl)
  | addSubShift w op rd rn rm sh am =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execAddSubShift, e1, e2, destP, intDest]
    cases op <;> simp only [evalAddSub] <;> cases w <;>
      first
      | exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
      | exact ag_weaken (ag_adv (ag_setP (ag_writeW h _ _ _) _)) (fun _ x => x) (fun _ => rfl)
      | exact ag_weaken (ag_setP (ag_adv (ag_writeW h _ _ _)) _) (fun _ x => x) (fun _ => rfl)
  | moveWide w op rd imm hw =>
    cases op with
    | MOVZ =>
      simp only [execInstWithSvc, execMoveWide, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | MOVN =>
      simp only [execInstWithSvc, execMoveWide, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | MOVK =>
      have e := rw_ rd (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execMoveWide, e, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | logicalShift w op rd rn rm sh am =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execLogicalShift, e1, e2, destP, intDest]
    cases op <;> first | exact absurd ho Bool.false_ne_true | skip
    all_goals cases w <;>
      simp only [evalLogical, Bool.false_eq_true, if_false] <;>
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | logicalImm w op rd rn mask =>
    have e := rw_ rn (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execLogicalImm, e, destP, intDest]
    cases op <;> first | exact absurd ho Bool.false_ne_true | skip
    all_goals cases w <;>
      simp only [evalLogical, Bool.false_eq_true, if_false] <;>
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | bitfield w op rd rn immr imms =>
    cases op with
    | UBFM =>
      have e := rw_ rn (by simp [reads]) w
      have ig : ∀ x y z : BitVec 64, evalBitfield w .UBFM x z immr imms =
          evalBitfield w .UBFM y z immr imms := fun x y z => by cases w <;> rfl
      simp only [execInstWithSvc, execBitfield, e, destP, intDest]
      rw [ig (t.readReg w rd) (s.readReg w rd)]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | SBFM =>
      have e1 := rw_ rd (by simp [reads, srcs]) w
      have e2 := rw_ rn (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execBitfield, e1, e2, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | BFM =>
      have e1 := rw_ rd (by simp [reads, srcs]) w
      have e2 := rw_ rn (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execBitfield, e1, e2, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | condSelect w op rd rn rm c =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    have ps : t.pstate = s.pstate := (h.flags (hf rfl)).symm
    simp only [execInstWithSvc, execCondSelect, e1, e2, ps, destP, intDest]
    exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | dataProc2 w op rd rn rm =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execDataProc2, e1, e2, destP, intDest]
    exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | hint imm =>
    simp only [execInstWithSvc, destP, intDest, List.nil_append]
    exact ag_weaken (ag_adv h) (fun _ x => x) (keep _ rfl)
  | _ => simp [isInt] at hi

theorem leak_ag {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (i : Instr)
    (hp : pubOk i = true) (hr : (reads i).all (regPub P) = true) :
    leakedValues i s = leakedValues i t := by
  cases i <;> simp only [pubOk, Bool.false_eq_true] at hp
  case ldpSimd sz a b ad => simp only [leakedValues, addr_ag h ad hr]
  case stpSimd sz a b ad => simp only [leakedValues, addr_ag h ad hr]
  case ldrSimd sz a ad => simp only [leakedValues, addr_ag h ad hr]
  case strSimd sz a ad => simp only [leakedValues, addr_ag h ad hr]
  case simdLdSt1Multi l q sz n rn post rm vt =>
    have e := read_pub h rn (List.all_eq_true.mp hr rn (by simp [reads, srcs]))
    simp only [leakedValues, e]
  case dataProc2 w op rd rn rm => cases op <;> first | rfl | (simp [pubOk] at hp)
  all_goals rfl

/-- The results of a checked instruction are public again. -/
theorem ag_step {P Q : List (BitVec 5)} {fl fl' : Bool} {s t : State} (i : Instr)
    (hc : checkStep P fl i = some (Q, fl')) (h : Ag P fl s t) :
    leakedValues i s = leakedValues i t ∧ Ag Q fl' (eff i s) (eff i t) := by
  unfold checkStep at hc
  split at hc
  case isFalse => cases hc
  case isTrue g =>
    cases hc
    simp only [Bool.and_eq_true] at g
    obtain ⟨⟨⟨hp, ho⟩, hr⟩, hf⟩ := g
    refine ⟨leak_ag h i hp hr, ?_⟩
    by_cases hn : isInt i = true
    · have e : ∀ u : State, eff i u = execInstWithSvc id i u := fun u => by
        cases i <;> first | rfl | (simp only [isInt, Bool.false_eq_true] at hn)
      rw [e, e]
      refine ag_int h i hn ho hr (fun x => ?_)
      rw [x] at hf; simpa using hf
    have nd : destP i = [] ∧ setsF i = false := by
      cases i with
      | dataProc2 w op rd rn rm =>
        cases op <;> first | exact absurd rfl hn | exact absurd hp Bool.false_ne_true
      | _ => first | exact ⟨rfl, rfl⟩ | exact absurd rfl hn
    rw [nd.1, nd.2, Bool.or_false, List.nil_append]
    by_cases hv : isVec i = true
    · have e : ∀ u : State, eff i u = execInstWithSvc id i u := fun u => by
        cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
      rw [e, e]; exact ag_same h (vec_same i hv _) (vec_same i hv _)
    have vreg : ∀ (a b : State) (n : BitVec 5) (x y : BitVec 128), Ag P fl a b →
        Ag P fl (a.writeVReg128 n x) (b.writeVReg128 n y) := fun a b n x y k =>
      ⟨k.sp, k.regs, k.flags⟩
    have mem : ∀ (a b : State) (x y : Memory), Ag P fl a b → Ag P fl (a.setMem x) (b.setMem y) :=
      fun a b x y k => ⟨k.sp, k.regs, k.flags⟩
    cases i with
    | ldpSimd sz a b ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (vreg _ _ _ _ _ (vreg _ _ _ _ _ (ag_wbk h _)))
    | ldrSimd sz a ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (vreg _ _ _ _ _ (ag_wbk h _))
    | stpSimd sz a b ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (ag_wbk (mem _ _ _ _ h) _)
    | strSimd sz a ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (ag_wbk (mem _ _ _ _ h) _)
    | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
      have k := List.all_eq_true.mp hr
      have e : t.readReg64 rn = s.readReg64 rn :=
        (read_pub h rn (k rn (by simp [reads, srcs]))).symm
      have inc : ∀ tot : BitVec 64, postIdx = true →
          (if rm == 31#5 then tot else t.readReg64 (Reg.fromZRBits rm)) =
            (if rm == 31#5 then tot else s.readReg64 (Reg.fromZRBits rm)) := fun tot hpost => by
        by_cases x : rm = 31#5
        · simp [x]
        · have := read_pub h (Reg.fromZRBits rm) (k _ (by simp [reads, srcs, hpost, x]))
          simp [x, this]
      have wr : ∀ (a b : State) (v : BitVec 64), Ag P fl a b →
          Ag P fl (a.writeReg64 rn v) (b.writeReg64 rn v) := fun a b v k => by
        have w := ag_write k rn v
        exact ⟨w.sp, fun n hn => w.regs n (List.mem_append_right _ hn), w.flags⟩
      cases isLoad <;> cases postIdx <;>
        simp only [eff, e, Bool.false_eq_true, if_false, if_true]
      · exact ag_adv (mem _ _ _ _ h)
      · rw [inc _ rfl]; exact ag_adv (wr _ _ _ (mem _ _ _ _ h))
      · exact ag_adv (ag_same h (simdLoadRegs_same _ _ _ _ _ _) (simdLoadRegs_same _ _ _ _ _ _))
      · rw [inc _ rfl]
        exact ag_adv (wr _ _ _ (ag_same h (simdLoadRegs_same _ _ _ _ _ _)
          (simdLoadRegs_same _ _ _ _ _ _)))
    | dataProc2 w op rd rn rm =>
      cases op <;> first | exact absurd rfl hn | exact absurd hp Bool.false_ne_true
    | _ => simp_all [pubOk, isVec, isInt]

end AesGcmCtKenc
end

section
/-! # What a block may change in memory

`Dlt W m₀ m`: `m` has the permissions of `m₀`, and the same bytes outside `W`. The writes of a
block lie in the writable ranges its permission check was given (`block_dlt`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw

/-- `a` is one of the `n` bytes at `b`. -/
def InR (b : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := ∃ i, i < n ∧ a = b + BitVec.ofNat 64 i

theorem inR_sub {b a : BitVec 64} {k n L : Nat} (h : InR (b + BitVec.ofNat 64 k) n a)
    (hk : k + n ≤ L) : InR b L a := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨k + i, by omega, by rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]⟩

structure Dlt (W : BitVec 64 → Prop) (m0 m : Memory) : Prop where
  perm : ∀ a, m.perm a = m0.perm a
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true
  out : ∀ a, ¬ W a → m.read8 a = m0.read8 a ∧ m.isLazyFree a = m0.isLazyFree a

theorem Dlt.refl (W : BitVec 64 → Prop) (m : Memory) : Dlt W m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Dlt.trans {W : BitVec 64 → Prop} {a b c : Memory} (h : Dlt W a b) (k : Dlt W b c) :
    Dlt W a c :=
  ⟨fun x => (k.perm x).trans (h.perm x), fun x => (k.anon x).trans (h.anon x),
    fun x y => h.lazy x (k.lazy x y), fun x y =>
      ⟨(k.out x y).1.trans (h.out x y).1, (k.out x y).2.trans (h.out x y).2⟩⟩

theorem Dlt.mono {W W' : BitVec 64 → Prop} {a b : Memory} (h : Dlt W a b)
    (s : ∀ x, W x → W' x) : Dlt W' a b :=
  ⟨h.perm, h.anon, h.lazy, fun x y => h.out x (fun w => y (s x w))⟩

theorem dlt_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    Dlt (InR x 1) m (m.write8 x v) := by
  refine ⟨fun a => Memory.perm_write8' m x a v, fun a => Memory.isAnon_write8' m x a v,
    fun a h => ?_, fun a h => ?_⟩
  · by_cases e : a = x
    · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
    · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h
  · have e : a ≠ x := fun e => h ⟨0, by omega, by simp [e]⟩
    exact ⟨Memory.read8_write8_ne' m v e, Memory.isLazyFree_write8_ne' m v e⟩

theorem dlt_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) :
    Dlt (InR x 8) m (m.write64 x v) := by
  have one : ∀ (m' : Memory) (k : Nat) (w : BitVec 8), k < 8 →
      Dlt (InR x 8) m' (m'.write8 (x + BitVec.ofNat 64 k) w) := fun m' k w hk =>
    (dlt_write8 _ _ _).mono fun a h => inR_sub h (by omega)
  unfold Memory.write64
  dsimp only
  refine Dlt.trans ?_ (one _ 7 _ (by omega))
  refine Dlt.trans ?_ (one _ 6 _ (by omega))
  refine Dlt.trans ?_ (one _ 5 _ (by omega))
  refine Dlt.trans ?_ (one _ 4 _ (by omega))
  refine Dlt.trans ?_ (one _ 3 _ (by omega))
  refine Dlt.trans ?_ (one _ 2 _ (by omega))
  refine Dlt.trans ?_ (one _ 1 _ (by omega))
  exact one _ 0 _ (by omega)

theorem dlt_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) :
    Dlt (InR x 16) m (m.write128 x v) := by
  unfold Memory.write128
  dsimp only
  refine Dlt.trans ((dlt_write64 _ _ _).mono fun a h => ?_)
    ((dlt_write64 _ _ _).mono fun a h => ?_)
  · obtain ⟨i, hi, e⟩ := h; exact ⟨i, by omega, e⟩
  · exact inR_sub (k := 8) h (by omega)

def AccW (s0 : State) (acc : List Acc) (a : BitVec 64) : Prop :=
  ∃ x ∈ acc, x.wr = true ∧ InR (baseVal s0 x.base + BitVec.ofNat 64 x.off) x.len a

theorem stepD_dlt {B : List (BitVec 5)} {s0 s : State} {i : Instr} {d d' : Disp} {acc : List Acc}
    (h : stepD B i d = some (d', acc)) (r : Rel B s0 d s) :
    Dlt (AccW s0 acc) s.mem (eff i s).mem := by
  have pure : pureStep B i d = some (d', acc) → Dlt (AccW s0 acc) s.mem (eff i s).mem := by
    intro h
    unfold pureStep at h
    split at h
    case isFalse => cases h
    case isTrue hp =>
      cases h
      unfold pureOk at hp
      rw [Bool.and_eq_true, Bool.or_eq_true] at hp
      have e : (eff i s).mem = s.mem := by
        rcases hp.1 with hv | hn
        · have e : eff i s = execInstWithSvc id i s := by
            cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
          rw [e]; exact (vec_same i hv s).2.2.2
        · rw [Bool.and_eq_true] at hn
          exact (int_frame i hn.1 s).1
      rw [e]; exact Dlt.refl _ _
  have w1 : ∀ (m : Memory) (n : BitVec 5) (o : Nat) (a : BitVec 64) (v : BitVec 128),
      (⟨some n, o, 16, true⟩ : Acc) ∈ acc → a = baseVal s0 (some n) + BitVec.ofNat 64 o →
      Dlt (AccW s0 acc) m (m.write128 a v) := fun m n o a v hm e =>
    (dlt_write128 m a v).mono fun x hx => ⟨_, hm, rfl, e ▸ hx⟩
  unfold stepD at h
  split at h
  all_goals first
    | exact pure h
    | skip
  all_goals
    split at h
    case isFalse => cases h
  all_goals rename_i hb
  all_goals cases h
  all_goals first
    | exact Dlt.refl _ _
    | skip
  · rename_i vt n off
    have hb := based_spec hb
    exact w1 _ n _ _ _ (List.mem_singleton_self _) (addr_off r hb.1 hb.2 off)
  · rename_i a b n off
    have hb := based_spec hb
    refine Dlt.trans (w1 _ n (d n) _ _ (List.mem_cons_self ..) (readGpr_base r hb.1 hb.2))
      (w1 _ n (d n + 16) _ _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ?_)
    show s.readReg64 (.gpr n) + 16#64 = _
    rw [readGpr_base r hb.1 hb.2, BitVec.add_assoc, BitVec.ofNat_add (d n) 16]
  · rename_i sz n rm vt
    have hb := based_spec hb
    exact w1 _ n (d n) _ _ (List.mem_singleton_self _) (readGpr_base r hb.1 hb.2)
  · rename_i sz n rm vt
    rw [Bool.and_eq_true] at hb
    have hb := based_spec hb.1
    exact w1 _ n (d n) _ _ (List.mem_singleton_self _) (readGpr_base r hb.1 hb.2)

theorem simD_dlt {B : List (BitVec 5)} {s0 : State} : ∀ (is : List Instr) (d d' : Disp)
    (acc : List Acc) (s : State), simD B is d = some (d', acc) → (∀ a ∈ acc, Perm0 s0 a) →
    Rel B s0 d s → Dlt (AccW s0 acc) s.mem (runI is s).mem
  | [], d, d', acc, s, h, _, _ => Dlt.refl _ _
  | i :: is, d, d', acc, s, h, hp, r => by
    unfold simD at h
    split at h
    case h_2 => cases h
    case h_1 d1 a1 e1 =>
      split at h
      case h_2 => cases h
      case h_1 x y e2 =>
        cases h
        have hr := (stepD_one e1 s0 s r (fun a ha => hp a (List.mem_append_left _ ha))).2
        have sub : ∀ (l : List Acc), (∀ x ∈ l, x ∈ a1 ++ y) → ∀ a, AccW s0 l a →
            AccW s0 (a1 ++ y) a := fun l hl a ⟨x, hx, k⟩ => ⟨x, hl x hx, k⟩
        rw [runI_cons]
        exact Dlt.trans ((stepD_dlt e1 r).mono (sub _ fun _ h => List.mem_append_left _ h))
          ((simD_dlt is _ _ _ _ e2 (fun a ha => hp a (List.mem_append_right _ ha)) hr).mono
            (sub _ fun _ h => List.mem_append_right _ h))

/-- The writable ranges among `R`, at the entry state `s`. -/
def RW (R : List Rg) (s : State) (a : BitVec 64) : Prop :=
  ∃ r ∈ R, r.wr = true ∧ InR (s.regs.regs r.base + BitVec.ofNat 64 r.lo) (r.hi - r.lo) a

theorem block_dlt (B : List (BitVec 5)) (R : List Rg) (is : List Instr) (s : State)
    (hal : s.spAligned = true) (hr : ∀ r ∈ R, r.Ok s) (hc : checkSeg B R is = true) :
    Dlt (RW R s) s.mem (runI is s).mem := by
  unfold checkSeg at hc
  cases e : simD B is (fun _ => 0) with
  | none => rw [e] at hc; cases hc
  | some x =>
    obtain ⟨d, acc⟩ := x
    rw [e] at hc
    have cov : ∀ a ∈ acc, ∃ r ∈ R, covers r a = true := fun a ha => by
      exact List.any_eq_true.mp (List.all_eq_true.mp hc a ha)
    have parts : ∀ (r : Rg) (a : Acc), covers r a = true →
        a.base = some r.base ∧ a.wr = r.wr ∧ r.lo ≤ a.off ∧ a.off + a.len ≤ r.hi := fun r a h => by
      unfold covers at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    have perm : ∀ a ∈ acc, Perm0 s a := fun a ha => by
      obtain ⟨r, hr', hcov⟩ := cov a ha
      obtain ⟨hb, hw, hl, hh⟩ := parts r a hcov
      have := hr r hr' a.off a.len hl hh
      rw [← hb, ← hw] at this
      exact this
    refine (simD_dlt is _ d acc s e perm (rel_self _ s hal)).mono fun a ⟨x, hx, hw, hin⟩ => ?_
    obtain ⟨r, hr', hcov⟩ := cov x hx
    obtain ⟨hb, hww, hl, hh⟩ := parts r x hcov
    refine ⟨r, hr', by rw [← hww]; exact hw, ?_⟩
    rw [hb] at hin
    refine inR_sub (k := x.off - r.lo) (n := x.len) ?_ (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show r.lo + (x.off - r.lo) = x.off by omega]
    exact hin

end AesGcmCtKenc
end

section
/-! The words of the 256-bit encrypt kernel, checked against the code once. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

def wAll : List (BitVec 32) := [0xd503245f#32, 0xb4009261#32, 0x6dbb27e8#32, 0xd343fc29#32, 0xaa0403f0#32, 0xaa0503e8#32, 0x6d012fea#32, 0x6d0237ec#32, 0x6d033fee#32, 0xd2f84005#32, 0xa9047fe5#32, 0x910103ea#32, 0x4c407200#32, 0xaa0903e5#32, 0xd2c0002f#32, 0x4f00e41f#32, 0x4e181dff#32, 0xd10004a5#32, 0x9279e0a5#32, 0x8b0000a5#32, 0x6e20081e#32, 0x4ebf87de#32, 0x6e200bc1#32, 0x4ebf87de#32, 0x6e200bc2#32, 0x4ebf87de#32, 0x6e200bc3#32, 0x4ebf87de#32, 0x6e200bc4#32, 0x4ebf87de#32, 0x6e200bc5#32, 0x4ebf87de#32, 0xad406d1a#32, 0x6e200bc6#32, 0x4ebf87de#32, 0x6e200bc7#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b47#32, 0x4e2868e7#32, 0xad41691c#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b43#32, 0x4e286863#32, 0xad42711b#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b82#32, 0x4e286842#32, 0xad436d1a#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b43#32, 0x4e286863#32, 0xad44691c#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b82#32, 0x4e286842#32, 0x4c407073#32, 0x6e134273#32, 0x4e200a73#32, 0xad45711b#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b84#32, 0x4e286884#32, 0xad466d1a#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4ebf87de#32, 0x3dc0391c#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b62#32, 0x4e284b61#32, 0x4e284b64#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b60#32, 0x4e284b65#32, 0x4e284b66#32, 0x4e284b67#32, 0x4e284b63#32, 0x8b410c04#32, 0xeb05001f#32, 0x540056aa#32, 0xacc12408#32, 0xacc12c0a#32, 0xce007108#32, 0x6e200bc0#32, 0x4ebf87de#32, 0xce017129#32, 0xce03716b#32, 0x6e200bc1#32, 0x4ebf87de#32, 0xacc1340c#32, 0xacc13c0e#32, 0xce02714a#32, 0xeb05001f#32, 0x6e200bc2#32, 0x4ebf87de#32, 0xac812448#32, 0xac812c4a#32, 0x6e200bc3#32, 0x4ebf87de#32, 0xce04718c#32, 0xce0771ef#32, 0xce0671ce#32, 0xce0571ad#32, 0xac81344c#32, 0x6e200bc4#32, 0xac813c4e#32, 0x4ebf87de#32, 0x54002baa#32, 0xad406d1a#32, 0x6e200bc5#32, 0x4ebf87de#32, 0x3dc02475#32, 0x3dc03078#32, 0x4e20096b#32, 0x3dc02074#32, 0x6e144294#32, 0x3dc02876#32, 0x6e1642d6#32, 0x4e200929#32, 0x6e200bc6#32, 0x4ebf87de#32, 0x4e200908#32, 0x4e20098c#32, 0x6e134273#32, 0x3dc02c77#32, 0x6e1742f7#32, 0x3dc03479#32, 0x6e194339#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b45#32, 0x4e2868a5#32, 0x6e200bc7#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b44#32, 0x4e286884#32, 0xad41691c#32, 0x6e331d08#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4ef9e111#32, 0x0ef9e113#32, 0x4ef7e130#32, 0x4ec82932#32, 0x4ec86928#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b82#32, 0x4e286842#32, 0x0ef7e137#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b44#32, 0x4e286884#32, 0x4e2009ce#32, 0x4ef4e169#32, 0x4e284b43#32, 0x4e286863#32, 0xad42711b#32, 0x4e20094a#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b40#32, 0x4e286800#32, 0x6e301e31#32, 0x4ef6e15d#32, 0x4e2009ad#32, 0x0ef4e174#32, 0x6e371e73#32, 0x3dc01477#32, 0x6e1742f7#32, 0x3dc01c79#32, 0x6e194339#32, 0x4ecc29b0#32, 0xce1d2631#32, 0x0ef6e156#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b62#32, 0x4e286842#32, 0x4eca297d#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b60#32, 0x4e286800#32, 0x4eca696a#32, 0x6e321d08#32, 0xad436d1a#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b84#32, 0x4e286884#32, 0x6e3d1d4a#32, 0x4e284b82#32, 0x4e286842#32, 0x4e2009ef#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b81#32, 0x4e286821#32, 0x4ef5e15d#32, 0x4ef8e112#32, 0x4e284b80#32, 0x4e286800#32, 0x0ef8e118#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b47#32, 0x4e2868e7#32, 0x6e381e52#32, 0x0ef5e155#32, 0x4e284b45#32, 0x4e2868a5#32, 0xce165273#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b40#32, 0x4e286800#32, 0xad44691c#32, 0x4ef9e188#32, 0x4e284b65#32, 0x4e2868a5#32, 0x3dc00874#32, 0x6e144294#32, 0x3dc01076#32, 0x6e1642d6#32, 0x4e284b62#32, 0x4e286842#32, 0xce157652#32, 0x3dc00c75#32, 0x3dc01878#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b67#32, 0x4e2868e7#32, 0x0ef9e199#32, 0x4ecc69ac#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b61#32, 0x4e286821#32, 0x4ef7e1aa#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b80#32, 0x4e286800#32, 0x0ef7e1b7#32, 0x4ece29ed#32, 0x6e301d8c#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b81#32, 0x4e286821#32, 0x4ef8e190#32, 0x0ef8e198#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4ef6e1cb#32, 0x0ef6e1d6#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4ece69ee#32, 0x4e284b84#32, 0x4e286884#32, 0xce184252#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b45#32, 0x4e2868a5#32, 0x6e2d1dce#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b44#32, 0x4e286884#32, 0xad45711b#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b43#32, 0x4e286863#32, 0x4ef4e1ec#32, 0xce195e73#32, 0x0ef4e1f4#32, 0xfd400150#32, 0x4ef5e1cd#32, 0x0ef5e1d5#32, 0x4e284b41#32, 0x4e286821#32, 0xce153652#32, 0xce165273#32, 0xce082a31#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b62#32, 0x4e286842#32, 0x4ebf87de#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b66#32, 0x4e2868c6#32, 0xce0b3231#32, 0xad466d1a#32, 0x6e200bd4#32, 0x6e114235#32, 0xacc12408#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4ebf87de#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b87#32, 0x4e2868e7#32, 0x0ef0e23d#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b46#32, 0x4e2868c6#32, 0x6e200bd6#32, 0x4ebf87de#32, 0x4e284b84#32, 0x4e286884#32, 0xce114e52#32, 0x4e284b45#32, 0x4e2868a5#32, 0x3dc0391c#32, 0x4e284b67#32, 0xacc12c0a#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b44#32, 0x4e286884#32, 0xce1d5652#32, 0x4e284b41#32, 0x4e286821#32, 0xacc1340c#32, 0xacc13c0e#32, 0x4e284b62#32, 0x4e284b64#32, 0x6e200bd7#32, 0x4ebf87de#32, 0x4e284b65#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b63#32, 0xeb05001f#32, 0xce02714a#32, 0x6e200bd9#32, 0x4ebf87de#32, 0x4e284b60#32, 0x4e284b66#32, 0xce0571ad#32, 0x6e124255#32, 0x0ef0e251#32, 0x4e284b61#32, 0xce04718c#32, 0x6e200bc4#32, 0xce03716b#32, 0x4eb91f23#32, 0xce017129#32, 0xce007108#32, 0x4ebf87de#32, 0xac812448#32, 0x4eb71ee2#32, 0xce0771ef#32, 0xce154673#32, 0xac812c4a#32, 0xce0671ce#32, 0x4eb61ec1#32, 0xac81344c#32, 0xac813c4e#32, 0x4eb41e80#32, 0x54ffd4ab#32, 0x6e200bc5#32, 0xad406d1a#32, 0x4ebf87de#32, 0x4e20094a#32, 0x6e200bc6#32, 0x4ebf87de#32, 0x4e2009ad#32, 0x3dc02475#32, 0x3dc03078#32, 0x6e200bc7#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b43#32, 0x4e286863#32, 0x6e134273#32, 0x4e200908#32, 0x4e284b61#32, 0x4e286821#32, 0x4e200929#32, 0xad41691c#32, 0x4e284b63#32, 0x4e286863#32, 0x3dc02c77#32, 0x6e1742f7#32, 0x3dc03479#32, 0x6e194339#32, 0x4e284b62#32, 0x4e286842#32, 0x3dc02074#32, 0x6e144294#32, 0x3dc02876#32, 0x6e1642d6#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b64#32, 0x4e286884#32, 0x6e331d08#32, 0x4e20096b#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b83#32, 0x4e286863#32, 0xad42711b#32, 0x4ec82932#32, 0x4ef9e111#32, 0x4e2009ce#32, 0x4e284b44#32, 0x4e286884#32, 0x4ef7e130#32, 0x4e284b47#32, 0x4e2868e7#32, 0x0ef9e113#32, 0x4ec86928#32, 0x4ef6e15d#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b43#32, 0x4e286863#32, 0x6e301e31#32, 0x0ef7e137#32, 0x4ef4e169#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b40#32, 0x4e286800#32, 0x6e321d08#32, 0x4e284b45#32, 0x4e2868a5#32, 0x0ef6e156#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4ef8e112#32, 0xce1d2631#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4eca297d#32, 0x4eca696a#32, 0x4e284b65#32, 0x4e2868a5#32, 0x6e371e73#32, 0x4e284b63#32, 0x4e286863#32, 0x0ef4e174#32, 0x0ef8e118#32, 0x6e3d1d4a#32, 0x4e20098c#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b84#32, 0x4e286884#32, 0xad436d1a#32, 0x3dc01477#32, 0x6e1742f7#32, 0x3dc01c79#32, 0x6e194339#32, 0x4ef5e15d#32, 0x0ef5e155#32, 0xce165273#32, 0x6e381e52#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e2009ef#32, 0x4ecc29b0#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b82#32, 0x4e286842#32, 0xce157652#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b46#32, 0x4e2868c6#32, 0x3dc00c75#32, 0x3dc01878#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b42#32, 0x4e286842#32, 0x4ef9e188#32, 0x0ef9e199#32, 0x3dc00874#32, 0x6e144294#32, 0x3dc01076#32, 0x6e1642d6#32, 0xad44691c#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b64#32, 0x4e286884#32, 0x4ef7e1aa#32, 0x4ecc69ac#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b66#32, 0x4e2868c6#32, 0x0ef7e1b7#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b63#32, 0x4e286863#32, 0x6e301d8c#32, 0x4ef6e1cb#32, 0x0ef6e1d6#32, 0x4e284b62#32, 0x4e286842#32, 0x4ece29ed#32, 0x4ece69ee#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b87#32, 0x4e2868e7#32, 0xce195e73#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b85#32, 0x4e2868a5#32, 0x6e2d1dce#32, 0x4e284b80#32, 0x4e286800#32, 0x4ef8e190#32, 0x0ef8e198#32, 0x4e284b81#32, 0x4e286821#32, 0x4ef4e1ec#32, 0x4ef5e1cd#32, 0x0ef5e1d5#32, 0x0ef4e1f4#32, 0xce184252#32, 0xce082a31#32, 0xad45711b#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b40#32, 0x4e286800#32, 0xce0b3231#32, 0xce153652#32, 0xfd400150#32, 0xce165273#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b62#32, 0x4e286842#32, 0x0ef0e23d#32, 0xce114e52#32, 0x4e284b87#32, 0x4e2868e7#32, 0xad466d1a#32, 0x6e114235#32, 0x4e284b82#32, 0x4e286842#32, 0xce1d5652#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b85#32, 0x4e2868a5#32, 0x0ef0e251#32, 0x4e284b83#32, 0x4e286863#32, 0x3dc0391c#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b45#32, 0x4e2868a5#32, 0x6e124255#32, 0x4e284b44#32, 0x4e286884#32, 0x4ebf87de#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b60#32, 0xce154673#32, 0x4e284b65#32, 0x4e284b61#32, 0x4e284b63#32, 0x4e284b64#32, 0x4e284b67#32, 0x4e284b62#32, 0x4e284b66#32, 0xad466478#32, 0x6e194339#32, 0xcb000085#32, 0x3cc10408#32, 0xad445474#32, 0x6e144294#32, 0x6e134270#32, 0xad455c76#32, 0x6e1642d6#32, 0x6e1742f7#32, 0x4ebc1f9d#32, 0xf101c0bf#32, 0xce007509#32, 0x540005ec#32, 0x0f00e413#32, 0x4ea61cc7#32, 0x0f00e411#32, 0x4ea51ca6#32, 0x4ea41c85#32, 0x4ea31c64#32, 0x4ea21c43#32, 0x6ebf87de#32, 0x4ea11c22#32, 0x0f00e412#32, 0xf10180bf#32, 0x540005ec#32, 0x4ea61cc7#32, 0x4ea51ca6#32, 0xf10140bf#32, 0x4ea41c85#32, 0x4ea31c64#32, 0x4ea11c23#32, 0x6ebf87de#32, 0x540006ac#32, 0x4ea61cc7#32, 0x6ebf87de#32, 0x4ea51ca6#32, 0x4ea41c85#32, 0xf10100bf#32, 0x4ea11c24#32, 0x540007ac#32, 0xf100c0bf#32, 0x4ea61cc7#32, 0x4ea51ca6#32, 0x4ea11c25#32, 0x6ebf87de#32, 0x540008ac#32, 0xf10080bf#32, 0x4ea61cc7#32, 0x3dc01878#32, 0x4ea11c26#32, 0x6ebf87de#32, 0x54000a2c#32, 0x4ea11c27#32, 0x6ebf87de#32, 0xf10040bf#32, 0x54000bac#32, 0x6ebf87de#32, 0x3dc00c75#32, 0x1400006c#32, 0x4c9f7049#32, 0x4e200928#32, 0x6e301d08#32, 0x3cc10409#32, 0x4ef9e111#32, 0x6e08451b#32, 0x6e084712#32, 0x0f00e410#32, 0x2e281f7b#32, 0xce017529#32, 0x0ef2e372#32, 0x0ef9e113#32, 0x4c9f7049#32, 0x4e200928#32, 0x6e301d08#32, 0x0ef7e11a#32, 0x6e08451b#32, 0x4ef7e11c#32, 0x3cc10409#32, 0x6e3a1e73#32, 0x2e281f7b#32, 0x0ef8e37b#32, 0xce027529#32, 0x0f00e410#32, 0x6e3b1e52#32, 0x6e3c1e31#32, 0x4c9f7049#32, 0x4e200928#32, 0x6e301d08#32, 0x6e08451b#32, 0x4ef6e11c#32, 0x6e3c1e31#32, 0x2e281f7b#32, 0x6e18077b#32, 0x3cc10409#32, 0x0ef6e11a#32, 0x4ef5e37b#32, 0x0f00e410#32, 0x6e3a1e73#32, 0x6e3b1e52#32, 0xce037529#32, 0x4c9f7049#32, 0x4e200928#32, 0x3cc10409#32, 0x6e301d08#32, 0x6e08451b#32, 0x4ef4e11c#32, 0xce047529#32, 0x0ef4e11a#32, 0x2e281f7b#32, 0x6e3a1e73#32, 0x0ef5e37b#32, 0x0f00e410#32, 0x6e3b1e52#32, 0x6e3c1e31#32, 0x4c9f7049#32, 0x3dc01c79#32, 0x6e194339#32, 0x4e200928#32, 0x6e301d08#32, 0x6e08451b#32, 0x4ef9e11c#32, 0x6e3c1e31#32, 0x2e281f7b#32, 0x3dc01878#32, 0x6e18077b#32, 0x3cc10409#32, 0x4ef8e37b#32, 0x0ef9e11a#32, 0xce057529#32, 0x0f00e410#32, 0x6e3b1e52#32, 0x6e3a1e73#32, 0x3dc01477#32, 0x6e1742f7#32, 0x4c9f7049#32, 0x4e200928#32, 0x3cc10409#32, 0x6e301d08#32, 0x6e08451b#32, 0x0f00e410#32, 0x4ef7e11c#32, 0xce067529#32, 0x2e281f7b#32, 0x6e3c1e31#32, 0x0ef8e37b#32, 0x0ef7e11a#32, 0x6e3b1e52#32, 0x6e3a1e73#32, 0x4c9f7049#32, 0x3dc01076#32, 0x6e1642d6#32, 0x4e200928#32, 0x3cc10409#32, 0x6e301d08#32, 0x0f00e410#32, 0x6e08451b#32, 0x4ef6e11c#32, 0xce077529#32, 0x6e3c1e31#32, 0x0ef6e11a#32, 0x2e281f7b#32, 0x3dc00c75#32, 0x6e3a1e73#32, 0x6e18077b#32, 0x4ef5e37b#32, 0x6e3b1e52#32, 0x92401821#32, 0xd1020021#32, 0xcb0103e1#32, 0xaa3f03e6#32, 0x92401821#32, 0x9ac124c6#32, 0xf101003f#32, 0xaa3f03e7#32, 0x9a9fb0ce#32, 0x9a86b0ed#32, 0x4e081da0#32, 0x3dc00874#32, 0x6e144294#32, 0x4c40705a#32, 0x4e181dc0#32, 0x4e201d29#32, 0x4e200928#32, 0x6e200bde#32, 0x6ee01f49#32, 0x3d80021e#32, 0x6e301d08#32, 0x4c007049#32, 0x6e084510#32, 0x4ef4e11c#32, 0x0ef4e11a#32, 0x6e3c1e31#32, 0x6e3a1e73#32, 0x2e281e10#32, 0x0ef5e210#32, 0x6e301e52#32, 0xfd400150#32, 0x6e114235#32, 0xce114e52#32, 0x0ef0e23d#32, 0xce1d5652#32, 0x0ef0e251#32, 0x6e124255#32, 0xce115673#32, 0x6e134273#32, 0x4e200a73#32, 0x4c007073#32, 0xaa0903e0#32, 0x6d412fea#32, 0x6d4237ec#32, 0x6d433fee#32, 0x6cc527e8#32, 0xd65f03c0#32, 0x52800000#32, 0xd65f03c0#32]

theorem sAll : Slice 48352 wAll := by unfold Slice wAll; decide +kernel

theorem sl_head0 : Slice 48352 [0xd503245f#32] :=
  slice_sub sAll 0 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_head1 : Slice 48356 [0xb4009261#32] :=
  slice_sub sAll 1 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_31c : Slice 49412 [0x540056aa#32] :=
  slice_sub sAll 265 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_38c : Slice 49524 [0x54002baa#32] :=
  slice_sub sAll 293 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sLoop : Slice 50916 [0x54ffd4ab#32] :=
  slice_sub sAll 641 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_c14 : Slice 52236 [0x540005ec#32] :=
  slice_sub sAll 971 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_c44 : Slice 52284 [0x540005ec#32] :=
  slice_sub sAll 983 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_c64 : Slice 52316 [0x540006ac#32] :=
  slice_sub sAll 991 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_c80 : Slice 52344 [0x540007ac#32] :=
  slice_sub sAll 998 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_c98 : Slice 52368 [0x540008ac#32] :=
  slice_sub sAll 1004 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_cb0 : Slice 52392 [0x54000a2c#32] :=
  slice_sub sAll 1010 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_cc0 : Slice 52408 [0x54000bac#32] :=
  slice_sub sAll 1014 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sl_ccc : Slice 52420 [0x1400006c#32] :=
  slice_sub sAll 1017 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sEmpty0 : Slice 53040 [0x52800000#32] :=
  slice_sub sAll 1172 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem sEmpty1 : Slice 53044 [0xd65f03c0#32] :=
  slice_sub sAll 1173 _ (by decide) (by decide +kernel) (by decide +kernel)

end AesGcmCtKenc
end

section
/-! # The ends of the 256-bit encrypt kernel: the entry branch 0x0..0x8 and 0xf24..`ret`.
0x8..0x2c (`iPro`) has decode and `Good` facts only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

theorem eff_stpD_pre (t : State) (a c : BitVec 5) (o : BitVec 64) :
    eff (.stpSimd .D64 a c (.PreIndex .sp o)) t =
      mkS t (t.pc + 4#64) t.regs.regs (t.sp + o) t.pstate
        ((t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
          ((t.vregs.regs c).truncate 64)) t.vregs.regs := by
  simp only [eff, evalAddrMode, wbk, stepBytes, Memory.writeSimdSized, State.readVReg128,
    State.readReg64, State.setMem, State.writeReg64, State.advancePC]
  rfl

theorem eff_stpD_off (t : State) (a c : BitVec 5) (o : BitVec 64) :
    eff (.stpSimd .D64 a c (.Offset .sp o)) t =
      mkS t (t.pc + 4#64) t.regs.regs t.sp t.pstate
        ((t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
          ((t.vregs.regs c).truncate 64)) t.vregs.regs := by
  simp only [eff, evalAddrMode, wbk, stepBytes, Memory.writeSimdSized, State.readVReg128,
    State.readReg64, State.setMem, State.advancePC]
  rfl

def wPro : List (BitVec 32) := [1840981992#32, 3544448041#32, 2852389872#32, 2852455400#32, 1828794346#32, 1828861932#32, 1828929518#32, 3539484677#32]
def iPro : List Instr :=
  (.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64)) ::
  (.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0xc200#16 48) :: []

theorem sPro : Slice 48360 wPro :=
  slice_sub sAll 2 _ (by decide) (by decide +kernel) (by decide +kernel)
theorem dPro : wPro.map decode = iPro.map some := by decide +kernel
theorem gPro : ∀ i ∈ iPro, Good i := by
  unfold iPro
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩

theorem sStp : Slice 48392 [2835644389#32] :=
  slice_sub sAll 10 _ (by decide) (by decide +kernel) (by decide +kernel)

def wEpi : List (BitVec 32) := [1832988650#32, 1833056236#32, 1833123822#32, 1824860136#32]
def iEpi : List Instr :=
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64)) :: []

theorem sEpi : Slice 53020 wEpi :=
  slice_sub sAll 1167 _ (by decide) (by decide +kernel) (by decide +kernel)
theorem dEpi : wEpi.map decode = iEpi.map some := by decide +kernel
theorem gEpi : ∀ i ∈ iEpi, Good i := by
  unfold iEpi
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩

theorem sRet : Slice 53036 [3596551104#32] :=
  slice_sub sAll 1171 _ (by decide) (by decide +kernel) (by decide +kernel)

end AesGcmCtKenc
end

section
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmCtKenc

open Arm64 AesGcmCtFw

def aese (k x : BitVec 128) : BitVec 128 := evalAesOp .AESE x k
def mc (y : BitVec 128) : BitVec 128 := evalAesOp .AESMC y y
def pmull (a b : BitVec 128) : BitVec 128 := evalPmull false true a b
def pmull2 (a b : BitVec 128) : BitVec 128 := evalPmull true true a b
/-- `REV32 .16b`. -/
def rev32s (vn : BitVec 128) : BitVec 128 :=
  let esize := 8 <<< (0#2).toNat
  let subLanes := 32 / esize
  let revWord (w : BitVec 32) : BitVec 32 := Id.run do
    let mut acc : BitVec 32 := 0#32
    let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
    for i in [0:subLanes] do
      let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
      acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    return acc
  let w0 := revWord (vn.extractLsb' 0 32)
  let w1 := revWord (vn.extractLsb' 32 32)
  let w2 := revWord (vn.extractLsb' 64 32)
  let w3 := revWord (vn.extractLsb' 96 32)
  w3 ++ w2 ++ w1 ++ w0
/-- `ADD .4s`. -/
def add4s (vn vm : BitVec 128) : BitVec 128 := zipSimdLanes true 32 vn vm (fun a b => a + b)
/-- `EXT #8`. -/
def ext8 (vn vm : BitVec 128) : BitVec 128 := ((vm ++ vn) >>> (8 * 8)).truncate 128
/-- `TRN1`/`TRN2 .2d` (`part` = 0, 1). -/
def trn (part : Nat) (vn vm : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for p in [0:1] do
      acc := acc ||| (getSimdLane vn 64 (2 * p + part) <<< ((2 * p) * 64))
      acc := acc ||| (getSimdLane vm 64 (2 * p + part) <<< ((2 * p + 1) * 64))
    return acc

end AesGcmCtKenc
end

section
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmCtKenc.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmCtKenc

/-- Insert the 64-bit lane `e` (low bits) at lane `i`. -/
def setLane (d : BitVec 128) (i : Nat) (e : BitVec 128) : BitVec 128 :=
  (d &&& ~~~(((1#128 <<< 64) - 1#128) <<< (i * 64))) ||| (e <<< (i * 64))

/-- `BIF`: keep `d` where `m` is set, take `n` elsewhere. -/
def vbif (d n m : BitVec 128) : BitVec 128 := d ^^^ ((d ^^^ n) &&& ~~~m)

/-- `EOR` on the low halves (`.8b`). -/
def xor8 (a b : BitVec 128) : BitVec 128 := ((a ^^^ b).truncate 64).zeroExtend 128

/-- Lane-wise 32-bit subtraction. -/
def sub4s (vn vm : BitVec 128) : BitVec 128 :=
  Arm64.zipSimdLanes true 32 vn vm (fun a b => a - b)

namespace T

open Arm64 AesGcmCtFw

/-- `CSEL` after `CMP x, y`. -/
def csel64 (c : Arm64.CondCode) (x y a b : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds c (Arm64.AddWithCarry64 x (~~~y) true).2 = true then a else b

/-- 64-bit values. -/
inductive A where
  | reg (n : BitVec 5)
  | sp
  | lit (v : BitVec 64)
  | add (a : A) (off : BitVec 64)
  | addr (a b : A)
  | sub (a b : A)
  | and (a b : A)
  | lsr (a : A) (k : Nat)
  | lsrv (a b : A)
  | csel (c : CondCode) (x y a b : A)
  deriving DecidableEq

mutual
/-- 128-bit values. -/
inductive E where
  | v (j : BitVec 5)
  | zero
  | aese (k x : E)
  | mc (y : E)
  | pmull (a b : E)
  | pmull2 (a b : E)
  | xor (a b : E)
  | xor8 (a b : E)
  | xor3 (a b c : E)
  | or (a b : E)
  | and (a b : E)
  | bif (d n m : E)
  | add4s (a b : E)
  | sub4s (a b : E)
  | rev64 (a : E)
  | rev32 (a : E)
  | ext8 (a b : E)
  | trn (p : Nat) (a b : E)
  | insX (i : Nat) (x : A) (d : E)
  | insE (i j : Nat) (n d : E)
  | q (m : M) (a : A)
  | d (m : M) (a : A)
/-- Memories. -/
inductive M where
  | init
  | w128 (m : M) (a : A) (v : E)
end

deriving instance DecidableEq for E, M

def A.den (s : State) : A → BitVec 64
  | .reg n => s.regs.regs n
  | .sp => s.sp
  | .lit v => v
  | .add a off => a.den s + off
  | .addr a b => a.den s + b.den s
  | .sub a b => a.den s - b.den s
  | .and a b => a.den s &&& b.den s
  | .lsr a k => a.den s >>> k
  | .lsrv a b => a.den s >>> ((b.den s).toNat % 64)
  | .csel c x y a b => csel64 c (x.den s) (y.den s) (a.den s) (b.den s)

mutual
def E.den (s : State) : E → BitVec 128
  | .v j => s.vregs.regs j
  | .zero => 0#128
  | .aese k x => AesGcmCtKenc.aese (k.den s) (x.den s)
  | .mc y => AesGcmCtKenc.mc (y.den s)
  | .pmull a b => AesGcmCtKenc.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmCtKenc.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor8 a b => AesGcmCtKenc.xor8 (a.den s) (b.den s)
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .and a b => a.den s &&& b.den s
  | .bif d n m => AesGcmCtKenc.vbif (d.den s) (n.den s) (m.den s)
  | .add4s a b => AesGcmCtKenc.add4s (a.den s) (b.den s)
  | .sub4s a b => AesGcmCtKenc.sub4s (a.den s) (b.den s)
  | .rev64 a => AesGcmCtFw.rev64 (a.den s)
  | .rev32 a => AesGcmCtKenc.rev32s (a.den s)
  | .ext8 a b => AesGcmCtKenc.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmCtKenc.trn p (a.den s) (b.den s)
  | .insX i x d => setLane (d.den s) i (((x.den s).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))
  | .insE i j n d => setLane (d.den s) i (getSimdLane (n.den s) 64 j)
  | .q m a => (m.den s).read128 (a.den s)
  | .d m a => (m.den s).readSimdSized .D64 (a.den s)
def M.den (s : State) : M → Memory
  | .init => s.mem
  | .w128 m a v => (m.den s).write128 (a.den s) (v.den s)
end

structure SSt where
  v : BitVec 5 → E
  x : BitVec 5 → A
  m : M
  /-- operands of the last `SUBS`, if any -/
  f : Option (A × A)

def init : SSt := ⟨.v, .reg, .init, none⟩

def flagsDen (s : State) : Option (A × A) → PState
  | none => s.pstate
  | some (a, b) => (AddWithCarry64 (a.den s) (~~~(b.den s)) true).2

def SSt.setV (σ : SSt) (d : BitVec 5) (e : E) : SSt := { σ with v := upd σ.v d e }
def SSt.setX (σ : SSt) (n : BitVec 5) (a : A) : SSt := { σ with x := upd σ.x n a }

/-- One instruction; `none` on a shape that is not supported. -/
def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .aes .AESE d n => some (σ.setV d (.aese (σ.v n) (σ.v d)))
  | .aes .AESMC d n => if d = n then some (σ.setV d (.mc (σ.v n))) else none
  | .simdPmull false true m n d => some (σ.setV d (.pmull (σ.v n) (σ.v m)))
  | .simdPmull true true m n d => some (σ.setV d (.pmull2 (σ.v n) (σ.v m)))
  | .cryptoSha3FourReg false m a n d => some (σ.setV d (.xor3 (σ.v n) (σ.v m) (σ.v a)))
  | .simdThreeSame true true 0#2 m 3#5 n d => some (σ.setV d (.xor (σ.v n) (σ.v m)))
  | .simdThreeSame false true 0#2 m 3#5 n d => some (σ.setV d (.xor8 (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 3#5 n d => some (σ.setV d (.or (σ.v n) (σ.v m)))
  | .simdThreeSame true false 0#2 m 3#5 n d => some (σ.setV d (.and (σ.v n) (σ.v m)))
  | .simdThreeSame true true 3#2 m 3#5 n d => some (σ.setV d (.bif (σ.v d) (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 16#5 n d => some (σ.setV d (.add4s (σ.v n) (σ.v m)))
  | .simdThreeSame true true 2#2 m 16#5 n d => some (σ.setV d (.sub4s (σ.v n) (σ.v m)))
  | .simdTwoRegMisc true false 0#2 0#5 n d => some (σ.setV d (.rev64 (σ.v n)))
  | .simdTwoRegMisc true true 0#2 0#5 n d => some (σ.setV d (.rev32 (σ.v n)))
  | .simdExt true m 8#4 n d => some (σ.setV d (.ext8 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 2#3 n d => some (σ.setV d (.trn 0 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 6#3 n d => some (σ.setV d (.trn 1 (σ.v n) (σ.v m)))
  | .simdImmShift true false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdImmShift false false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdInsDup true false 24#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 1 (σ.x n) (σ.v d)))
  | .simdInsDup true false 8#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 0 (σ.x n) (σ.v d)))
  | .simdInsDup true true 8#5 8#4 n d => some (σ.setV d (.insE 0 1 (σ.v n) (σ.v d)))
  | .simdInsDup true true 24#5 0#4 n d => some (σ.setV d (.insE 1 0 (σ.v n) (σ.v d)))
  | .ldrSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (.add (σ.x n) off)))
  | .ldrSimd .D64 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.d σ.m (.add (σ.x n) off)))
  | .ldrSimd .Q128 t (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setX n (.add (σ.x n) off)).setV t (.q σ.m (σ.x n)))
  | .strSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (.add (σ.x n) off) (σ.v t) }
  | .ldpSimd .Q128 a b (.Offset (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setV a (.q σ.m (.add (σ.x n) off))).setV b (.q σ.m (.add (.add (σ.x n) off) 16#64)))
  | .ldpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) off)).setV a (.q σ.m (σ.x n))).setV b
        (.q σ.m (.add (σ.x n) 16#64)))
  | .stpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v b) }).setX n
        (.add (σ.x n) off))
  | .simdLdSt1Multi true true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (σ.x n)))
  | .simdLdSt1Multi false true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (σ.x n) (σ.v t) }
  | .simdLdSt1Multi false true _ 1 (.gpr n) true 31#5 t =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 σ.m (σ.x n) (σ.v t) }).setX n (.add (σ.x n) 16#64))
  | .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0 =>
    if n = 31#5 ∨ k = 31#5 then none else some { σ with f := some (σ.x n, σ.x k) }
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.addr (σ.x n) (σ.x k)))
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR 3 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      some (σ.setX d (.addr (σ.x n) (.lsr (σ.x k) 3)))
  | .addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (σ.x n) (σ.x k)))
  | .addSubShift .W64 .SUB (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (.lit 0#64) (σ.x k)))
  | .addSubImm .W64 .SUBS .xzr (.gpr n) imm false =>
    if n = 31#5 then none else some { σ with f := some (σ.x n, .lit (imm.zeroExtend 64)) }
  | .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else
      some (σ.setX d (.sub (σ.x n) (.lit (imm.zeroExtend 64))))
  | .addSubImm .W64 .ADD (.gpr d) .sp imm false =>
    if d = 31#5 then none else some (σ.setX d (.add .sp (imm.zeroExtend 64)))
  | .logicalImm .W64 .AND (.gpr d) (.gpr n) mask =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.and (σ.x n) (.lit mask)))
  | .logicalShift .W64 .ORR (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (σ.x k))
  | .logicalShift .W64 .ORN (.gpr d) .xzr .xzr .LSL 0 =>
    if d = 31#5 then none else some (σ.setX d (.lit (~~~(0#64))))
  | .moveWide .W64 .MOVZ (.gpr d) imm k =>
    if d = 31#5 then none else some (σ.setX d (.lit ((imm.zeroExtend 64) <<< k)))
  | .dataProc2 .W64 .LSRV (.gpr d) (.gpr n) (.gpr k) =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.lsrv (σ.x n) (σ.x k)))
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (σ.x k)))
      | none => none
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) .xzr c =>
    if d = 31#5 ∨ n = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (.lit 0#64)))
      | none => none
  | _ => none

def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => (sstep i σ).bind (run is)

structure Agree (s0 s : State) (σ : SSt) : Prop where
  v : ∀ j, s.vregs.regs j = (σ.v j).den s0
  x : ∀ n, s.regs.regs n = (σ.x n).den s0
  m : s.mem = σ.m.den s0
  f : s.pstate = flagsDen s0 σ.f
  sp : s.sp = s0.sp

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmCtFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmCtFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmCtFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmCtFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  -- BULLETS
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmCtFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmCtFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmCtFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmCtFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmCtFw.ex_mov d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmCtFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmCtKenc
end

section
/-! The straight-line blocks of the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

def wHead : List (BitVec 32) := [2432762858#32, 1279291904#32, 2852717541#32, 3535798319#32, 1325458463#32, 1310203391#32, 3506439333#32, 2457460901#32, 2332033189#32, 1847592990#32, 1321175006#32, 1847593921#32, 1321175006#32, 1847593922#32, 1321175006#32, 1847593923#32, 1321175006#32, 1847593924#32, 1321175006#32, 1847593925#32, 1321175006#32, 2906680602#32, 1847593926#32, 1321175006#32, 1847593927#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 2906745116#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263586#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263617#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 2906812699#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263618#32, 1311270978#32, 2906877210#32, 1311263617#32, 1311270945#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263623#32, 1311271143#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 2906941724#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263618#32, 1311270978#32, 1279291507#32, 1846755955#32, 1310722675#32, 2907009307#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263588#32, 1311271044#32, 1311263552#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263590#32, 1311271110#32, 1311263620#32, 1311271044#32, 2907073818#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 1311263619#32, 1311271011#32, 1311263623#32, 1311271143#32, 1321175006#32, 1036007708#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263586#32, 1311263585#32, 1311263588#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263584#32, 1311263589#32, 1311263590#32, 1311263591#32, 1311263587#32, 2336295940#32, 3942973471#32]

def iHead : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32) ::
  (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x00#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :: []

theorem sHead : Slice 48396 wHead :=
  slice_sub sAll 11 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dHead : wHead.map decode = iHead.map some := by decide +kernel

theorem gHead : ∀ i ∈ iHead, Good i := by
  unfold iHead
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainHead (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [16#5, 8#5, 3#5] s d (runI iHead s) → d 16#5 = 0 → d 8#5 = 0 → d 3#5 = 0 → Dlt (RW [⟨16#5, 0, 16, false⟩, ⟨8#5, 0, 240, false⟩, ⟨3#5, 0, 16, false⟩] s) s.mem (runI iHead s).mem → Q (runI iHead s)) :
    chain Q iHead s := by
  exact chain_fast [16#5, 8#5, 3#5] [⟨16#5, 0, 16, false⟩, ⟨8#5, 0, 240, false⟩, ⟨3#5, 0, 16, false⟩] iHead s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hIv, List.forall_mem_cons.mpr ⟨rg_rd hK, List.forall_mem_cons.mpr ⟨rg_rd hXi, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [16#5, 8#5, 3#5] [⟨16#5, 0, 16, false⟩, ⟨8#5, 0, 240, false⟩, ⟨3#5, 0, 16, false⟩] iHead s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hIv, List.forall_mem_cons.mpr ⟨rg_rd hK, List.forall_mem_cons.mpr ⟨rg_rd hXi, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace HeadSeg

theorem out_x0 (s : State) : (runI iHead s).regs.regs 0#5 =
    (s.regs.regs 0#5) :=
  runI_regs _ iHead s (by decide +kernel)

theorem out_x16 (s : State) : (runI iHead s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iHead s (by decide +kernel)

theorem out_x2 (s : State) : (runI iHead s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iHead s (by decide +kernel)

theorem out_x3 (s : State) : (runI iHead s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iHead s (by decide +kernel)

theorem out_x30 (s : State) : (runI iHead s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iHead s (by decide +kernel)

theorem out_x8 (s : State) : (runI iHead s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iHead s (by decide +kernel)

def sym : T.SSt := (T.run (iHead.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iHead.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iHead.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iHead.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iHead s) (runI (iHead.filter fun i => !isVec i) s) :=
  runI_filter iHead s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 0#5) ∧ p.2 = (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5)))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.reg 0#5), (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iHead s).pstate =
    (AddWithCarry64 (s.regs.regs 0#5) (~~~((((s.regs.regs 9#5) - ((0x001#12).zeroExtend 64)) &&& (0xffffffffffffff80#64)) + (s.regs.regs 0#5))) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

theorem sym_x10 : sym.x 10#5 = (.add .sp ((0x040#12).zeroExtend 64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x10 (s : State) : (runI iHead s).regs.regs 10#5 =
    (s.sp + ((0x040#12).zeroExtend 64)) := by
  rw [(proj s).regs, (agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x4 : sym.x 4#5 = (.addr (.reg 0#5) (.lsr (.reg 1#5) 3)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x4 (s : State) : (runI iHead s).regs.regs 4#5 =
    ((s.regs.regs 0#5) + ((s.regs.regs 1#5) >>> 3)) := by
  rw [(proj s).regs, (agree s).x, sym_x4]; simp only [T.A.den]

theorem sym_x5 : sym.x 5#5 = (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x5 (s : State) : (runI iHead s).regs.regs 5#5 =
    ((((s.regs.regs 9#5) - ((0x001#12).zeroExtend 64)) &&& (0xffffffffffffff80#64)) + (s.regs.regs 0#5)) := by
  rw [(proj s).regs, (agree s).x, sym_x5]; simp only [T.A.den]

end HeadSeg

def wLoad : List (BitVec 32) := [2898338824#32, 2898340874#32, 3456135432#32, 1847593920#32, 1321175006#32, 3456201001#32, 3456332139#32, 1847593921#32, 1321175006#32, 2898342924#32, 2898344974#32, 3456266570#32, 3942973471#32, 1847593922#32, 1321175006#32, 2894144584#32, 2894146634#32, 1847593923#32, 1321175006#32, 3456397708#32, 3456594415#32, 3456528846#32, 3456463277#32, 2894148684#32, 1847593924#32, 2894150734#32, 1321175006#32]

def iLoad : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1c#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1c#5 0x09#5 0x09#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1c#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1c#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1c#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1c#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1c#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1c#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

theorem sLoad : Slice 49416 wLoad :=
  slice_sub sAll 266 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dLoad : wLoad.map decode = iLoad.map some := by decide +kernel

theorem gLoad : ∀ i ∈ iLoad, Good i := by
  unfold iLoad
  exact
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_stp _ _ _ _) <|
    good_cons (good_stp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_stp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_stp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainLoad (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5] s d (runI iLoad s) → d 0#5 = 128 → d 2#5 = 128 → Dlt (RW [⟨0#5, 0, 128, false⟩, ⟨2#5, 0, 128, true⟩] s) s.mem (runI iLoad s).mem → Q (runI iLoad s)) :
    chain Q iLoad s := by
  exact chain_fast [0#5, 2#5] [⟨0#5, 0, 128, false⟩, ⟨2#5, 0, 128, true⟩] iLoad s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_nil _⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5] [⟨0#5, 0, 128, false⟩, ⟨2#5, 0, 128, true⟩] iLoad s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_nil _⟩⟩) (by decide +kernel)))

namespace LoadSeg

theorem out_x10 (s : State) : (runI iLoad s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iLoad s (by decide +kernel)

theorem out_x16 (s : State) : (runI iLoad s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iLoad s (by decide +kernel)

theorem out_x3 (s : State) : (runI iLoad s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iLoad s (by decide +kernel)

theorem out_x30 (s : State) : (runI iLoad s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iLoad s (by decide +kernel)

theorem out_x4 (s : State) : (runI iLoad s).regs.regs 4#5 =
    (s.regs.regs 4#5) :=
  runI_regs _ iLoad s (by decide +kernel)

theorem out_x5 (s : State) : (runI iLoad s).regs.regs 5#5 =
    (s.regs.regs 5#5) :=
  runI_regs _ iLoad s (by decide +kernel)

theorem out_x8 (s : State) : (runI iLoad s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iLoad s (by decide +kernel)

def sym : T.SSt := (T.run (iLoad.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iLoad.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iLoad.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iLoad.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iLoad s) (runI (iLoad.filter fun i => !isVec i) s) :=
  runI_filter iLoad s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) ∧ p.2 = (.reg 5#5))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64), (.reg 5#5)) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iLoad s).pstate =
    (AddWithCarry64 (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) (~~~(s.regs.regs 5#5)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

theorem sym_x0 : sym.x 0#5 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iLoad s).regs.regs 0#5 =
    (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iLoad s).regs.regs 2#5 =
    (((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end LoadSeg

def wBody : List (BitVec 32) := [2906680602#32, 1847593925#32, 1321175006#32, 1036002421#32, 1036005496#32, 1310722411#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1310722345#32, 1847593926#32, 1321175006#32, 1310722312#32, 1310722444#32, 1846755955#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1311263555#32, 1311271011#32, 1311263557#32, 1311271077#32, 1847593927#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263556#32, 1311271044#32, 2906745116#32, 1848843528#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263585#32, 1311270945#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263587#32, 1311271011#32, 1311263589#32, 1311271077#32, 1324998929#32, 251257107#32, 1324867888#32, 1321740594#32, 1321756968#32, 1311263591#32, 1311271143#32, 1311263617#32, 1311270945#32, 1311263621#32, 1311271077#32, 1311263622#32, 1311271110#32, 1311263618#32, 1311270978#32, 251126071#32, 1311263620#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263558#32, 1311271110#32, 1311263616#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1311263556#32, 1311271044#32, 1310722510#32, 1324671337#32, 1311263555#32, 1311271011#32, 2906812699#32, 1310722378#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1848647217#32, 1324802397#32, 1310722477#32, 250929524#32, 1849106035#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1322002864#32, 3458016817#32, 251060566#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1321871741#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1321888106#32, 1848777992#32, 2906877210#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263620#32, 1311271044#32, 1849498954#32, 1311263618#32, 1311270978#32, 1310722543#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1324736861#32, 1324933394#32, 1311263616#32, 1311270912#32, 251191576#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263553#32, 1311270945#32, 1311263559#32, 1311271143#32, 1849171538#32, 250995029#32, 1311263557#32, 1311271077#32, 3457569395#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 2906941724#32, 1324999048#32, 1311263589#32, 1311271077#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 1311263586#32, 1311270978#32, 3457513042#32, 1035996277#32, 1035999352#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 251257241#32, 1322019244#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1324868010#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 251126199#32, 1322133997#32, 1848647052#32, 1311263619#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263617#32, 1311270945#32, 1324933520#32, 251191704#32, 1311263618#32, 1311270978#32, 1311263621#32, 1311271077#32, 1324802507#32, 251060694#32, 1311263622#32, 1311271110#32, 1322150382#32, 1311263620#32, 1311271044#32, 3457696338#32, 1311263559#32, 1311271143#32, 1311263557#32, 1311271077#32, 1848450510#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 2907009307#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1324671468#32, 3457769075#32, 250929652#32, 4248830288#32, 1324736973#32, 250995157#32, 1311263553#32, 1311270945#32, 3457496658#32, 3457569395#32, 3456641585#32, 1311263588#32, 1311271044#32, 1311263587#32, 1311271011#32, 1311263589#32, 1311271077#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1321175006#32, 1311263585#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 3456840241#32, 2907073818#32, 1847593940#32, 1846624821#32, 2898338824#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1321175006#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 250667581#32, 1311263617#32, 1311270945#32, 1311263559#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1847593942#32, 1321175006#32, 1311263620#32, 1311271044#32, 3457240658#32, 1311263557#32, 1311271077#32, 1036007708#32, 1311263591#32, 2898340874#32, 1311263554#32, 1311270978#32, 1311263556#32, 1311271044#32, 3458029138#32, 1311263553#32, 1311270945#32, 2898342924#32, 2898344974#32, 1311263586#32, 1311263588#32, 1847593943#32, 1321175006#32, 1311263589#32, 1311263552#32, 1311270912#32, 1311263587#32, 3942973471#32, 3456266570#32, 1847593945#32, 1321175006#32, 1311263584#32, 1311263590#32, 3456463277#32, 1846690389#32, 250667601#32, 1311263585#32, 3456397708#32, 1847593924#32, 3456332139#32, 1320754979#32, 3456201001#32, 3456135432#32, 1321175006#32, 2894144584#32, 1320623842#32, 3456594415#32, 3457500787#32, 2894146634#32, 3456528846#32, 1320558273#32, 2894148684#32, 2894150734#32, 1320427136#32]

def iBody : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x14#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1c#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x19#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1c#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1c#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1c#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1c#5 0x09#5 0x09#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1c#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x03#5 0x17#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1c#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x11#5 0x13#5 0x13#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1c#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x03#5 0x16#5 0x01#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x03#5 0x14#5 0x00#5) :: []

theorem sBody : Slice 49528 wBody :=
  slice_sub sAll 294 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dBody : wBody.map decode = iBody.map some := by decide +kernel

theorem gBody : ∀ i ∈ iBody, Good i := by
  unfold iBody
  exact
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_stp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_stp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_stp _ _ _ _) <|
    good_cons (good_stp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainBodyT (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5, 8#5, 10#5] s d (runI iBody s) → d 0#5 = 128 → d 2#5 = 128 → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Dlt (RW [⟨0#5, 0, 128, false⟩, ⟨2#5, 0, 128, true⟩, ⟨3#5, 32, 224, false⟩, ⟨8#5, 0, 240, false⟩, ⟨10#5, 0, 8, false⟩] s) s.mem (runI iBody s).mem → Q (runI iBody s)) :
    chain Q iBody s := by
  exact chain_fast [0#5, 2#5, 3#5, 8#5, 10#5] [⟨0#5, 0, 128, false⟩, ⟨2#5, 0, 128, true⟩, ⟨3#5, 32, 224, false⟩, ⟨8#5, 0, 240, false⟩, ⟨10#5, 0, 8, false⟩] iBody s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_cons.mpr ⟨rg_rd hK, List.forall_mem_cons.mpr ⟨rg_rd hM, List.forall_mem_nil _⟩⟩⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5, 3#5, 8#5, 10#5] [⟨0#5, 0, 128, false⟩, ⟨2#5, 0, 128, true⟩, ⟨3#5, 32, 224, false⟩, ⟨8#5, 0, 240, false⟩, ⟨10#5, 0, 8, false⟩] iBody s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_cons.mpr ⟨rg_rd hK, List.forall_mem_cons.mpr ⟨rg_rd hM, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)))

namespace BodySeg

theorem out_x10 (s : State) : (runI iBody s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iBody s (by decide +kernel)

theorem out_x16 (s : State) : (runI iBody s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iBody s (by decide +kernel)

theorem out_x3 (s : State) : (runI iBody s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iBody s (by decide +kernel)

theorem out_x30 (s : State) : (runI iBody s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iBody s (by decide +kernel)

theorem out_x4 (s : State) : (runI iBody s).regs.regs 4#5 =
    (s.regs.regs 4#5) :=
  runI_regs _ iBody s (by decide +kernel)

theorem out_x5 (s : State) : (runI iBody s).regs.regs 5#5 =
    (s.regs.regs 5#5) :=
  runI_regs _ iBody s (by decide +kernel)

theorem out_x8 (s : State) : (runI iBody s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iBody s (by decide +kernel)

def sym : T.SSt := (T.run (iBody.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iBody.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iBody.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iBody.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iBody s) (runI (iBody.filter fun i => !isVec i) s) :=
  runI_filter iBody s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) ∧ p.2 = (.reg 5#5))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64), (.reg 5#5)) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iBody s).pstate =
    (AddWithCarry64 (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) (~~~(s.regs.regs 5#5)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

theorem sym_x0 : sym.x 0#5 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iBody s).regs.regs 0#5 =
    (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iBody s).regs.regs 2#5 =
    (((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end BodySeg

def wTail : List (BitVec 32) := [1847593925#32, 2906680602#32, 1321175006#32, 1310722378#32, 1847593926#32, 1321175006#32, 1310722477#32, 1036002421#32, 1036005496#32, 1847593927#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1311263552#32, 1311270912#32, 1311263554#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1846755955#32, 1310722312#32, 1311263585#32, 1311270945#32, 1310722345#32, 2906745116#32, 1311263587#32, 1311271011#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1311263586#32, 1311270978#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1311263584#32, 1311270912#32, 1311263589#32, 1311271077#32, 1311263588#32, 1311271044#32, 1848843528#32, 1310722411#32, 1311263590#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 2906812699#32, 1321740594#32, 1324998929#32, 1310722510#32, 1311263556#32, 1311271044#32, 1324867888#32, 1311263559#32, 1311271143#32, 251257107#32, 1321756968#32, 1324802397#32, 1311263558#32, 1311271110#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1848647217#32, 251126071#32, 1324671337#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1848777992#32, 1311263557#32, 1311271077#32, 251060566#32, 1311263585#32, 1311270945#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1311263588#32, 1311271044#32, 1311263622#32, 1311271110#32, 1324933394#32, 3458016817#32, 1311263591#32, 1311271143#32, 1321871741#32, 1321888106#32, 1311263589#32, 1311271077#32, 1849106035#32, 1311263587#32, 1311271011#32, 250929524#32, 251191576#32, 1849498954#32, 1310722444#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263620#32, 1311271044#32, 2906877210#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1324736861#32, 250995029#32, 3457569395#32, 1849171538#32, 1311263621#32, 1311271077#32, 1310722543#32, 1322002864#32, 1311263619#32, 1311271011#32, 1311263618#32, 1311270978#32, 3457513042#32, 1311263559#32, 1311271143#32, 1311263556#32, 1311271044#32, 1311263558#32, 1311271110#32, 1035996277#32, 1035999352#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1324999048#32, 251257241#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 2906941724#32, 1311263585#32, 1311270945#32, 1311263588#32, 1311271044#32, 1324868010#32, 1322019244#32, 1311263589#32, 1311271077#32, 1311263590#32, 1311271110#32, 251126199#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 1848647052#32, 1324802507#32, 251060694#32, 1311263586#32, 1311270978#32, 1322133997#32, 1322150382#32, 1311263584#32, 1311270912#32, 1311263623#32, 1311271143#32, 3457769075#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263621#32, 1311271077#32, 1848450510#32, 1311263616#32, 1311270912#32, 1324933520#32, 251191704#32, 1311263617#32, 1311270945#32, 1324671468#32, 1324736973#32, 250995157#32, 250929652#32, 3457696338#32, 3456641585#32, 2907009307#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 3456840241#32, 3457496658#32, 4248830288#32, 3457569395#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263556#32, 1311271044#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 250667581#32, 3457240658#32, 1311263623#32, 1311271143#32, 2907073818#32, 1846624821#32, 1311263618#32, 1311270978#32, 3458029138#32, 1311263617#32, 1311270945#32, 1311263622#32, 1311271110#32, 1311263616#32, 1311270912#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 250667601#32, 1311263619#32, 1311271011#32, 1036007708#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1846690389#32, 1311263556#32, 1311271044#32, 1321175006#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263584#32, 3457500787#32, 1311263589#32, 1311263585#32, 1311263587#32, 1311263588#32, 1311263591#32, 1311263586#32, 1311263590#32]

def iTail : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x11#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) :: []

theorem sTail : Slice 50920 wTail :=
  slice_sub sAll 642 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dTail : wTail.map decode = iTail.map some := by decide +kernel

theorem gTail : ∀ i ∈ iTail, Good i := by
  unfold iTail
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainTailT (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5, 8#5, 10#5] s d (runI iTail s) → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Dlt (RW [⟨3#5, 32, 224, false⟩, ⟨8#5, 0, 240, false⟩, ⟨10#5, 0, 8, false⟩] s) s.mem (runI iTail s).mem → Q (runI iTail s)) :
    chain Q iTail s := by
  exact chain_fast [3#5, 8#5, 10#5] [⟨3#5, 32, 224, false⟩, ⟨8#5, 0, 240, false⟩, ⟨10#5, 0, 8, false⟩] iTail s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_cons.mpr ⟨rg_rd hK, List.forall_mem_cons.mpr ⟨rg_rd hM, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [3#5, 8#5, 10#5] [⟨3#5, 32, 224, false⟩, ⟨8#5, 0, 240, false⟩, ⟨10#5, 0, 8, false⟩] iTail s hal
        (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_cons.mpr ⟨rg_rd hK, List.forall_mem_cons.mpr ⟨rg_rd hM, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace TailSeg

theorem out_x0 (s : State) : (runI iTail s).regs.regs 0#5 =
    (s.regs.regs 0#5) :=
  runI_regs _ iTail s (by decide +kernel)

theorem out_x10 (s : State) : (runI iTail s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iTail s (by decide +kernel)

theorem out_x16 (s : State) : (runI iTail s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iTail s (by decide +kernel)

theorem out_x2 (s : State) : (runI iTail s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iTail s (by decide +kernel)

theorem out_x3 (s : State) : (runI iTail s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iTail s (by decide +kernel)

theorem out_x30 (s : State) : (runI iTail s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iTail s (by decide +kernel)

theorem out_x4 (s : State) : (runI iTail s).regs.regs 4#5 =
    (s.regs.regs 4#5) :=
  runI_regs _ iTail s (by decide +kernel)

theorem out_x8 (s : State) : (runI iTail s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iTail s (by decide +kernel)

end TailSeg

def wTStart : List (BitVec 32) := [2907071608#32, 1847149369#32, 3405774981#32, 1019282440#32, 2906936436#32, 1846821524#32, 1846755952#32, 2907004022#32, 1846952662#32, 1847018231#32, 1320951709#32, 4043423935#32, 3456136457#32]

def iTStart : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x08#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x1d#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x08#5 0x09#5) :: []

theorem sTStart : Slice 52184 wTStart :=
  slice_sub sAll 958 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dTStart : wTStart.map decode = iTStart.map some := by decide +kernel

theorem gTStart : ∀ i ∈ iTStart, Good i := by
  unfold iTStart
  exact
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldp _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainTStart (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 3#5] s d (runI iTStart s) → d 0#5 = 16 → d 3#5 = 0 → Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨3#5, 32, 224, false⟩] s) s.mem (runI iTStart s).mem → Q (runI iTStart s)) :
    chain Q iTStart s := by
  exact chain_fast [0#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨3#5, 32, 224, false⟩] iTStart s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨3#5, 32, 224, false⟩] iTStart s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩) (by decide +kernel)))

namespace TStartSeg

theorem out_x10 (s : State) : (runI iTStart s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iTStart s (by decide +kernel)

theorem out_x16 (s : State) : (runI iTStart s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iTStart s (by decide +kernel)

theorem out_x2 (s : State) : (runI iTStart s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iTStart s (by decide +kernel)

theorem out_x3 (s : State) : (runI iTStart s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iTStart s (by decide +kernel)

theorem out_x30 (s : State) : (runI iTStart s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iTStart s (by decide +kernel)

theorem out_x8 (s : State) : (runI iTStart s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iTStart s (by decide +kernel)

def sym : T.SSt := (T.run (iTStart.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iTStart.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iTStart.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iTStart.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iTStart s) (runI (iTStart.filter fun i => !isVec i) s) :=
  runI_filter iTStart s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.sub (.reg 4#5) (.reg 0#5)) ∧ p.2 = (.lit ((0x070#12).zeroExtend 64)))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.sub (.reg 4#5) (.reg 0#5)), (.lit ((0x070#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iTStart s).pstate =
    (AddWithCarry64 ((s.regs.regs 4#5) - (s.regs.regs 0#5)) (~~~((0x070#12).zeroExtend 64)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iTStart s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x5 : sym.x 5#5 = (.sub (.reg 4#5) (.reg 0#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x5 (s : State) : (runI iTStart s).regs.regs 5#5 =
    ((s.regs.regs 4#5) - (s.regs.regs 0#5)) := by
  rw [(proj s).regs, (agree s).x, sym_x5]; simp only [T.A.den]

end TStartSeg

def wFin : List (BitVec 32) := [2453674017#32, 3506569249#32, 3405841377#32, 2856256486#32, 2453674017#32, 2596349126#32, 4043374655#32, 2856256487#32, 2594156750#32, 2592518381#32, 1309154720#32, 1035995252#32, 1846821524#32, 1279291482#32, 1310203328#32, 1310727465#32, 1310722344#32, 1847593950#32, 1860181833#32, 1031799326#32, 1848646920#32, 1275097161#32, 1846035728#32, 1324671260#32, 250929434#32, 1849433649#32, 1849302643#32, 774381072#32, 250995216#32, 1848647250#32, 4248830288#32, 1846624821#32, 3457240658#32, 250667581#32, 3458029138#32, 250667601#32, 1846690389#32, 3457242739#32, 1846755955#32, 1310722675#32, 1275097203#32, 2852717536#32]

def iFin : List Instr :=
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x09#5) ::
  (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x09#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :: []

theorem sFin : Slice 52852 wFin :=
  slice_sub sAll 1125 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dFin : wFin.map decode = iFin.map some := by decide +kernel

theorem gFin : ∀ i ∈ iFin, Good i := by
  unfold iFin
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_str _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainFin (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hIv : Wr s.mem (baseVal s (some 16#5)) 16)
    (hOr : Rd s.mem (baseVal s (some 2#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hXi : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [16#5, 2#5, 10#5, 3#5] s d (runI iFin s) → d 16#5 = 0 → d 2#5 = 0 → d 10#5 = 0 → d 3#5 = 0 → Dlt (RW [⟨16#5, 0, 16, true⟩, ⟨2#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨10#5, 0, 8, false⟩, ⟨3#5, 32, 224, false⟩, ⟨3#5, 0, 16, true⟩] s) s.mem (runI iFin s).mem → Q (runI iFin s)) :
    chain Q iFin s := by
  exact chain_fast [16#5, 2#5, 10#5, 3#5] [⟨16#5, 0, 16, true⟩, ⟨2#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨10#5, 0, 8, false⟩, ⟨3#5, 32, 224, false⟩, ⟨3#5, 0, 16, true⟩] iFin s _ hal
    (List.forall_mem_cons.mpr ⟨rg_wr hIv, List.forall_mem_cons.mpr ⟨rg_rd hOr, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rd hM, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_cons.mpr ⟨rg_wr hXi, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [16#5, 2#5, 10#5, 3#5] [⟨16#5, 0, 16, true⟩, ⟨2#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨10#5, 0, 8, false⟩, ⟨3#5, 32, 224, false⟩, ⟨3#5, 0, 16, true⟩] iFin s hal
        (List.forall_mem_cons.mpr ⟨rg_wr hIv, List.forall_mem_cons.mpr ⟨rg_rd hOr, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rd hM, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_cons.mpr ⟨rg_wr hXi, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)))

namespace FinSeg

theorem out_x30 (s : State) : (runI iFin s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iFin s (by decide +kernel)

end FinSeg

def wCasc1 : List (BitVec 32) := [251716627#32, 1319509191#32, 251716625#32, 1319443622#32, 1319378053#32, 1319312484#32, 1319246915#32, 1858045918#32, 1319181346#32, 251716626#32, 4043407551#32]

def iCasc1 : List Instr :=
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x02#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x12#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x060#12 false) :: []

theorem sCasc1 : Slice 52240 wCasc1 :=
  slice_sub sAll 972 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dCasc1 : wCasc1.map decode = iCasc1.map some := by decide +kernel

theorem gCasc1 : ∀ i ∈ iCasc1, Good i := by
  unfold iCasc1
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainCasc1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc1 s) → d 3#5 = 0 → Dlt (RW [⟨3#5, 32, 224, false⟩] s) s.mem (runI iCasc1 s).mem → Q (runI iCasc1 s)) :
    chain Q iCasc1 s := by
  exact chain_fast [3#5] [⟨3#5, 32, 224, false⟩] iCasc1 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel)
      (block_dlt [3#5] [⟨3#5, 32, 224, false⟩] iCasc1 s hal
        (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩) (by decide +kernel)))

namespace Casc1Seg

theorem out_x0 (s : State) : (runI iCasc1 s).regs.regs 0#5 =
    (s.regs.regs 0#5) :=
  runI_regs _ iCasc1 s (by decide +kernel)

theorem out_x10 (s : State) : (runI iCasc1 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iCasc1 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iCasc1 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iCasc1 s (by decide +kernel)

theorem out_x2 (s : State) : (runI iCasc1 s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iCasc1 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iCasc1 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iCasc1 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iCasc1 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iCasc1 s (by decide +kernel)

theorem out_x5 (s : State) : (runI iCasc1 s).regs.regs 5#5 =
    (s.regs.regs 5#5) :=
  runI_regs _ iCasc1 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iCasc1 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iCasc1 s (by decide +kernel)

def sym : T.SSt := (T.run (iCasc1.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iCasc1.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iCasc1.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iCasc1.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iCasc1 s) (runI (iCasc1.filter fun i => !isVec i) s) :=
  runI_filter iCasc1 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x060#12).zeroExtend 64)))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x060#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iCasc1 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x060#12).zeroExtend 64)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end Casc1Seg

def wCasc2 : List (BitVec 32) := [1319509191#32, 1319443622#32, 4043391167#32, 1319378053#32, 1319312484#32, 1319181347#32, 1858045918#32]

def iCasc2 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x050#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

theorem sCasc2 : Slice 52288 wCasc2 :=
  slice_sub sAll 984 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dCasc2 : wCasc2.map decode = iCasc2.map some := by decide +kernel

theorem gCasc2 : ∀ i ∈ iCasc2, Good i := by
  unfold iCasc2
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainCasc2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc2 s) → d 3#5 = 0 → Dlt (RW [⟨3#5, 32, 224, false⟩] s) s.mem (runI iCasc2 s).mem → Q (runI iCasc2 s)) :
    chain Q iCasc2 s := by
  exact chain_fast [3#5] [⟨3#5, 32, 224, false⟩] iCasc2 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel)
      (block_dlt [3#5] [⟨3#5, 32, 224, false⟩] iCasc2 s hal
        (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩) (by decide +kernel)))

namespace Casc2Seg

theorem out_x0 (s : State) : (runI iCasc2 s).regs.regs 0#5 =
    (s.regs.regs 0#5) :=
  runI_regs _ iCasc2 s (by decide +kernel)

theorem out_x10 (s : State) : (runI iCasc2 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iCasc2 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iCasc2 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iCasc2 s (by decide +kernel)

theorem out_x2 (s : State) : (runI iCasc2 s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iCasc2 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iCasc2 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iCasc2 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iCasc2 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iCasc2 s (by decide +kernel)

theorem out_x5 (s : State) : (runI iCasc2 s).regs.regs 5#5 =
    (s.regs.regs 5#5) :=
  runI_regs _ iCasc2 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iCasc2 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iCasc2 s (by decide +kernel)

def sym : T.SSt := (T.run (iCasc2.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iCasc2.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iCasc2.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iCasc2.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iCasc2 s) (runI (iCasc2.filter fun i => !isVec i) s) :=
  runI_filter iCasc2 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x050#12).zeroExtend 64)))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x050#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iCasc2 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x050#12).zeroExtend 64)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end Casc2Seg

def wCasc3 : List (BitVec 32) := [1319509191#32, 1858045918#32, 1319443622#32, 1319378053#32, 4043374783#32, 1319181348#32]

def iCasc3 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x040#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x04#5) :: []

theorem sCasc3 : Slice 52320 wCasc3 :=
  slice_sub sAll 992 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dCasc3 : wCasc3.map decode = iCasc3.map some := by decide +kernel

theorem gCasc3 : ∀ i ∈ iCasc3, Good i := by
  unfold iCasc3
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainCasc3 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc3 s) → d 3#5 = 0 → Dlt (RW [⟨3#5, 32, 224, false⟩] s) s.mem (runI iCasc3 s).mem → Q (runI iCasc3 s)) :
    chain Q iCasc3 s := by
  exact chain_fast [3#5] [⟨3#5, 32, 224, false⟩] iCasc3 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel)
      (block_dlt [3#5] [⟨3#5, 32, 224, false⟩] iCasc3 s hal
        (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩) (by decide +kernel)))

namespace Casc3Seg

theorem out_x0 (s : State) : (runI iCasc3 s).regs.regs 0#5 =
    (s.regs.regs 0#5) :=
  runI_regs _ iCasc3 s (by decide +kernel)

theorem out_x10 (s : State) : (runI iCasc3 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iCasc3 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iCasc3 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iCasc3 s (by decide +kernel)

theorem out_x2 (s : State) : (runI iCasc3 s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iCasc3 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iCasc3 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iCasc3 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iCasc3 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iCasc3 s (by decide +kernel)

theorem out_x5 (s : State) : (runI iCasc3 s).regs.regs 5#5 =
    (s.regs.regs 5#5) :=
  runI_regs _ iCasc3 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iCasc3 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iCasc3 s (by decide +kernel)

def sym : T.SSt := (T.run (iCasc3.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iCasc3.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iCasc3.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iCasc3.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iCasc3 s) (runI (iCasc3.filter fun i => !isVec i) s) :=
  runI_filter iCasc3 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x040#12).zeroExtend 64)))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x040#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iCasc3 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x040#12).zeroExtend 64)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end Casc3Seg

def wCasc4 : List (BitVec 32) := [4043358399#32, 1319509191#32, 1319443622#32, 1319181349#32, 1858045918#32]

def iCasc4 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x030#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

theorem sCasc4 : Slice 52348 wCasc4 :=
  slice_sub sAll 999 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dCasc4 : wCasc4.map decode = iCasc4.map some := by decide +kernel

theorem gCasc4 : ∀ i ∈ iCasc4, Good i := by
  unfold iCasc4
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainCasc4 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc4 s) → d 3#5 = 0 → Dlt (RW [⟨3#5, 32, 224, false⟩] s) s.mem (runI iCasc4 s).mem → Q (runI iCasc4 s)) :
    chain Q iCasc4 s := by
  exact chain_fast [3#5] [⟨3#5, 32, 224, false⟩] iCasc4 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel)
      (block_dlt [3#5] [⟨3#5, 32, 224, false⟩] iCasc4 s hal
        (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩) (by decide +kernel)))

namespace Casc4Seg

theorem out_x0 (s : State) : (runI iCasc4 s).regs.regs 0#5 =
    (s.regs.regs 0#5) :=
  runI_regs _ iCasc4 s (by decide +kernel)

theorem out_x10 (s : State) : (runI iCasc4 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iCasc4 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iCasc4 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iCasc4 s (by decide +kernel)

theorem out_x2 (s : State) : (runI iCasc4 s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iCasc4 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iCasc4 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iCasc4 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iCasc4 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iCasc4 s (by decide +kernel)

theorem out_x5 (s : State) : (runI iCasc4 s).regs.regs 5#5 =
    (s.regs.regs 5#5) :=
  runI_regs _ iCasc4 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iCasc4 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iCasc4 s (by decide +kernel)

def sym : T.SSt := (T.run (iCasc4.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iCasc4.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iCasc4.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iCasc4.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iCasc4 s) (runI (iCasc4.filter fun i => !isVec i) s) :=
  runI_filter iCasc4 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x030#12).zeroExtend 64)))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x030#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iCasc4 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x030#12).zeroExtend 64)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end Casc4Seg

def wCasc5 : List (BitVec 32) := [4043342015#32, 1319509191#32, 1035999352#32, 1319181350#32, 1858045918#32]

def iCasc5 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

theorem sCasc5 : Slice 52372 wCasc5 :=
  slice_sub sAll 1005 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dCasc5 : wCasc5.map decode = iCasc5.map some := by decide +kernel

theorem gCasc5 : ∀ i ∈ iCasc5, Good i := by
  unfold iCasc5
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainCasc5 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc5 s) → d 3#5 = 0 → Dlt (RW [⟨3#5, 32, 224, false⟩] s) s.mem (runI iCasc5 s).mem → Q (runI iCasc5 s)) :
    chain Q iCasc5 s := by
  exact chain_fast [3#5] [⟨3#5, 32, 224, false⟩] iCasc5 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel)
      (block_dlt [3#5] [⟨3#5, 32, 224, false⟩] iCasc5 s hal
        (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩) (by decide +kernel)))

namespace Casc5Seg

theorem out_x0 (s : State) : (runI iCasc5 s).regs.regs 0#5 =
    (s.regs.regs 0#5) :=
  runI_regs _ iCasc5 s (by decide +kernel)

theorem out_x10 (s : State) : (runI iCasc5 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iCasc5 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iCasc5 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iCasc5 s (by decide +kernel)

theorem out_x2 (s : State) : (runI iCasc5 s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iCasc5 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iCasc5 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iCasc5 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iCasc5 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iCasc5 s (by decide +kernel)

theorem out_x5 (s : State) : (runI iCasc5 s).regs.regs 5#5 =
    (s.regs.regs 5#5) :=
  runI_regs _ iCasc5 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iCasc5 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iCasc5 s (by decide +kernel)

def sym : T.SSt := (T.run (iCasc5.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iCasc5.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iCasc5.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iCasc5.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iCasc5 s) (runI (iCasc5.filter fun i => !isVec i) s) :=
  runI_filter iCasc5 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x020#12).zeroExtend 64)))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x020#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iCasc5 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x020#12).zeroExtend 64)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end Casc5Seg

def wCasc6 : List (BitVec 32) := [1319181351#32, 1858045918#32, 4043325631#32]

def iCasc6 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x010#12 false) :: []

theorem sCasc6 : Slice 52396 wCasc6 :=
  slice_sub sAll 1011 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dCasc6 : wCasc6.map decode = iCasc6.map some := by decide +kernel

theorem gCasc6 : ∀ i ∈ iCasc6, Good i := by
  unfold iCasc6
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainCasc6 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc6 s) → d 3#5 = 0 → Dlt (RW [⟨3#5, 32, 224, false⟩] s) s.mem (runI iCasc6 s).mem → Q (runI iCasc6 s)) :
    chain Q iCasc6 s := by
  exact chain_fast [3#5] [⟨3#5, 32, 224, false⟩] iCasc6 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel)
      (block_dlt [3#5] [⟨3#5, 32, 224, false⟩] iCasc6 s hal
        (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩) (by decide +kernel)))

namespace Casc6Seg

theorem out_x0 (s : State) : (runI iCasc6 s).regs.regs 0#5 =
    (s.regs.regs 0#5) :=
  runI_regs _ iCasc6 s (by decide +kernel)

theorem out_x10 (s : State) : (runI iCasc6 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iCasc6 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iCasc6 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iCasc6 s (by decide +kernel)

theorem out_x2 (s : State) : (runI iCasc6 s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iCasc6 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iCasc6 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iCasc6 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iCasc6 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iCasc6 s (by decide +kernel)

theorem out_x5 (s : State) : (runI iCasc6 s).regs.regs 5#5 =
    (s.regs.regs 5#5) :=
  runI_regs _ iCasc6 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iCasc6 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iCasc6 s (by decide +kernel)

def sym : T.SSt := (T.run (iCasc6.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iCasc6.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iCasc6.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iCasc6.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iCasc6 s) (runI (iCasc6.filter fun i => !isVec i) s) :=
  runI_filter iCasc6 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x010#12).zeroExtend 64)))) = some true := by
  decide +kernel

theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x010#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]

theorem out_flags (s : State) : (runI iCasc6 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x010#12).zeroExtend 64)) true).2 := by
  rw [(proj s).pstate, (agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end Casc6Seg

def wCasc7 : List (BitVec 32) := [1858045918#32, 1035996277#32]

def iCasc7 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) :: []

theorem sCasc7 : Slice 52412 wCasc7 :=
  slice_sub sAll 1015 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dCasc7 : wCasc7.map decode = iCasc7.map some := by decide +kernel

theorem gCasc7 : ∀ i ∈ iCasc7, Good i := by
  unfold iCasc7
  exact
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_nil

theorem chainCasc7 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc7 s) → d 3#5 = 0 → Dlt (RW [⟨3#5, 32, 224, false⟩] s) s.mem (runI iCasc7 s).mem → Q (runI iCasc7 s)) :
    chain Q iCasc7 s := by
  exact chain_fast [3#5] [⟨3#5, 32, 224, false⟩] iCasc7 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel)
      (block_dlt [3#5] [⟨3#5, 32, 224, false⟩] iCasc7 s hal
        (List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩) (by decide +kernel)))

namespace Casc7Seg

theorem out_x10 (s : State) : (runI iCasc7 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iCasc7 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iCasc7 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iCasc7 s (by decide +kernel)

theorem out_x2 (s : State) : (runI iCasc7 s).regs.regs 2#5 =
    (s.regs.regs 2#5) :=
  runI_regs _ iCasc7 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iCasc7 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iCasc7 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iCasc7 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iCasc7 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iCasc7 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iCasc7 s (by decide +kernel)

end Casc7Seg

def wStage1 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 1019282441#32, 1324998929#32, 1846035739#32, 1846036242#32, 251716624#32, 774381435#32, 3456202025#32, 250798962#32, 251257107#32]

def iStage1 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) :: []

theorem sStage1 : Slice 52424 wStage1 :=
  slice_sub sAll 1018 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dStage1 : wStage1.map decode = iStage1.map some := by decide +kernel

theorem gStage1 : ∀ i ∈ iStage1, Good i := by
  unfold iStage1
  exact
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainStage1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage1 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] s) s.mem (runI iStage1 s).mem → Q (runI iStage1 s)) :
    chain Q iStage1 s := by
  exact chain_fast [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage1 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage1 s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace Stage1Seg

theorem out_x10 (s : State) : (runI iStage1 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iStage1 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iStage1 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iStage1 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iStage1 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iStage1 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iStage1 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iStage1 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iStage1 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iStage1 s (by decide +kernel)

def sym : T.SSt := (T.run (iStage1.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iStage1.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iStage1.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iStage1.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iStage1 s) (runI (iStage1.filter fun i => !isVec i) s) :=
  runI_filter iStage1 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iStage1 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iStage1 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end Stage1Seg

def wStage2 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 251126042#32, 1846035739#32, 1324867868#32, 1019282441#32, 1849302643#32, 774381435#32, 251192187#32, 3456267561#32, 251716624#32, 1849368146#32, 1849433649#32]

def iStage2 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

theorem sStage2 : Slice 52472 wStage2 :=
  slice_sub sAll 1030 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dStage2 : wStage2.map decode = iStage2.map some := by decide +kernel

theorem gStage2 : ∀ i ∈ iStage2, Good i := by
  unfold iStage2
  exact
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainStage2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage2 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] s) s.mem (runI iStage2 s).mem → Q (runI iStage2 s)) :
    chain Q iStage2 s := by
  exact chain_fast [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage2 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage2 s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace Stage2Seg

theorem out_x10 (s : State) : (runI iStage2 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iStage2 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iStage2 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iStage2 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iStage2 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iStage2 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iStage2 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iStage2 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iStage2 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iStage2 s (by decide +kernel)

def sym : T.SSt := (T.run (iStage2.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iStage2.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iStage2.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iStage2.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iStage2 s) (runI (iStage2.filter fun i => !isVec i) s) :=
  runI_filter iStage2 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iStage2 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iStage2 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end Stage2Seg

def wStage3 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1848646920#32, 1846035739#32, 1324802332#32, 1849433649#32, 774381435#32, 1847068539#32, 1019282441#32, 251060506#32, 1324737403#32, 251716624#32, 1849302643#32, 1849368146#32, 3456333097#32]

def iStage3 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x09#5) :: []

theorem sStage3 : Slice 52528 wStage3 :=
  slice_sub sAll 1044 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dStage3 : wStage3.map decode = iStage3.map some := by decide +kernel

theorem gStage3 : ∀ i ∈ iStage3, Good i := by
  unfold iStage3
  exact
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainStage3 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage3 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] s) s.mem (runI iStage3 s).mem → Q (runI iStage3 s)) :
    chain Q iStage3 s := by
  exact chain_fast [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage3 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage3 s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace Stage3Seg

theorem out_x10 (s : State) : (runI iStage3 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iStage3 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iStage3 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iStage3 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iStage3 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iStage3 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iStage3 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iStage3 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iStage3 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iStage3 s (by decide +kernel)

def sym : T.SSt := (T.run (iStage3.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iStage3.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iStage3.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iStage3.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iStage3 s) (runI (iStage3.filter fun i => !isVec i) s) :=
  runI_filter iStage3 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iStage3 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iStage3 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end Stage3Seg

def wStage4 : List (BitVec 32) := [1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 1324671260#32, 3456398633#32, 250929434#32, 774381435#32, 1849302643#32, 250995579#32, 251716624#32, 1849368146#32, 1849433649#32]

def iStage4 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

theorem sStage4 : Slice 52588 wStage4 :=
  slice_sub sAll 1059 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dStage4 : wStage4.map decode = iStage4.map some := by decide +kernel

theorem gStage4 : ∀ i ∈ iStage4, Good i := by
  unfold iStage4
  exact
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainStage4 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage4 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] s) s.mem (runI iStage4 s).mem → Q (runI iStage4 s)) :
    chain Q iStage4 s := by
  exact chain_fast [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage4 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage4 s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace Stage4Seg

theorem out_x10 (s : State) : (runI iStage4 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iStage4 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iStage4 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iStage4 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iStage4 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iStage4 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iStage4 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iStage4 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iStage4 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iStage4 s (by decide +kernel)

def sym : T.SSt := (T.run (iStage4.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iStage4.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iStage4.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iStage4.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iStage4 s) (runI (iStage4.filter fun i => !isVec i) s) :=
  runI_filter iStage4 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iStage4 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iStage4 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end Stage4Seg

def wStage5 : List (BitVec 32) := [1285517385#32, 1036000377#32, 1847149369#32, 1310722344#32, 1848646920#32, 1846035739#32, 1324998940#32, 1849433649#32, 774381435#32, 1035999352#32, 1847068539#32, 1019282441#32, 1324934011#32, 251257114#32, 3456464169#32, 251716624#32, 1849368146#32, 1849302643#32]

def iStage5 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: []

theorem sStage5 : Slice 52644 wStage5 :=
  slice_sub sAll 1073 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dStage5 : wStage5.map decode = iStage5.map some := by decide +kernel

theorem gStage5 : ∀ i ∈ iStage5, Good i := by
  unfold iStage5
  exact
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainStage5 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage5 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] s) s.mem (runI iStage5 s).mem → Q (runI iStage5 s)) :
    chain Q iStage5 s := by
  exact chain_fast [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage5 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage5 s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace Stage5Seg

theorem out_x10 (s : State) : (runI iStage5 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iStage5 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iStage5 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iStage5 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iStage5 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iStage5 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iStage5 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iStage5 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iStage5 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iStage5 s (by decide +kernel)

def sym : T.SSt := (T.run (iStage5.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iStage5.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iStage5.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iStage5.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iStage5 s) (runI (iStage5.filter fun i => !isVec i) s) :=
  runI_filter iStage5 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iStage5 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iStage5 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end Stage5Seg

def wStage6 : List (BitVec 32) := [1035998327#32, 1847018231#32, 1285517385#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 251716624#32, 1324867868#32, 3456529705#32, 774381435#32, 1849433649#32, 251192187#32, 251126042#32, 1849368146#32, 1849302643#32]

def iStage6 : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: []

theorem sStage6 : Slice 52716 wStage6 :=
  slice_sub sAll 1091 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dStage6 : wStage6.map decode = iStage6.map some := by decide +kernel

theorem gStage6 : ∀ i ∈ iStage6, Good i := by
  unfold iStage6
  exact
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainStage6 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage6 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] s) s.mem (runI iStage6 s).mem → Q (runI iStage6 s)) :
    chain Q iStage6 s := by
  exact chain_fast [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage6 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage6 s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace Stage6Seg

theorem out_x10 (s : State) : (runI iStage6 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iStage6 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iStage6 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iStage6 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iStage6 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iStage6 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iStage6 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iStage6 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iStage6 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iStage6 s (by decide +kernel)

def sym : T.SSt := (T.run (iStage6.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iStage6.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iStage6.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iStage6.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iStage6 s) (runI (iStage6.filter fun i => !isVec i) s) :=
  runI_filter iStage6 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iStage6 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iStage6 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end Stage6Seg

def wStage7 : List (BitVec 32) := [1285517385#32, 1035997302#32, 1846952662#32, 1310722344#32, 1019282441#32, 1848646920#32, 251716624#32, 1846035739#32, 1324802332#32, 3456595241#32, 1849433649#32, 251060506#32, 774381435#32, 1035996277#32, 1849302643#32, 1847068539#32, 1324737403#32, 1849368146#32]

def iStage7 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

theorem sStage7 : Slice 52780 wStage7 :=
  slice_sub sAll 1107 _ (by decide) (by decide +kernel) (by decide +kernel)

theorem dStage7 : wStage7.map decode = iStage7.map some := by decide +kernel

theorem gStage7 : ∀ i ∈ iStage7, Good i := by
  unfold iStage7
  exact
    good_cons (good_multi _ _ _ _ _ _ _ _) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_ldr _ _ _) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
    good_nil

theorem chainStage7 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage7 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] s) s.mem (runI iStage7 s).mem → Q (runI iStage7 s)) :
    chain Q iStage7 s := by
  exact chain_fast [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage7 s _ hal
    (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩)
    (by decide +kernel) (fun r => h _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (block_dlt [0#5, 2#5, 3#5] [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] iStage7 s hal
        (List.forall_mem_cons.mpr ⟨rg_rd hI, List.forall_mem_cons.mpr ⟨rg_wr hO, List.forall_mem_cons.mpr ⟨rg_rdt hH, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)))

namespace Stage7Seg

theorem out_x10 (s : State) : (runI iStage7 s).regs.regs 10#5 =
    (s.regs.regs 10#5) :=
  runI_regs _ iStage7 s (by decide +kernel)

theorem out_x16 (s : State) : (runI iStage7 s).regs.regs 16#5 =
    (s.regs.regs 16#5) :=
  runI_regs _ iStage7 s (by decide +kernel)

theorem out_x3 (s : State) : (runI iStage7 s).regs.regs 3#5 =
    (s.regs.regs 3#5) :=
  runI_regs _ iStage7 s (by decide +kernel)

theorem out_x30 (s : State) : (runI iStage7 s).regs.regs 30#5 =
    (s.regs.regs 30#5) :=
  runI_regs _ iStage7 s (by decide +kernel)

theorem out_x8 (s : State) : (runI iStage7 s).regs.regs 8#5 =
    (s.regs.regs 8#5) :=
  runI_regs _ iStage7 s (by decide +kernel)

def sym : T.SSt := (T.run (iStage7.filter fun i => !isVec i) T.init).getD T.init

theorem sym_ok : (T.run (iStage7.filter fun i => !isVec i) T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI (iStage7.filter fun i => !isVec i) s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run (iStage7.filter fun i => !isVec i) T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem proj (s : State) : QEq (runI iStage7 s) (runI (iStage7.filter fun i => !isVec i) s) :=
  runI_filter iStage7 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x0 (s : State) : (runI iStage7 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(proj s).regs, (agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)

theorem out_x2 (s : State) : (runI iStage7 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(proj s).regs, (agree s).x, sym_x2]; simp only [T.A.den]

end Stage7Seg

end AesGcmCtKenc
end

section
/-! # The two-run walk of `unroll8_eor3_aes_gcm_enc_256_kernel`

Two runs from entry states with the same registers go through the same blocks: every address the
kernel uses and every condition it branches on is a function of the registers. `Perms` is what each
run's own memory must permit. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtLock

/-- The public data of a call: pointers, the number of blocks, the lowered stack pointer, the
return address, and the two entry memories. -/
structure G where
  inp : BitVec 64
  out : BitVec 64
  xi : BitVec 64
  iv : BitVec 64
  key : BitVec 64
  b : BitVec 64
  N : Nat
  lr : BitVec 64
  m1 : Memory
  m2 : Memory
  r1 : BitVec 5 → BitVec 64
  r2 : BitVec 5 → BitVec 64

/-- What a memory must permit. -/
structure Perms (g : G) (m : Memory) : Prop where
  inR : Rd m g.inp (16 * g.N)
  outR : Rd m g.out (16 * g.N)
  outW : Wr m g.out (16 * g.N)
  keyR : Rd m g.key 240
  tabR : RdT m g.xi
  xiR : Rd m g.xi 16
  xiW : Wr m g.xi 16
  ivR : Rd m g.iv 16
  ivW : Wr m g.iv 16
  stkR : Rd m g.b 80
  stkW : Wr m g.b 80

structure GOk (g : G) : Prop where
  p1 : Perms g g.m1
  p2 : Perms g g.m2
  len : 16 * g.N ≤ 2 ^ 36
  signed : g.inp.toInt + 16 * g.N ≤ 2 ^ 63
  al : g.b &&& 0b1111#64 = 0#64

theorem rd_mono {m m' : Memory} (h : Mono m m') {a b : BitVec 64} {n k len : Nat} (r : Rd m a n)
    (e : b = a + BitVec.ofNat 64 k) (hk : k + len ≤ n) : Rd m' b len := by
  intro j l hl
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (h _ _).1 (r (k + j) l (by omega))

theorem wr_mono {m m' : Memory} (h : Mono m m') {a b : BitVec 64} {n k len : Nat} (r : Wr m a n)
    (e : b = a + BitVec.ofNat 64 k) (hk : k + len ≤ n) : Wr m' b len := by
  intro j l hl
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (h _ _).2 (r (k + j) l (by omega))

theorem rdt_mono {m m' : Memory} (h : Mono m m') {a b : BitVec 64} (r : RdT m a) (e : b = a) :
    RdT m' b := by
  intro k len h1 h2
  rw [e]; exact (h _ _).1 (r k len h1 h2)

theorem z64 (a : BitVec 64) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm

/-- The bytes the kernel may write. -/
def W (g : G) (a : BitVec 64) : Prop :=
  InR g.out (16 * g.N) a ∨ InR g.xi 16 a ∨ InR g.iv 16 a ∨ InR g.b 80 a

/-- `x19`–`x29` hold their entry values. -/
def Kp (r0 : BitVec 5 → BitVec 64) (s : State) : Prop :=
  ∀ n : BitVec 5, 19 ≤ n.toNat → n.toNat < 30 → s.regs.regs n = r0 n

def keptOk (is : List Instr) : Bool :=
  (List.range 11).all fun k => is.all fun i => !writesReg i (BitVec.ofNat 5 (19 + k))

theorem kp_run {r0 : BitVec 5 → BitVec 64} {s : State} {is : List Instr} (h : keptOk is = true)
    (k : Kp r0 s) : Kp r0 (runI is s) := fun n h1 h2 => by
  have := List.all_eq_true.mp h (n.toNat - 19) (List.mem_range.mpr (by omega))
  rw [show 19 + (n.toNat - 19) = n.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [runI_regs n is s this]; exact k n h1 h2

/-- The registers public at every block boundary from the head on. -/
def K : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 8#5, 9#5, 10#5, 15#5, 16#5, 30#5]

/-- A pair of states at function offset `F - 48352`, with the registers `Pu` public. -/
structure At (pl : Placement) (ex : String → Option (State → State)) (g : G)
    (Pu : List (BitVec 5)) (F : Nat) (s₁ s₂ : State) : Prop where
  ag : Ag Pu false s₁ s₂
  pc : s₁.pc = pl.base + BitVec.ofNat 64 F
  pc2 : s₂.pc = pl.base + BitVec.ofNat 64 F
  r1 : s₁.status = .Running
  r2 : s₂.status = .Running
  c1 : (P pl ex).CodeLoaded s₁.mem
  c2 : (P pl ex).CodeLoaded s₂.mem
  m1 : Mono g.m1 s₁.mem
  m2 : Mono g.m2 s₂.mem
  d1 : Dlt (W g) g.m1 s₁.mem
  d2 : Dlt (W g) g.m2 s₂.mem
  k1 : Kp g.r1 s₁
  k2 : Kp g.r2 s₂

/-- A write range of a block that lies in what the kernel may write. -/
def RgW (g : G) (s : State) (r : Rg) : Prop :=
  r.wr = true → ∀ a, InR (s.regs.regs r.base + BitVec.ofNat 64 r.lo) (r.hi - r.lo) a → W g a

theorem rw_w {g : G} {s : State} {R : List Rg} (h : ∀ r ∈ R, RgW g s r) (a : BitVec 64)
    (x : RW R s a) : W g a := by
  obtain ⟨r, hr, hw, hin⟩ := x
  exact h r hr hw a hin

theorem rw_none {g : G} {s : State} {R : List Rg} (h : (R.all fun r => !r.wr) = true)
    (a : BitVec 64) (x : RW R s a) : W g a := by
  obtain ⟨r, hr, hw, -⟩ := x
  have := List.all_eq_true.mp h r hr
  rw [hw] at this; cases this

theorem rgw_rd {g : G} {s : State} {r : Rg} (h : r.wr = false) : RgW g s r := fun w => by
  rw [h] at w; cases w

theorem rgw_out {g : G} {s : State} {b : BitVec 5} {n o : Nat}
    (hb : s.regs.regs b = g.out + BitVec.ofNat 64 o) (h : o + n ≤ 16 * g.N) :
    RgW g s ⟨b, 0, n, true⟩ := fun _ a x => by
  refine Or.inl (inR_sub (k := o) (n := n) ?_ h)
  have x' : InR (s.regs.regs b + BitVec.ofNat 64 0) (n - 0) a := x
  rwa [hb, Nat.sub_zero, show g.out + BitVec.ofNat 64 o + BitVec.ofNat 64 0 =
    g.out + BitVec.ofNat 64 o from BitVec.add_zero _] at x'

theorem rgw_xi {g : G} {s : State} {b : BitVec 5} (hb : s.regs.regs b = g.xi) :
    RgW g s ⟨b, 0, 16, true⟩ := fun _ a x => by
  have x' : InR (s.regs.regs b + BitVec.ofNat 64 0) (16 - 0) a := x
  rw [hb, show g.xi + BitVec.ofNat 64 0 = g.xi from BitVec.add_zero _] at x'
  exact Or.inr (Or.inl x')

theorem rgw_iv {g : G} {s : State} {b : BitVec 5} (hb : s.regs.regs b = g.iv) :
    RgW g s ⟨b, 0, 16, true⟩ := fun _ a x => by
  have x' : InR (s.regs.regs b + BitVec.ofNat 64 0) (16 - 0) a := x
  rw [hb, show g.iv + BitVec.ofNat 64 0 = g.iv from BitVec.add_zero _] at x'
  exact Or.inr (Or.inr (Or.inl x'))

/-- The registers the code keeps from the head on. -/
structure Base (g : G) (s : State) : Prop where
  sp : s.sp = g.b
  x3 : s.regs.regs 3#5 = g.xi
  x8 : s.regs.regs 8#5 = g.key
  x10 : s.regs.regs 10#5 = g.b + 64#64
  x16 : s.regs.regs 16#5 = g.iv
  x30 : s.regs.regs 30#5 = g.lr

theorem aligned {g : G} (O : GOk g) {s : State} (h : s.sp = g.b) : s.spAligned = true := by
  unfold State.spAligned; rw [h, O.al]; rfl

theorem peq_x {P : List (BitVec 5)} {fl : Bool} {s₁ s₂ : State} (h : Ag P fl s₁ s₂)
    (r : BitVec 5) (hr : r ∈ P) : s₂.regs.regs r = s₁.regs.regs r := (h.regs r hr).symm

theorem ag_refl (P : List (BitVec 5)) (s : State) : Ag P false s s :=
  ⟨rfl, fun _ _ => rfl, fun h => nomatch h⟩

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : G}
  {stop₁ stop₂ : State → Prop} {ar : String → Nat}

abbrev OE (pl : Placement) (ex : String → Option (State → State)) (ar : String → Nat)
    (stop₁ stop₂ : State → Prop) (s₁ s₂ : State) : Prop :=
  ObsEquiv (P pl ex) ar stop₁ stop₂ s₁ s₂

/-- The block rule for runs that agree on public registers. -/
theorem oe_chain2 {p : Program} (hc : StopCompat stop₁ stop₂) {Q₁ Q₂ : State → Prop} :
    ∀ (is : List Instr) (P P' : List (BitVec 5)) (fl fl' : Bool) (s₁ s₂ : State),
      (∀ i ∈ is, Good i) → checkRun P fl is = some (P', fl') → Ag P fl s₁ s₂ → s₁.pc = s₂.pc →
      s₁.status = .Running → s₂.status = .Running →
      p.CodeLoaded s₁.mem → p.CodeLoaded s₂.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s₁.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain Q₁ is s₁ → chain Q₂ is s₂ →
      (∀ t₁ t₂ : State, Q₁ t₁ → Q₂ t₂ → Ag P' fl' t₁ t₂ → t₁.pc = t₂.pc → t₁.status = .Running →
        t₂.status = .Running → p.CodeLoaded t₁.mem → p.CodeLoaded t₂.mem →
        t₁.pc = s₁.pc + BitVec.ofNat 64 (4 * is.length) →
        ObsEquiv p ar stop₁ stop₂ t₁ t₂) →
      ObsEquiv p ar stop₁ stop₂ s₁ s₂
  | [], P, P', fl, fl', s₁, s₂, _, hck, h, hpc, r1, r2, c1, c2, _, q1, q2, k => by
    cases hck
    exact k s₁ s₂ q1 q2 h hpc r1 r2 c1 c2 (by simp)
  | i :: is, P, P', fl, fl', s₁, s₂, hg, hck, h, hpc, r1, r2, c1, c2, hf, q1, q2, k => by
    unfold checkRun at hck
    split at hck
    case h_2 => cases hck
    case h_1 Pm flm hs =>
    obtain ⟨ok1, q1⟩ := q1
    obtain ⟨ok2, q2⟩ := q2
    obtain ⟨he1, hst1, hpc1⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s₁ ok1
    obtain ⟨he2, hst2, hpc2⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s₂ ok2
    have f1 : p.fetchMem s₁.mem s₁.pc = some i := by
      have := hf s₁.mem 0 (by simp) c1
      simpa using this
    have f2 : p.fetchMem s₂.mem s₂.pc = some i := by
      have := hf s₂.mem 0 (by simp) c2
      rw [← hpc]; simpa using this
    have hstep1 : Step p s₁ (eff i s₁) := he1 ▸ Step.exec r1 f1
    have hstep2 : Step p s₂ (eff i s₂) := he2 ▸ Step.exec r2 f2
    have c1' : p.CodeLoaded (eff i s₁).mem :=
      codeLoaded_steps (Steps.step hstep1 (Steps.refl _)) c1
    have c2' : p.CodeLoaded (eff i s₂).mem :=
      codeLoaded_steps (Steps.step hstep2 (Steps.refl _)) c2
    obtain ⟨lk, h'⟩ := ag_step i hs h
    refine oe_exec hc hpc h.sp r1 r2 f1 f2 lk ?_
    show ObsEquiv p ar stop₁ stop₂ (execInstWithSvc (evalSvc p.svc) i s₁)
      (execInstWithSvc (evalSvc p.svc) i s₂)
    rw [he1, he2]
    refine oe_chain2 hc is Pm P' flm fl' (eff i s₁) (eff i s₂)
      (fun j hj => hg j (List.mem_cons_of_mem _ hj)) hck h' (by rw [hpc1, hpc2, hpc])
      (by rw [hst1]; exact r1) (by rw [hst2]; exact r2) c1' c2' (fun m n hn hm => ?_) q1 q2
      (fun t₁ t₂ a b c d e f g' h'' hpc' => k t₁ t₂ a b c d e f g' h'' (by
        rw [hpc', hpc1, BitVec.add_assoc, List.length_cons,
          show 4 * (is.length + 1) = 4 + 4 * is.length by omega, BitVec.ofNat_add]))
    have := hf m (n + 1) (by simpa using hn) hm
    rw [hpc1, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ← BitVec.ofNat_add, show 4 + 4 * n = 4 * (n + 1) by omega]
    simpa using this

/-- A block passes the public-register check, ends with `K` public and keeps `x19`–`x29`. -/
def segOk (P : List (BitVec 5)) (is : List Instr) : Bool :=
  (match checkRun P false is with
    | some (P', _) => K.all fun n => decide (n ∈ P')
    | none => false) && keptOk is

/-- It also ends with the flags public. -/
def endF (P : List (BitVec 5)) (is : List Instr) : Bool :=
  match checkRun P false is with
  | some (_, f) => f
  | none => false

/-- The block at offset `F`, in both runs. -/
theorem oe_seg (hc : StopCompat stop₁ stop₂)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {W' : List (BitVec 32)}
    (S : Slice F W') {is : List Instr} (hd : W'.map decode = is.map some) (hg : ∀ i ∈ is, Good i)
    (hF : F % 4 = 0) (hlen : F + 4 * W'.length ≤ 67272)
    (hrel : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W'.length ≤ r.off)) = true)
    {Pu : List (BitVec 5)} (hpub : segOk Pu is = true) {n : Nat} (hn : F + 4 * is.length = n)
    {s₁ s₂ : State} (A : At pl ex g Pu F s₁ s₂)
    (h1 : chain (fun t => t = runI is s₁ ∧ Mono s₁.mem t.mem ∧ t.sp = s₁.sp ∧
      Dlt (W g) s₁.mem t.mem) is s₁)
    (h2 : chain (fun t => t = runI is s₂ ∧ Mono s₂.mem t.mem ∧ t.sp = s₂.sp ∧
      Dlt (W g) s₂.mem t.mem) is s₂)
    (k : At pl ex g K n (runI is s₁) (runI is s₂) → (runI is s₁).sp = s₁.sp →
      (endF Pu is = true → (runI is s₁).pstate = (runI is s₂).pstate) →
      OE pl ex ar stop₁ stop₂ (runI is s₁) (runI is s₂)) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  unfold segOk at hpub
  rw [Bool.and_eq_true] at hpub
  obtain ⟨hk, hkp⟩ := hpub
  unfold endF at k
  cases e : checkRun Pu false is with
  | none => rw [e] at hk; cases hk
  | some x =>
    obtain ⟨P', f⟩ := x
    rw [e] at hk k
    refine oe_chain2 hc is Pu P' false f s₁ s₂ hg e A.ag (A.pc.trans A.pc2.symm) A.r1 A.r2 A.c1
      A.c2 (fun m j h hm => by
        rw [A.pc]; exact fetch_block hP S hd hF hlen hrel m j h hm) h1 h2
      (fun t₁ t₂ q1 q2 q hpc r1 r2 c1 c2 hpc' => ?_)
    obtain ⟨e1, m1, s1, d1⟩ := q1
    obtain ⟨e2, m2, -, d2⟩ := q2
    rw [e1] at m1 s1 d1 q r1 c1 hpc hpc' ⊢
    rw [e2] at m2 d2 q r2 c2 hpc ⊢
    have e' : (runI is s₁).pc = pl.base + BitVec.ofNat 64 n := by
      rw [hpc', A.pc, BitVec.add_assoc, ← BitVec.ofNat_add, hn]
    exact k ⟨ag_weaken q (fun m hm => of_decide_eq_true (List.all_eq_true.mp hk m hm))
        (fun h => nomatch h), e', hpc ▸ e', r1, r2, c1, c2, A.m1.trans m1, A.m2.trans m2,
      A.d1.trans d1, A.d2.trans d2, kp_run hkp A.k1, kp_run hkp A.k2⟩ s1 q.flags

/-- One instruction, fetched from the text at offset `F`, with a given effect. -/
theorem oe_one (hc : StopCompat stop₁ stop₂)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {w : BitVec 32}
    (S : Slice F [w]) {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0)
    (hlen : F + 4 ≤ 67272)
    (hrel : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true)
    {Pu : List (BitVec 5)} {s₁ s₂ t₁ t₂ : State} (A : At pl ex g Pu F s₁ s₂) (hl : leakedValues i s₁ = leakedValues i s₂)
    (e1 : execInstWithSvc (evalSvc (P pl ex).svc) i s₁ = t₁)
    (e2 : execInstWithSvc (evalSvc (P pl ex).svc) i s₂ = t₂)
    (k : (P pl ex).CodeLoaded t₁.mem → (P pl ex).CodeLoaded t₂.mem →
      OE pl ex ar stop₁ stop₂ t₁ t₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have f1 : (P pl ex).fetchMem s₁.mem s₁.pc = some i := by
    rw [A.pc]; exact fetch1 hP S hd hF hlen hrel A.c1
  have f2 : (P pl ex).fetchMem s₂.mem s₂.pc = some i := by
    rw [A.pc2]; exact fetch1 hP S hd hF hlen hrel A.c2
  have st1 : Step (P pl ex) s₁ t₁ := e1 ▸ Step.exec A.r1 f1
  have st2 : Step (P pl ex) s₂ t₂ := e2 ▸ Step.exec A.r2 f2
  refine oe_exec hc (A.pc.trans A.pc2.symm) A.ag.sp A.r1 A.r2 f1 f2 hl ?_
  show ObsEquiv _ _ _ _ (execInstWithSvc (evalSvc (P pl ex).svc) i s₁)
    (execInstWithSvc (evalSvc (P pl ex).svc) i s₂)
  rw [e1, e2]
  exact k (codeLoaded_steps (Steps.step st1 (Steps.refl _)) A.c1)
    (codeLoaded_steps (Steps.step st2 (Steps.refl _)) A.c2)

theorem at_pc2 {Pu : List (BitVec 5)} {F : Nat} {s₁ s₂ : State} (A : At pl ex g Pu F s₁ s₂)
    (n : Nat)
    (c1 : (P pl ex).CodeLoaded ({ s₁ with pc := pl.base + BitVec.ofNat 64 n } : State).mem)
    (c2 : (P pl ex).CodeLoaded ({ s₂ with pc := pl.base + BitVec.ofNat 64 n } : State).mem) :
    At pl ex g Pu n { s₁ with pc := pl.base + BitVec.ofNat 64 n }
      { s₂ with pc := pl.base + BitVec.ofNat 64 n } :=
  ⟨⟨A.ag.sp, A.ag.regs, A.ag.flags⟩, rfl, rfl, A.r1, A.r2, c1, c2, A.m1, A.m2, A.d1, A.d2, A.k1,
    A.k2⟩

/-- A conditional branch at offset `F` to `F + off`. -/
theorem oe_bc (hc : StopCompat stop₁ stop₂)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {F T E : Nat} {w : BitVec 32}
    (S : Slice F [w]) {c : CondCode} {off : BitVec 64} (hd : decode w = some (.bCond c off))
    (hF : F % 4 = 0) (hlen : F + 4 ≤ 67272)
    (hrel : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true)
    (hT : BitVec.ofNat 64 F + off = BitVec.ofNat 64 T) (hE : F + 4 = E)
    {Pu : List (BitVec 5)} {s₁ s₂ : State} (A : At pl ex g Pu F s₁ s₂)
    (fl : s₁.pstate = s₂.pstate)
    (k : ∀ n, n = (if ConditionHolds c s₁.pstate then T else E) →
      At pl ex g Pu n { s₁ with pc := pl.base + BitVec.ofNat 64 n }
        { s₂ with pc := pl.base + BitVec.ofNat 64 n } →
      OE pl ex ar stop₁ stop₂ { s₁ with pc := pl.base + BitVec.ofNat 64 n }
        { s₂ with pc := pl.base + BitVec.ofNat 64 n }) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have key : ∀ s : State, s.pc = pl.base + BitVec.ofNat 64 F → s.pstate = s₁.pstate →
      execInstWithSvc (evalSvc (P pl ex).svc) (.bCond c off) s =
        { s with pc := pl.base + BitVec.ofNat 64
                  (if ConditionHolds c s₁.pstate then T else E) } := by
    intro s hpc hps
    by_cases h : ConditionHolds c s₁.pstate
    · have h' : ConditionHolds c s.pstate := by rw [hps]; exact h
      simp only [execInstWithSvc, h', h, if_true]
      show s.setPC (s.pc + off) = _
      rw [hpc, BitVec.add_assoc, hT]; rfl
    · have h' : ¬ ConditionHolds c s.pstate := by rw [hps]; exact h
      simp only [execInstWithSvc, h', h, if_false, Bool.false_eq_true]
      show s.advancePC = _
      unfold State.advancePC
      rw [hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, hE]
  refine oe_one hc hP S hd hF hlen hrel A rfl (key s₁ A.pc rfl) (key s₂ A.pc2 fl.symm)
    (fun c1 c2 => k _ rfl (at_pc2 A _ c1 c2))

end
end AesGcmCtKenc
end

section
/-! # The end of the kernel: the last block, the eight tail stages and the return -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtLock

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : G}
  {stop₁ stop₂ : State → Prop} {ar : String → Nat}

/-- A run back in the caller. -/
structure Out (pl : Placement) (ex : String → Option (State → State)) (g : G)
    (r0 : BitVec 5 → BitVec 64) (m0 : Memory) (f : State) : Prop where
  run : f.status = .Running
  pc : f.pc = g.lr
  sp : f.sp = g.b + 80#64
  code : (P pl ex).CodeLoaded f.mem
  kept : Kp r0 f
  dlt : Dlt (W g) m0 f.mem

/-- The goal at the return: both runs are back in the caller. -/
def Done (pl : Placement) (ex : String → Option (State → State)) (ar : String → Nat) (g : G)
    (stop₁ stop₂ : State → Prop) : Prop :=
  ∀ f₁ f₂ : State, Out pl ex g g.r1 g.m1 f₁ → Out pl ex g g.r2 g.m2 f₂ →
    OE pl ex ar stop₁ stop₂ f₁ f₂

/-- One `ldp` of the epilogue from a state with the entry's `sp` and memory. -/
theorem ldpD_off {s t : State} (hal : s.spAligned = true) (hr : Rd s.mem s.sp 80)
    (a c : BitVec 5) (k : Nat) (hk : k + 16 ≤ 80) (o : BitVec 64) (ho : o = BitVec.ofNat 64 k)
    (h1 : t.sp = s.sp) (h2 : t.mem = s.mem) :
    Ok (.ldpSimd .D64 a c (.Offset .sp o)) t ∧
      (eff (.ldpSimd .D64 a c (.Offset .sp o)) t).sp = s.sp ∧
      (eff (.ldpSimd .D64 a c (.Offset .sp o)) t).mem = s.mem ∧
      (eff (.ldpSimd .D64 a c (.Offset .sp o)) t).regs = t.regs := by
  refine ⟨⟨?_, ?_, ?_⟩, h1, h2, rfl⟩
  · show t.spAligned = true
    unfold State.spAligned at hal ⊢; rw [h1]; exact hal
  · show t.mem.canRead (t.sp + o) 8 = true
    rw [h1, h2, ho]; exact hr k 8 (by omega)
  · show t.mem.canRead (t.sp + o + 8#64) 8 = true
    rw [h1, h2, ho, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add]
    exact hr (k + 8) 8 (by omega)

theorem ldpD_post {s t : State} (hal : s.spAligned = true) (hr : Rd s.mem s.sp 80)
    (a c : BitVec 5) (o : BitVec 64) (h1 : t.sp = s.sp) (h2 : t.mem = s.mem) :
    Ok (.ldpSimd .D64 a c (.PostIndex .sp o)) t ∧
      (eff (.ldpSimd .D64 a c (.PostIndex .sp o)) t).sp = s.sp + o ∧
      (eff (.ldpSimd .D64 a c (.PostIndex .sp o)) t).mem = s.mem ∧
      (eff (.ldpSimd .D64 a c (.PostIndex .sp o)) t).regs = t.regs := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, h2, rfl⟩
  · show t.spAligned = true
    unfold State.spAligned at hal ⊢; rw [h1]; exact hal
  · show t.mem.canRead t.sp 8 = true
    rw [h1, h2]; simpa using hr 0 8 (by omega)
  · show t.mem.canRead (t.sp + 8#64) 8 = true
    rw [h1, h2]; exact hr 8 8 (by omega)
  · show t.sp + o = s.sp + o
    rw [h1]

theorem chainEpi (s : State) (hal : s.spAligned = true) (hr : Rd s.mem s.sp 80) :
    chain (fun t => (t = runI iEpi s ∧ t.mem = s.mem) ∧ t.sp = s.sp + 80#64 ∧
      t.regs = s.regs) iEpi s := by
  have R : ∀ t : State, runI iEpi s = t → t = runI iEpi s := fun t h => h.symm
  unfold iEpi at R ⊢
  simp only [runI, List.foldl_cons, List.foldl_nil] at R ⊢
  obtain ⟨o1, p1, m1, r1⟩ := ldpD_off (t := s) hal hr 0x0a#5 0x0b#5 16 (by omega) _ rfl rfl rfl
  refine ⟨o1, ?_⟩
  generalize eff (.ldpSimd .D64 0x0a#5 0x0b#5 (.Offset .sp 0x0000000000000010#64)) s = t1
    at p1 m1 r1 R ⊢
  obtain ⟨o2, p2, m2, r2⟩ := ldpD_off (t := t1) hal hr 0x0c#5 0x0d#5 32 (by omega) _ rfl p1 m1
  refine ⟨o2, ?_⟩
  generalize eff (.ldpSimd .D64 0x0c#5 0x0d#5 (.Offset .sp 0x0000000000000020#64)) t1 = t2
    at p2 m2 r2 R ⊢
  obtain ⟨o3, p3, m3, r3⟩ := ldpD_off (t := t2) hal hr 0x0e#5 0x0f#5 48 (by omega) _ rfl p2 m2
  refine ⟨o3, ?_⟩
  generalize eff (.ldpSimd .D64 0x0e#5 0x0f#5 (.Offset .sp 0x0000000000000030#64)) t2 = t3
    at p3 m3 r3 R ⊢
  obtain ⟨o4, p4, m4, r4⟩ := ldpD_post (t := t3) hal hr 0x08#5 0x09#5 0x0000000000000050#64 p3 m3
  refine ⟨o4, ?_⟩
  generalize eff (.ldpSimd .D64 0x08#5 0x09#5 (.PostIndex .sp 0x0000000000000050#64)) t3 = t4
    at p4 m4 r4 R ⊢
  refine ⟨⟨R t4 rfl, m4⟩, p4, ?_⟩
  rw [r4, r3, r2, r1]

theorem at_epi (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {s₁ s₂ : State}
    (A : At pl ex g K 53020 s₁ s₂) (hsp : s₁.sp = g.b) (h30 : s₁.regs.regs 30#5 = g.lr)
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have hsp2 : s₂.sp = g.b := A.ag.sp ▸ hsp
  have c1 := chainEpi s₁ (aligned O hsp) (rd_mono A.m1 O.p1.stkR (hsp.trans (z64 _)) (by omega))
  have c2 := chainEpi s₂ (aligned O hsp2) (rd_mono A.m2 O.p2.stkR (hsp2.trans (z64 _)) (by omega))
  refine oe_chain2 hc iEpi K ((checkRun K false iEpi).getD (K, false)).1 false
    ((checkRun K false iEpi).getD (K, false)).2 s₁ s₂ gEpi (by decide +kernel) A.ag
    (A.pc.trans A.pc2.symm) A.r1 A.r2 A.c1 A.c2
    (fun m j h hm => by
      rw [A.pc]
      exact fetch_block hP sEpi dEpi (by decide) (by decide) (by decide +kernel) m j h hm) c1 c2
    (fun t₁ t₂ q1 q2 q hpc r1 r2 cl1 cl2 hpc' => ?_)
  obtain ⟨⟨-, me1⟩, sp1, rg1⟩ := q1
  obtain ⟨⟨-, me2⟩, sp2, rg2⟩ := q2
  have hpc1 : t₁.pc = pl.base + BitVec.ofNat 64 53036 := by
    rw [hpc', A.pc, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 53020 + 4 * iEpi.length = 53036 by decide +kernel]
  have l1 : t₁.readReg64 (.gpr 30#5) = g.lr := by
    rw [← h30, ← rg1]; rfl
  have l2 : t₂.readReg64 (.gpr 30#5) = g.lr := by
    have : t₂.readReg64 (.gpr 30#5) = s₁.regs.regs 30#5 := by
      show t₂.regs.regs 30#5 = _
      rw [rg2]; exact peq_x A.ag _ (by decide)
    rw [this, h30]
  have f1 := fetch1 (ex := ex) hP sRet (i := .ret (.gpr 30#5)) (by decide +kernel) (by decide)
    (by decide) (by decide +kernel) cl1
  have f2 := fetch1 (ex := ex) hP sRet (i := .ret (.gpr 30#5)) (by decide +kernel) (by decide)
    (by decide) (by decide +kernel) cl2
  rw [← hpc1] at f1
  rw [← hpc1, hpc] at f2
  refine oe_exec hc hpc q.sp r1 r2 f1 f2 rfl ?_
  show ObsEquiv _ _ _ _ (execInstWithSvc (evalSvc (P pl ex).svc) (.ret (.gpr 30#5)) t₁)
    (execInstWithSvc (evalSvc (P pl ex).svc) (.ret (.gpr 30#5)) t₂)
  have e : ∀ t : State, execInstWithSvc (evalSvc (P pl ex).svc) (.ret (.gpr 30#5)) t =
      t.setPC (t.readReg64 (.gpr 30#5)) := fun t => by simp only [execInstWithSvc]
  rw [e, e]
  exact D _ _
    ⟨r1, l1, sp1.trans (by rw [hsp]), cl1,
      fun n a b => (show t₁.regs.regs n = _ by rw [rg1]; exact A.k1 n a b),
      show Dlt _ _ t₁.mem by rw [me1]; exact A.d1⟩
    ⟨r2, l2, sp2.trans (by rw [hsp2]), cl2,
      fun n a b => (show t₂.regs.regs n = _ by rw [rg2]; exact A.k2 n a b),
      show Dlt _ _ t₂.mem by rw [me2]; exact A.d2⟩

/-- The last block (`0xe7c`), then the return. `k` blocks have been written. -/
theorem at_fin (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {s₁ s₂ : State}
    (A : At pl ex g K 52852 s₁ s₂) (B : Base g s₁) (k : Nat) (hk : k < g.N)
    (h2 : s₁.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k))
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b →
      Ag K false s₁ s →
      chain (fun t => t = runI iFin s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iFin s := by
    intro s m Pm M hsp q
    refine chainFin s _ (aligned O hsp)
      (wr_mono M Pm.ivW ((peq_x q _ (by decide)).trans (B.x16.trans (z64 _))) (by omega))
      (rd_mono M Pm.outR ((peq_x q _ (by decide)).trans h2) (by omega))
      (wr_mono M Pm.outW ((peq_x q _ (by decide)).trans h2) (by omega))
      (rd_mono M Pm.stkR (show s.regs.regs 10#5 = g.b + BitVec.ofNat 64 64 from
        (peq_x q _ (by decide)).trans B.x10) (by omega))
      (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans B.x3))
      (wr_mono M Pm.xiW ((peq_x q _ (by decide)).trans (B.x3.trans (z64 _))) (by omega))
      (fun _ r _ _ _ _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_w
        (List.forall_mem_cons.mpr ⟨rgw_iv ((peq_x q _ (by decide)).trans B.x16),
          List.forall_mem_cons.mpr ⟨rgw_rd rfl, List.forall_mem_cons.mpr ⟨
            rgw_out ((peq_x q _ (by decide)).trans h2) (by omega),
            List.forall_mem_cons.mpr ⟨rgw_rd rfl, List.forall_mem_cons.mpr ⟨rgw_rd rfl,
              List.forall_mem_cons.mpr ⟨rgw_xi ((peq_x q _ (by decide)).trans B.x3),
                List.forall_mem_nil _⟩⟩⟩⟩⟩⟩))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sFin dFin gFin (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (n := 53020) (by decide +kernel) A
    (mk s₁ _ O.p1 A.m1 B.sp self) (mk s₂ _ O.p2 A.m2 (A.ag.sp ▸ B.sp) A.ag) (fun A' sp' fl' => ?_)
  refine at_epi hc O hP A' (sp'.trans B.sp) ?_ D
  rw [FinSeg.out_x30]; exact B.x30

/-- The state at a tail stage: block `k + 1` is next to be read, `k` blocks are written. -/
structure Stg (pl : Placement) (ex : String → Option (State → State)) (g : G) (F k : Nat)
    (s₁ s₂ : State) : Prop where
  A : At pl ex g K F s₁ s₂
  B : Base g s₁
  x0 : s₁.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k + 16)
  x2 : s₁.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)

/-- One stage: from `F` to `F'`. -/
theorem at_stage (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {F F' : Nat}
    {Ws : List (BitVec 32)} (S : Slice F Ws) {is : List Instr} (hd : Ws.map decode = is.map some)
    (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0) (hlen : F + 4 * Ws.length ≤ 67272)
    (hrel : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * Ws.length ≤ r.off)) = true)
    (hpub : segOk K is = true) (hn : F + 4 * is.length = F')
    (hch : ∀ (s : State) (Q : State → Prop), s.spAligned = true →
      Rd s.mem (baseVal s (some 0#5)) 16 → Wr s.mem (baseVal s (some 2#5)) 16 →
      RdT s.mem (baseVal s (some 3#5)) →
      (Mono s.mem (runI is s).mem → (runI is s).sp = s.sp →
        Dlt (RW [⟨0#5, 0, 16, false⟩, ⟨2#5, 0, 16, true⟩, ⟨3#5, 32, 224, false⟩] s) s.mem
          (runI is s).mem → Q (runI is s)) → chain Q is s)
    (h0 : ∀ s, (runI is s).regs.regs 0#5 = s.regs.regs 0#5 + 0x10#64)
    (h2 : ∀ s, (runI is s).regs.regs 2#5 = s.regs.regs 2#5 + 16#64)
    (h3 : ∀ s, (runI is s).regs.regs 3#5 = s.regs.regs 3#5)
    (h8 : ∀ s, (runI is s).regs.regs 8#5 = s.regs.regs 8#5)
    (h10 : ∀ s, (runI is s).regs.regs 10#5 = s.regs.regs 10#5)
    (h16 : ∀ s, (runI is s).regs.regs 16#5 = s.regs.regs 16#5)
    (h30 : ∀ s, (runI is s).regs.regs 30#5 = s.regs.regs 30#5)
    {k : Nat} (hk : k + 1 < g.N) {s₁ s₂ : State} (I : Stg pl ex g F k s₁ s₂)
    (cont : ∀ t₁ t₂, Stg pl ex g F' (k + 1) t₁ t₂ → OE pl ex ar stop₁ stop₂ t₁ t₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI is s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) is s := by
    intro s m Pm M hsp q
    exact hch s _ (aligned O hsp)
      (rd_mono M Pm.inR (show s.regs.regs 0#5 = _ from (peq_x q _ (by decide)).trans I.x0) (by omega))
      (wr_mono M Pm.outW (show s.regs.regs 2#5 = _ from (peq_x q _ (by decide)).trans I.x2) (by omega))
      (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
      (fun a b dl => ⟨rfl, a, b, dl.mono (rw_w
        (List.forall_mem_cons.mpr ⟨rgw_rd rfl, List.forall_mem_cons.mpr ⟨
          rgw_out (show s.regs.regs 2#5 = _ from (peq_x q _ (by decide)).trans I.x2) (by omega),
          List.forall_mem_cons.mpr ⟨rgw_rd rfl, List.forall_mem_nil _⟩⟩⟩))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP S hd hg hF hlen hrel hpub hn I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => cont _ _ ⟨A', ?_, ?_, ?_⟩)
  · exact ⟨sp'.trans I.B.sp, (h3 _).trans I.B.x3, (h8 _).trans I.B.x8, (h10 _).trans I.B.x10,
      (h16 _).trans I.B.x16, (h30 _).trans I.B.x30⟩
  · rw [h0, I.x0, BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 * k + 16 + 16 = 16 * (k + 1) + 16 by omega]
  · rw [h2, I.x2, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 * k + 16 = 16 * (k + 1) by omega]

theorem at_s7 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {k : Nat} (hk : k + 2 = g.N)
    {s₁ s₂ : State} (I : Stg pl ex g 52780 k s₁ s₂) (D : Done pl ex ar g stop₁ stop₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  refine at_stage (F' := 52852) hc O hP sStage7 dStage7 gStage7 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s Q hal a b c h => chainStage7 s Q hal a b c (fun _ r _ _ _ dl => h r.mono r.sp dl))
    Stage7Seg.out_x0 Stage7Seg.out_x2 Stage7Seg.out_x3 Stage7Seg.out_x8 Stage7Seg.out_x10
    Stage7Seg.out_x16 Stage7Seg.out_x30 (by omega) I (fun t₁ t₂ J => ?_)
  exact at_fin hc O hP J.A J.B (k + 1) (by omega) J.x2 D

theorem at_s6 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {k : Nat} (hk : k + 3 = g.N)
    {s₁ s₂ : State} (I : Stg pl ex g 52716 k s₁ s₂) (D : Done pl ex ar g stop₁ stop₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  refine at_stage (F' := 52780) hc O hP sStage6 dStage6 gStage6 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s Q hal a b c h => chainStage6 s Q hal a b c (fun _ r _ _ _ dl => h r.mono r.sp dl))
    Stage6Seg.out_x0 Stage6Seg.out_x2 Stage6Seg.out_x3 Stage6Seg.out_x8 Stage6Seg.out_x10
    Stage6Seg.out_x16 Stage6Seg.out_x30 (by omega) I (fun t₁ t₂ J => ?_)
  exact at_s7 hc O hP (by omega) J D

theorem at_s5 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {k : Nat} (hk : k + 4 = g.N)
    {s₁ s₂ : State} (I : Stg pl ex g 52644 k s₁ s₂) (D : Done pl ex ar g stop₁ stop₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  refine at_stage (F' := 52716) hc O hP sStage5 dStage5 gStage5 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s Q hal a b c h => chainStage5 s Q hal a b c (fun _ r _ _ _ dl => h r.mono r.sp dl))
    Stage5Seg.out_x0 Stage5Seg.out_x2 Stage5Seg.out_x3 Stage5Seg.out_x8 Stage5Seg.out_x10
    Stage5Seg.out_x16 Stage5Seg.out_x30 (by omega) I (fun t₁ t₂ J => ?_)
  exact at_s6 hc O hP (by omega) J D

theorem at_s4 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {k : Nat} (hk : k + 5 = g.N)
    {s₁ s₂ : State} (I : Stg pl ex g 52588 k s₁ s₂) (D : Done pl ex ar g stop₁ stop₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  refine at_stage (F' := 52644) hc O hP sStage4 dStage4 gStage4 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s Q hal a b c h => chainStage4 s Q hal a b c (fun _ r _ _ _ dl => h r.mono r.sp dl))
    Stage4Seg.out_x0 Stage4Seg.out_x2 Stage4Seg.out_x3 Stage4Seg.out_x8 Stage4Seg.out_x10
    Stage4Seg.out_x16 Stage4Seg.out_x30 (by omega) I (fun t₁ t₂ J => ?_)
  exact at_s5 hc O hP (by omega) J D

theorem at_s3 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {k : Nat} (hk : k + 6 = g.N)
    {s₁ s₂ : State} (I : Stg pl ex g 52528 k s₁ s₂) (D : Done pl ex ar g stop₁ stop₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  refine at_stage (F' := 52588) hc O hP sStage3 dStage3 gStage3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s Q hal a b c h => chainStage3 s Q hal a b c (fun _ r _ _ _ dl => h r.mono r.sp dl))
    Stage3Seg.out_x0 Stage3Seg.out_x2 Stage3Seg.out_x3 Stage3Seg.out_x8 Stage3Seg.out_x10
    Stage3Seg.out_x16 Stage3Seg.out_x30 (by omega) I (fun t₁ t₂ J => ?_)
  exact at_s4 hc O hP (by omega) J D

theorem at_s2 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {k : Nat} (hk : k + 7 = g.N)
    {s₁ s₂ : State} (I : Stg pl ex g 52472 k s₁ s₂) (D : Done pl ex ar g stop₁ stop₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  refine at_stage (F' := 52528) hc O hP sStage2 dStage2 gStage2 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s Q hal a b c h => chainStage2 s Q hal a b c (fun _ r _ _ _ dl => h r.mono r.sp dl))
    Stage2Seg.out_x0 Stage2Seg.out_x2 Stage2Seg.out_x3 Stage2Seg.out_x8 Stage2Seg.out_x10
    Stage2Seg.out_x16 Stage2Seg.out_x30 (by omega) I (fun t₁ t₂ J => ?_)
  exact at_s3 hc O hP (by omega) J D

theorem at_s1 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {k : Nat} (hk : k + 8 = g.N)
    {s₁ s₂ : State} (I : Stg pl ex g 52424 k s₁ s₂) (D : Done pl ex ar g stop₁ stop₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  refine at_stage (F' := 52472) hc O hP sStage1 dStage1 gStage1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s Q hal a b c h => chainStage1 s Q hal a b c (fun _ r _ _ _ dl => h r.mono r.sp dl))
    Stage1Seg.out_x0 Stage1Seg.out_x2 Stage1Seg.out_x3 Stage1Seg.out_x8 Stage1Seg.out_x10
    Stage1Seg.out_x16 Stage1Seg.out_x30 (by omega) I (fun t₁ t₂ J => ?_)
  exact at_s2 hc O hP (by omega) J D

end
end AesGcmCtKenc
end

section
/-! # The tail: GHASH of the last batch, the cascade on the number of remaining bytes -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtLock

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : G}
  {stop₁ stop₂ : State → Prop} {ar : String → Nat}

/-- In the cascade: `x5 = r` bytes remain, `8 B` blocks are written, the next one is read. -/
structure Cas (pl : Placement) (ex : String → Option (State → State)) (g : G) (F B : Nat)
    (s₁ s₂ : State) : Prop where
  S : Stg pl ex g F (8 * B) s₁ s₂
  x5 : s₁.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - 8 * B))

theorem flags_gt (n m : Nat) (c : BitVec 64) (hn : n < 2 ^ 62) (hc : c = BitVec.ofNat 64 m)
    (hm : m < 2 ^ 62) :
    (ConditionHolds .GT (AddWithCarry64 (BitVec.ofNat 64 n) (~~~c) true).2 : Prop) ↔ m < n := by
  have e : ∀ k : Nat, k < 2 ^ 62 → (BitVec.ofNat 64 k).toInt = k := fun k hk => by
    have : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    rw [toInt_small _ (by omega), this]
  rw [cond_gt, hc, e n hn, e m hm, decide_eq_true_iff]
  omega


theorem at_jmp (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) {s₁ s₂ : State} (A : At pl ex g K 52420 s₁ s₂) (Bs : Base g s₁)
    (h2 : s₁.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (8 * B)))
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have e : ∀ t : State, t.pc = pl.base + BitVec.ofNat 64 52420 →
      execInstWithSvc (evalSvc (P pl ex).svc) (.b 0x1b0#64) t =
        { t with pc := pl.base + BitVec.ofNat 64 52852 } := fun t ht => by
    have h : t.pc + 0x1b0#64 = pl.base + BitVec.ofNat 64 52852 := by
      rw [ht, BitVec.add_assoc]; congr 1
    simp only [execInstWithSvc, State.setPC, h]
  refine oe_one hc hP sl_ccc (i := .b 0x1b0#64) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) A rfl (e _ A.pc) (e _ A.pc2) (fun c1 c2 => ?_)
  exact at_fin hc O hP (g := g) (at_pc2 A 52852 c1 c2) ⟨Bs.sp, Bs.x3, Bs.x8, Bs.x10, Bs.x16,
    Bs.x30⟩ (8 * B) hB h2 D

theorem at_c7 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B = 1) {s₁ s₂ : State} (C : Cas pl ex g 52412 B s₁ s₂)
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have I := C.S
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iCasc7 s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iCasc7 s := by
    intro s m Pm M hsp q
    exact chainCasc7 s _ (aligned O hsp) (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
      (fun _ r _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sCasc7 dCasc7 gCasc7 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52420) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iCasc7 s₁) := ⟨sp'.trans I.B.sp, (Casc7Seg.out_x3 _).trans I.B.x3,
    (Casc7Seg.out_x8 _).trans I.B.x8, (Casc7Seg.out_x10 _).trans I.B.x10,
    (Casc7Seg.out_x16 _).trans I.B.x16, (Casc7Seg.out_x30 _).trans I.B.x30⟩
  have e2 : (runI iCasc7 s₁).regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (8 * B)) :=
    (Casc7Seg.out_x2 _).trans I.x2
  generalize runI iCasc7 s₁ = t₁ at A' B' e2 ⊢
  generalize runI iCasc7 s₂ = t₂ at A' ⊢
  exact at_jmp hc O hP hB A' B' e2 D

theorem at_c6 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B ≤ 2) {s₁ s₂ : State} (C : Cas pl ex g 52396 B s₁ s₂)
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have I := C.S
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iCasc6 s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iCasc6 s := by
    intro s m Pm M hsp q
    exact chainCasc6 s _ (aligned O hsp) (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
      (fun _ r _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sCasc6 dCasc6 gCasc6 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52408) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iCasc6 s₁) := ⟨sp'.trans I.B.sp, (Casc6Seg.out_x3 _).trans I.B.x3,
    (Casc6Seg.out_x8 _).trans I.B.x8, (Casc6Seg.out_x10 _).trans I.B.x10,
    (Casc6Seg.out_x16 _).trans I.B.x16, (Casc6Seg.out_x30 _).trans I.B.x30⟩
  have e0 := (Casc6Seg.out_x0 s₁).trans I.x0
  have e2 := (Casc6Seg.out_x2 s₁).trans I.x2
  have e5 := (Casc6Seg.out_x5 s₁).trans C.x5
  have hf := Casc6Seg.out_flags s₁
  rw [C.x5] at hf
  refine oe_bc hc hP sl_cc0 (c := .GT) (off := 0x174#64) (T := 52780) (E := 52412) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel)) (fun n hn A'' => ?_)
  have hN := O.len
  have fl := flags_gt (16 * (g.N - 8 * B)) 16 (((0x010#12 : BitVec 12)).zeroExtend 64)
    (by omega) (by decide) (by decide)
  rw [← hf] at fl
  by_cases h : 1 < g.N - 8 * B
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_s7 hc O hP (k := 8 * B) (by omega) ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16,
      B'.x30⟩, e0, e2⟩ D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_c7 hc O hP hB (by omega) ⟨⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2⟩,
      e5⟩ D

theorem at_c5 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B ≤ 3) {s₁ s₂ : State} (C : Cas pl ex g 52372 B s₁ s₂)
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have I := C.S
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iCasc5 s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iCasc5 s := by
    intro s m Pm M hsp q
    exact chainCasc5 s _ (aligned O hsp) (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
      (fun _ r _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sCasc5 dCasc5 gCasc5 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52392) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iCasc5 s₁) := ⟨sp'.trans I.B.sp, (Casc5Seg.out_x3 _).trans I.B.x3,
    (Casc5Seg.out_x8 _).trans I.B.x8, (Casc5Seg.out_x10 _).trans I.B.x10,
    (Casc5Seg.out_x16 _).trans I.B.x16, (Casc5Seg.out_x30 _).trans I.B.x30⟩
  have e0 := (Casc5Seg.out_x0 s₁).trans I.x0
  have e2 := (Casc5Seg.out_x2 s₁).trans I.x2
  have e5 := (Casc5Seg.out_x5 s₁).trans C.x5
  have hf := Casc5Seg.out_flags s₁
  rw [C.x5] at hf
  refine oe_bc hc hP sl_cb0 (c := .GT) (off := 0x144#64) (T := 52716) (E := 52396) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel)) (fun n hn A'' => ?_)
  have hN := O.len
  have fl := flags_gt (16 * (g.N - 8 * B)) 32 (((0x020#12 : BitVec 12)).zeroExtend 64)
    (by omega) (by decide) (by decide)
  rw [← hf] at fl
  by_cases h : 2 < g.N - 8 * B
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_s6 hc O hP (k := 8 * B) (by omega) ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16,
      B'.x30⟩, e0, e2⟩ D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_c6 hc O hP hB (by omega) ⟨⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2⟩,
      e5⟩ D

theorem at_c4 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B ≤ 4) {s₁ s₂ : State} (C : Cas pl ex g 52348 B s₁ s₂)
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have I := C.S
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iCasc4 s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iCasc4 s := by
    intro s m Pm M hsp q
    exact chainCasc4 s _ (aligned O hsp) (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
      (fun _ r _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sCasc4 dCasc4 gCasc4 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52368) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iCasc4 s₁) := ⟨sp'.trans I.B.sp, (Casc4Seg.out_x3 _).trans I.B.x3,
    (Casc4Seg.out_x8 _).trans I.B.x8, (Casc4Seg.out_x10 _).trans I.B.x10,
    (Casc4Seg.out_x16 _).trans I.B.x16, (Casc4Seg.out_x30 _).trans I.B.x30⟩
  have e0 := (Casc4Seg.out_x0 s₁).trans I.x0
  have e2 := (Casc4Seg.out_x2 s₁).trans I.x2
  have e5 := (Casc4Seg.out_x5 s₁).trans C.x5
  have hf := Casc4Seg.out_flags s₁
  rw [C.x5] at hf
  refine oe_bc hc hP sl_c98 (c := .GT) (off := 0x114#64) (T := 52644) (E := 52372) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel)) (fun n hn A'' => ?_)
  have hN := O.len
  have fl := flags_gt (16 * (g.N - 8 * B)) 48 (((0x030#12 : BitVec 12)).zeroExtend 64)
    (by omega) (by decide) (by decide)
  rw [← hf] at fl
  by_cases h : 3 < g.N - 8 * B
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_s5 hc O hP (k := 8 * B) (by omega) ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16,
      B'.x30⟩, e0, e2⟩ D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_c5 hc O hP hB (by omega) ⟨⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2⟩,
      e5⟩ D

theorem at_c3 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B ≤ 5) {s₁ s₂ : State} (C : Cas pl ex g 52320 B s₁ s₂)
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have I := C.S
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iCasc3 s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iCasc3 s := by
    intro s m Pm M hsp q
    exact chainCasc3 s _ (aligned O hsp) (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
      (fun _ r _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sCasc3 dCasc3 gCasc3 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52344) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iCasc3 s₁) := ⟨sp'.trans I.B.sp, (Casc3Seg.out_x3 _).trans I.B.x3,
    (Casc3Seg.out_x8 _).trans I.B.x8, (Casc3Seg.out_x10 _).trans I.B.x10,
    (Casc3Seg.out_x16 _).trans I.B.x16, (Casc3Seg.out_x30 _).trans I.B.x30⟩
  have e0 := (Casc3Seg.out_x0 s₁).trans I.x0
  have e2 := (Casc3Seg.out_x2 s₁).trans I.x2
  have e5 := (Casc3Seg.out_x5 s₁).trans C.x5
  have hf := Casc3Seg.out_flags s₁
  rw [C.x5] at hf
  refine oe_bc hc hP sl_c80 (c := .GT) (off := 0xf4#64) (T := 52588) (E := 52348) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel)) (fun n hn A'' => ?_)
  have hN := O.len
  have fl := flags_gt (16 * (g.N - 8 * B)) 64 (((0x040#12 : BitVec 12)).zeroExtend 64)
    (by omega) (by decide) (by decide)
  rw [← hf] at fl
  by_cases h : 4 < g.N - 8 * B
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_s4 hc O hP (k := 8 * B) (by omega) ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16,
      B'.x30⟩, e0, e2⟩ D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_c4 hc O hP hB (by omega) ⟨⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2⟩,
      e5⟩ D

theorem at_c2 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B ≤ 6) {s₁ s₂ : State} (C : Cas pl ex g 52288 B s₁ s₂)
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have I := C.S
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iCasc2 s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iCasc2 s := by
    intro s m Pm M hsp q
    exact chainCasc2 s _ (aligned O hsp) (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
      (fun _ r _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sCasc2 dCasc2 gCasc2 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52316) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iCasc2 s₁) := ⟨sp'.trans I.B.sp, (Casc2Seg.out_x3 _).trans I.B.x3,
    (Casc2Seg.out_x8 _).trans I.B.x8, (Casc2Seg.out_x10 _).trans I.B.x10,
    (Casc2Seg.out_x16 _).trans I.B.x16, (Casc2Seg.out_x30 _).trans I.B.x30⟩
  have e0 := (Casc2Seg.out_x0 s₁).trans I.x0
  have e2 := (Casc2Seg.out_x2 s₁).trans I.x2
  have e5 := (Casc2Seg.out_x5 s₁).trans C.x5
  have hf := Casc2Seg.out_flags s₁
  rw [C.x5] at hf
  refine oe_bc hc hP sl_c64 (c := .GT) (off := 0xd4#64) (T := 52528) (E := 52320) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel)) (fun n hn A'' => ?_)
  have hN := O.len
  have fl := flags_gt (16 * (g.N - 8 * B)) 80 (((0x050#12 : BitVec 12)).zeroExtend 64)
    (by omega) (by decide) (by decide)
  rw [← hf] at fl
  by_cases h : 5 < g.N - 8 * B
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_s3 hc O hP (k := 8 * B) (by omega) ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16,
      B'.x30⟩, e0, e2⟩ D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_c3 hc O hP hB (by omega) ⟨⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2⟩,
      e5⟩ D

theorem at_c1 (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B ≤ 7) {s₁ s₂ : State} (C : Cas pl ex g 52240 B s₁ s₂)
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have I := C.S
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iCasc1 s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iCasc1 s := by
    intro s m Pm M hsp q
    exact chainCasc1 s _ (aligned O hsp) (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
      (fun _ r _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sCasc1 dCasc1 gCasc1 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52284) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iCasc1 s₁) := ⟨sp'.trans I.B.sp, (Casc1Seg.out_x3 _).trans I.B.x3,
    (Casc1Seg.out_x8 _).trans I.B.x8, (Casc1Seg.out_x10 _).trans I.B.x10,
    (Casc1Seg.out_x16 _).trans I.B.x16, (Casc1Seg.out_x30 _).trans I.B.x30⟩
  have e0 := (Casc1Seg.out_x0 s₁).trans I.x0
  have e2 := (Casc1Seg.out_x2 s₁).trans I.x2
  have e5 := (Casc1Seg.out_x5 s₁).trans C.x5
  have hf := Casc1Seg.out_flags s₁
  rw [C.x5] at hf
  refine oe_bc hc hP sl_c44 (c := .GT) (off := 0xbc#64) (T := 52472) (E := 52288) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel)) (fun n hn A'' => ?_)
  have hN := O.len
  have fl := flags_gt (16 * (g.N - 8 * B)) 96 (((0x060#12 : BitVec 12)).zeroExtend 64)
    (by omega) (by decide) (by decide)
  rw [← hf] at fl
  by_cases h : 6 < g.N - 8 * B
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_s2 hc O hP (k := 8 * B) (by omega) ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16,
      B'.x30⟩, e0, e2⟩ D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_c2 hc O hP hB (by omega) ⟨⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2⟩,
      e5⟩ D

/-- `+0xbe0`: the start of the tail, with `8 B` blocks written. -/
theorem at_tstart (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B ≤ 8) {s₁ s₂ : State} (A : At pl ex g K 52184 s₁ s₂)
    (Bs : Base g s₁) (h0 : s₁.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (128 * B))
    (h2 : s₁.regs.regs 2#5 = g.out + BitVec.ofNat 64 (128 * B))
    (h4 : s₁.regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N))
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iTStart s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iTStart s := by
    intro s m Pm M hsp q
    exact chainTStart s _ (aligned O hsp)
      (rd_mono M Pm.inR (show s.regs.regs 0#5 = _ from (peq_x q _ (by decide)).trans h0) (by omega))
      (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans Bs.x3))
      (fun _ r _ _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sTStart dTStart gTStart (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52236) (by decide +kernel) A (mk s₁ _ O.p1 A.m1 Bs.sp self)
    (mk s₂ _ O.p2 A.m2 (A.ag.sp ▸ Bs.sp) A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iTStart s₁) := ⟨sp'.trans Bs.sp, (TStartSeg.out_x3 _).trans Bs.x3,
    (TStartSeg.out_x8 _).trans Bs.x8, (TStartSeg.out_x10 _).trans Bs.x10,
    (TStartSeg.out_x16 _).trans Bs.x16, (TStartSeg.out_x30 _).trans Bs.x30⟩
  have e0 : (runI iTStart s₁).regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (8 * B) + 16) := by
    rw [TStartSeg.out_x0, h0, BitVec.add_assoc,
      show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
      show 128 * B + 16 = 16 * (8 * B) + 16 by omega]
  have e2 : (runI iTStart s₁).regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (8 * B)) := by
    rw [TStartSeg.out_x2, h2, show 128 * B = 16 * (8 * B) by omega]
  have sub : s₁.regs.regs 4#5 - s₁.regs.regs 0#5 = BitVec.ofNat 64 (16 * (g.N - 8 * B)) := by
    rw [h4, h0, show 16 * g.N = 128 * B + 16 * (g.N - 8 * B) by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.add_comm (g.inp + BitVec.ofNat 64 (128 * B)),
      BitVec.add_sub_cancel]
  have e5 := (TStartSeg.out_x5 s₁).trans sub
  have hf := TStartSeg.out_flags s₁
  rw [sub] at hf
  refine oe_bc hc hP sl_c14 (c := .GT) (off := 0xbc#64) (T := 52424) (E := 52240) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel)) (fun n hn A'' => ?_)
  have hN := O.len
  have fl := flags_gt (16 * (g.N - 8 * B)) 112 (((0x070#12 : BitVec 12)).zeroExtend 64)
    (by omega) (by decide) (by decide)
  rw [← hf] at fl
  by_cases h : 7 < g.N - 8 * B
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_s1 hc O hP (k := 8 * B) (by omega) ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16,
      B'.x30⟩, e0, e2⟩ D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_c1 hc O hP hB (by omega) ⟨⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0,
      e2⟩, e5⟩ D

/-- `+0x7f8`: GHASH of the last batch, then the tail. -/
theorem at_tail (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {B : Nat}
    (hB : 8 * B < g.N) (hr : g.N - 8 * B ≤ 8) {s₁ s₂ : State} (A : At pl ex g K 50920 s₁ s₂)
    (Bs : Base g s₁) (h0 : s₁.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (128 * B))
    (h2 : s₁.regs.regs 2#5 = g.out + BitVec.ofNat 64 (128 * B))
    (h4 : s₁.regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N))
    (D : Done pl ex ar g stop₁ stop₂) : OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iTail s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iTail s := by
    intro s m Pm M hsp q
    exact chainTailT s _ (aligned O hsp) (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans Bs.x3))
      (rd_mono M Pm.keyR (show s.regs.regs 8#5 = _ from (peq_x q _ (by decide)).trans (Bs.x8.trans (z64 _)))
        (by omega))
      (rd_mono M Pm.stkR (show s.regs.regs 10#5 = g.b + BitVec.ofNat 64 64 from
        (peq_x q _ (by decide)).trans Bs.x10) (by omega))
      (fun _ r _ _ _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sTail dTail gTail (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 52184) (by decide +kernel) A (mk s₁ _ O.p1 A.m1 Bs.sp self)
    (mk s₂ _ O.p2 A.m2 (A.ag.sp ▸ Bs.sp) A.ag) (fun A' sp' fl' => ?_)
  exact at_tstart hc O hP hB hr A' ⟨sp'.trans Bs.sp, (TailSeg.out_x3 _).trans Bs.x3,
    (TailSeg.out_x8 _).trans Bs.x8, (TailSeg.out_x10 _).trans Bs.x10,
    (TailSeg.out_x16 _).trans Bs.x16, (TailSeg.out_x30 _).trans Bs.x30⟩
    ((TailSeg.out_x0 _).trans h0) ((TailSeg.out_x2 _).trans h2) ((TailSeg.out_x4 _).trans h4) D

end
end AesGcmCtKenc
end

section
/-! # The footprint comes back

A run that changes only bytes of four owned regions leaves a memory satisfying the same separating
conjunction with new contents of those regions (`back4`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw

/-- Memories with the same bytes and permissions satisfy the same assertions. -/
theorem sat_congr {m m' : Memory} {P : SepProp} (h : m ⊨ P)
    (e : ∀ x, m'.read8 x = m.read8 x ∧ m'.perm x = m.perm x ∧ m'.isAnon x = m.isAnon x ∧
      m'.isLazyFree x = m.isLazyFree x) : m' ⊨ P := by
  obtain ⟨h0, hh, hm⟩ := SepProp.satisfies_iff.mp h
  refine SepProp.satisfies_iff.mpr ⟨h0, hh, fun a c hc => ?_, hm.2.1, fun a ha => ?_⟩
  · have := hm.1 a c hc
    obtain ⟨e1, e2, -, e4⟩ := e a
    cases c <;> simp only at this ⊢ <;> simp only [e1, e2, e4] <;> exact this
  · obtain ⟨-, e2, e3, -⟩ := e a
    rw [e2, e3]; exact hm.2.2 a ha

/-- Copy the `n` bytes at `a` of `src` into `m`. -/
def copy (src m : Memory) (a : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (copy src m a n).write8 (a + BitVec.ofNat 64 n) (src.read8 (a + BitVec.ofNat 64 n))

theorem copy_sat {src m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) : ∀ n, n ≤ bs.length →
    ∃ bs' : List (BitVec 8), bs'.length = bs.length ∧ (copy src m a n ⊨ (a ↦ₛ bs') ∗ F)
  | 0, _ => ⟨bs, rfl, h⟩
  | n + 1, hn => by
    obtain ⟨bs', hl, h'⟩ := copy_sat h n (by omega)
    exact ⟨bs'.set n (src.read8 (a + BitVec.ofNat 64 n)), by rw [List.length_set, hl],
      sat_bytes_write h' n (by omega) _⟩

theorem copy_facts (src m : Memory) (a : BitVec 64) : ∀ n,
    Dlt (InR a n) m (copy src m a n) ∧
    (∀ x, InR a n x → (copy src m a n).read8 x = src.read8 x ∧
      (copy src m a n).isLazyFree x = false)
  | 0 => ⟨Dlt.refl _ _, fun x ⟨i, hi, _⟩ => absurd hi (by omega)⟩
  | n + 1 => by
    obtain ⟨d, v⟩ := copy_facts src m a n
    have w := dlt_write8 (copy src m a n) (a + BitVec.ofNat 64 n)
      (src.read8 (a + BitVec.ofNat 64 n))
    refine ⟨Dlt.trans (d.mono fun x ⟨i, hi, e⟩ => ⟨i, by omega, e⟩)
      (w.mono fun x h => inR_sub h (by omega)), fun x hx => ?_⟩
    show (Memory.write8 _ _ _).read8 x = _ ∧ (Memory.write8 _ _ _).isLazyFree x = false
    by_cases e : x = a + BitVec.ofNat 64 n
    · subst e
      exact ⟨Memory.read8_write8_same' _ _ _, Memory.isLazyFree_write8_same' _ _ _⟩
    · rw [Memory.read8_write8_ne' _ _ e, Memory.isLazyFree_write8_ne' _ _ e]
      refine v x ?_
      obtain ⟨i, hi, ei⟩ := hx
      by_cases c : i = n
      · exact absurd (c ▸ ei) e
      · exact ⟨i, by omega, ei⟩

/-- A copy keeps what already agrees with the source. -/
theorem copy_keep (src m : Memory) (a : BitVec 64) (n : Nat) (x : BitVec 64)
    (h : m.read8 x = src.read8 x ∧ m.isLazyFree x = false) :
    (copy src m a n).read8 x = src.read8 x ∧ (copy src m a n).isLazyFree x = false := by
  obtain ⟨d, v⟩ := copy_facts src m a n
  by_cases c : InR a n x
  · exact v x c
  · exact ⟨(d.out x c).1.trans h.1, (d.out x c).2.trans h.2⟩

theorem owned_lazy {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) (x : BitVec 64) (hx : InR a bs.length x) :
    m.isLazyFree x = false := by
  obtain ⟨i, hi, e⟩ := hx
  rw [e]; exact (sat_bytes_read h i hi).2.2

theorem to_front {m : Memory} {P Q R : SepProp} (h : m ⊨ P ∗ Q ∗ R) : m ⊨ Q ∗ P ∗ R :=
  Satisfies.of_eq h (by ac_rfl)

theorem back4 {m f : Memory} {a1 a2 a3 a4 : BitVec 64} {b1 b2 b3 b4 : List (BitVec 8)}
    {R : SepProp} {W : BitVec 64 → Prop}
    (h : m ⊨ (a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ (a3 ↦ₛ b3) ∗ (a4 ↦ₛ b4) ∗ R)
    (d : Dlt W m f)
    (hW : ∀ x, W x → InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
      InR a4 b4.length x) :
    ∃ y1 y2 y3 y4 : List (BitVec 8), y1.length = b1.length ∧ y2.length = b2.length ∧
      y3.length = b3.length ∧ y4.length = b4.length ∧
      (f ⊨ (a1 ↦ₛ y1) ∗ (a2 ↦ₛ y2) ∗ (a3 ↦ₛ y3) ∗ (a4 ↦ₛ y4) ∗ R) := by
  have l1 := owned_lazy h
  have l2 := owned_lazy (to_front h)
  have l3 := owned_lazy (to_front (Satisfies.of_eq h (show _ =
    ((a1 ↦ₛ b1) ∗ (a3 ↦ₛ b3) ∗ ((a2 ↦ₛ b2) ∗ (a4 ↦ₛ b4) ∗ R)) by ac_rfl)))
  have l4 := owned_lazy (to_front (Satisfies.of_eq h (show _ =
    ((a1 ↦ₛ b1) ∗ (a4 ↦ₛ b4) ∗ ((a2 ↦ₛ b2) ∗ (a3 ↦ₛ b3) ∗ R)) by ac_rfl)))
  obtain ⟨y1, e1, s1⟩ := copy_sat (src := f) h b1.length (Nat.le_refl _)
  have s1' : copy f m a1 b1.length ⊨ (a2 ↦ₛ b2) ∗ ((a1 ↦ₛ y1) ∗ (a3 ↦ₛ b3) ∗ (a4 ↦ₛ b4) ∗ R) :=
    Satisfies.of_eq s1 (by ac_rfl)
  obtain ⟨y2, e2, s2⟩ := copy_sat (src := f) s1' b2.length (Nat.le_refl _)
  have s2' : copy f (copy f m a1 b1.length) a2 b2.length ⊨
      (a3 ↦ₛ b3) ∗ ((a1 ↦ₛ y1) ∗ (a2 ↦ₛ y2) ∗ (a4 ↦ₛ b4) ∗ R) :=
    Satisfies.of_eq s2 (by ac_rfl)
  obtain ⟨y3, e3, s3⟩ := copy_sat (src := f) s2' b3.length (Nat.le_refl _)
  have s3' : copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length ⊨
      (a4 ↦ₛ b4) ∗ ((a1 ↦ₛ y1) ∗ (a2 ↦ₛ y2) ∗ (a3 ↦ₛ y3) ∗ R) :=
    Satisfies.of_eq s3 (by ac_rfl)
  obtain ⟨y4, e4, s4⟩ := copy_sat (src := f) s3' b4.length (Nat.le_refl _)
  refine ⟨y1, y2, y3, y4, e1, e2, e3, e4, ?_⟩
  have s4' : copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
      b4.length ⊨ (a1 ↦ₛ y1) ∗ (a2 ↦ₛ y2) ∗ (a3 ↦ₛ y3) ∗ (a4 ↦ₛ y4) ∗ R :=
    Satisfies.of_eq s4 (by ac_rfl)
  have D1 := (copy_facts f m a1 b1.length).1
  have D2 := (copy_facts f (copy f m a1 b1.length) a2 b2.length).1
  have D3 := (copy_facts f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length).1
  have D4 := (copy_facts f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
    b4.length).1
  refine sat_congr s4' fun x => ⟨?_, ?_, ?_, ?_⟩
  all_goals
    have flazy : (InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
        InR a4 b4.length x) → f.isLazyFree x = false := fun hx => by
      have m0 : m.isLazyFree x = false := by
        rcases hx with c | c | c | c
        exacts [l1 x c, l2 x c, l3 x c, l4 x c]
      cases hf : f.isLazyFree x with
      | false => rfl
      | true => rw [d.lazy x hf] at m0; cases m0
  all_goals
    have inside : (InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
        InR a4 b4.length x) →
        (copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
          b4.length).read8 x = f.read8 x ∧
        (copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
          b4.length).isLazyFree x = false := fun hx => by
      rcases hx with c | c | c | c
      · exact copy_keep _ _ _ _ _ (copy_keep _ _ _ _ _ (copy_keep _ _ _ _ _
          ((copy_facts f m a1 b1.length).2 x c)))
      · exact copy_keep _ _ _ _ _ (copy_keep _ _ _ _ _ ((copy_facts f _ a2 b2.length).2 x c))
      · exact copy_keep _ _ _ _ _ ((copy_facts f _ a3 b3.length).2 x c)
      · exact (copy_facts f _ a4 b4.length).2 x c
  all_goals
    have outside : ¬ (InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
        InR a4 b4.length x) →
        (copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
          b4.length).read8 x = f.read8 x ∧
        (copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
          b4.length).isLazyFree x = f.isLazyFree x := fun c => by
      rw [not_or, not_or, not_or] at c
      obtain ⟨c1, c2, c3, c4⟩ := c
      have w := d.out x (fun w => by
        rcases hW x w with k | k | k | k
        exacts [c1 k, c2 k, c3 k, c4 k])
      refine ⟨?_, ?_⟩
      · rw [(D4.out x c4).1, (D3.out x c3).1, (D2.out x c2).1, (D1.out x c1).1, w.1]
      · rw [(D4.out x c4).2, (D3.out x c3).2, (D2.out x c2).2, (D1.out x c1).2, w.2]
  · by_cases c : InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
      InR a4 b4.length x
    · exact ((inside c).1).symm
    · exact ((outside c).1).symm
  · rw [d.perm, D4.perm, D3.perm, D2.perm, D1.perm]
  · rw [d.anon, D4.anon, D3.anon, D2.anon, D1.anon]
  · by_cases c : InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
      InR a4 b4.length x
    · rw [(inside c).2, flazy c]
    · exact ((outside c).2).symm

end AesGcmCtKenc
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ AesGcmDebian.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

/-! ## Writing -/

end AesGcmCtFw
end

section
/-! # The head of the kernel, the main loop, and the theorem -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtKenc

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtLock

/-! ## Signed order of pointers into the input -/

theorem toInt_off (a : BitVec 64) (k : Nat) (hk : k < 2 ^ 63) (h : a.toInt + k < 2 ^ 63) :
    (a + BitVec.ofNat 64 k).toInt = a.toInt + k := by
  have h1 : (BitVec.ofNat 64 k).toInt = k := by
    have : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    rw [toInt_small _ (by omega), this]
  have ha := BitVec.le_toInt a
  rw [BitVec.toInt_add, h1]
  apply Int.bmod_eq_of_le <;> omega

theorem flags_lt_off {g : G} (O : GOk g) (a c : Nat) (ha : a < 16 * g.N) (hc : c < 16 * g.N) :
    (ConditionHolds .LT (AddWithCarry64 (g.inp + BitVec.ofNat 64 a)
      (~~~(g.inp + BitVec.ofNat 64 c)) true).2 : Prop) ↔ a < c := by
  have hs := O.signed
  have hl := O.len
  rw [cond_lt, toInt_off g.inp a (by omega) (by omega), toInt_off g.inp c (by omega) (by omega),
    decide_eq_true_iff]
  omega

theorem flags_ge_off {g : G} (O : GOk g) (a c : Nat) (ha : a < 16 * g.N) (hc : c < 16 * g.N) :
    (ConditionHolds .GE (AddWithCarry64 (g.inp + BitVec.ofNat 64 a)
      (~~~(g.inp + BitVec.ofNat 64 c)) true).2 : Prop) ↔ c ≤ a := by
  have hs := O.signed
  have hl := O.len
  rw [cond_ge, toInt_off g.inp a (by omega) (by omega), toInt_off g.inp c (by omega) (by omega),
    decide_eq_true_iff]
  omega

theorem mask128 (x : BitVec 64) : x &&& 0xffffffffffffff80#64 = (x >>> 7) <<< 7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem end_ptr (N : Nat) (h1 : 1 ≤ N) (h2 : 16 * N ≤ 2 ^ 36) :
    (BitVec.ofNat 64 (16 * N) - ((0x001#12).zeroExtend 64)) &&& 0xffffffffffffff80#64 =
      BitVec.ofNat 64 (128 * ((N - 1) / 8)) := by
  have e : BitVec.ofNat 64 (16 * N) - ((0x001#12).zeroExtend 64) =
      BitVec.ofNat 64 (16 * N - 1) := by
    rw [show ((0x001#12).zeroExtend 64) = BitVec.ofNat 64 1 by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, mask128]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : G}
  {stop₁ stop₂ : State → Prop} {ar : String → Nat}

/-- The registers public after the prologue. -/
def Ph : List (BitVec 5) := [5#5, 8#5, 16#5, 9#5, 0#5, 1#5, 2#5, 3#5, 4#5, 30#5]

/-- At the head of the main loop or after the first batch: `8 j` blocks read. -/
structure Lp (pl : Placement) (ex : String → Option (State → State)) (g : G) (F j : Nat)
    (s₁ s₂ : State) : Prop where
  A : At pl ex g K F s₁ s₂
  B : Base g s₁
  x0 : s₁.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (128 * j)
  x2 : s₁.regs.regs 2#5 = g.out + BitVec.ofNat 64 (128 * j)
  x4 : s₁.regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
  x5 : s₁.regs.regs 5#5 = g.inp + BitVec.ofNat 64 (128 * ((g.N - 1) / 8))

/-- The main loop, from `+0x390` to `+0x7f8`. -/
theorem at_loop (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) (D : Done pl ex ar g stop₁ stop₂) :
    ∀ (d j : Nat), j + d + 1 = (g.N - 1) / 8 → 1 ≤ g.N → ∀ s₁ s₂, Lp pl ex g 49528 j s₁ s₂ →
      OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j hj hN1 s₁ s₂ I
    have hlen := O.len
    have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
        chain (fun t => t = runI iBody s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iBody s := by
      intro s m Pm M hsp q
      exact chainBodyT s _ (aligned O hsp)
        (rd_mono M Pm.inR (show s.regs.regs 0#5 = _ from (peq_x q _ (by decide)).trans I.x0) (by omega))
        (wr_mono M Pm.outW (show s.regs.regs 2#5 = _ from (peq_x q _ (by decide)).trans I.x2) (by omega))
        (rdt_mono M Pm.tabR ((peq_x q _ (by decide)).trans I.B.x3))
        (rd_mono M Pm.keyR (show s.regs.regs 8#5 = _ from
          (peq_x q _ (by decide)).trans (I.B.x8.trans (z64 _))) (by omega))
        (rd_mono M Pm.stkR (show s.regs.regs 10#5 = g.b + BitVec.ofNat 64 64 from
          (peq_x q _ (by decide)).trans I.B.x10) (by omega))
        (fun _ r _ _ _ _ _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_w
          (List.forall_mem_cons.mpr ⟨rgw_rd rfl, List.forall_mem_cons.mpr ⟨
            rgw_out (show s.regs.regs 2#5 = _ from (peq_x q _ (by decide)).trans I.x2) (by omega),
            List.forall_mem_cons.mpr ⟨rgw_rd rfl, List.forall_mem_cons.mpr ⟨rgw_rd rfl,
              List.forall_mem_cons.mpr ⟨rgw_rd rfl, List.forall_mem_nil _⟩⟩⟩⟩⟩))⟩)
    have self : Ag K false s₁ s₁ := ag_refl _ _
    refine oe_seg hc hP sBody dBody gBody (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (n := 50916) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
      (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
    have B' : Base g (runI iBody s₁) := ⟨sp'.trans I.B.sp, (BodySeg.out_x3 _).trans I.B.x3,
      (BodySeg.out_x8 _).trans I.B.x8, (BodySeg.out_x10 _).trans I.B.x10,
      (BodySeg.out_x16 _).trans I.B.x16, (BodySeg.out_x30 _).trans I.B.x30⟩
    have add4 : ∀ a : BitVec 64, ∀ n : Nat,
        a + BitVec.ofNat 64 n + 0x0000000000000020#64 + 0x0000000000000020#64 +
          0x0000000000000020#64 + 0x0000000000000020#64 = a + BitVec.ofNat 64 (n + 128) := by
      intro a n
      rw [show (0x0000000000000020#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e0 : (runI iBody s₁).regs.regs 0#5 = g.inp + BitVec.ofNat 64 (128 * (j + 1)) := by
      rw [BodySeg.out_x0, I.x0, add4, show 128 * j + 128 = 128 * (j + 1) by omega]
    have e2 : (runI iBody s₁).regs.regs 2#5 = g.out + BitVec.ofNat 64 (128 * (j + 1)) := by
      rw [BodySeg.out_x2, I.x2, add4, show 128 * j + 128 = 128 * (j + 1) by omega]
    have e4 := (BodySeg.out_x4 s₁).trans I.x4
    have e5 := (BodySeg.out_x5 s₁).trans I.x5
    have hf := BodySeg.out_flags s₁
    rw [I.x0, I.x5, add4, show 128 * j + 128 = 128 * (j + 1) by omega] at hf
    generalize runI iBody s₁ = t₁ at fl' A' B' e0 e2 e4 e5 hf ⊢
    generalize runI iBody s₂ = t₂ at fl' A' ⊢
    have fl := flags_lt_off O (128 * (j + 1)) (128 * ((g.N - 1) / 8)) (by omega) (by omega)
    rw [← hf] at fl
    refine oe_bc hc hP sLoop (c := .LT) (off := 0xfffffffffffffa94#64) (T := 49528) (E := 50920)
      (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel))
      (fun n hn A'' => ?_)
    by_cases h : j + 1 < (g.N - 1) / 8
    · rw [if_pos (fl.mpr (by omega))] at hn
      subst hn
      exact ih (d - 1) (by omega) (j + 1) (by omega) hN1 _ _
        ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2, e4, e5⟩
    · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
      subst hn
      have hB : j + 1 = (g.N - 1) / 8 := by omega
      exact at_tail hc O hP (B := j + 1) (by omega) (by omega) A''
        ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩ e0 e2 e4 D

/-- The first batch of eight blocks, `+0x320`. -/
theorem at_load (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) (D : Done pl ex ar g stop₁ stop₂)
    (hB : 1 ≤ (g.N - 1) / 8) {s₁ s₂ : State} (I : Lp pl ex g 49416 0 s₁ s₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have hlen := O.len
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag K false s₁ s →
      chain (fun t => t = runI iLoad s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iLoad s := by
    intro s m Pm M hsp q
    exact chainLoad s _ (aligned O hsp)
      (rd_mono M Pm.inR (show s.regs.regs 0#5 = _ from (peq_x q _ (by decide)).trans I.x0) (by omega))
      (wr_mono M Pm.outW (show s.regs.regs 2#5 = _ from (peq_x q _ (by decide)).trans I.x2) (by omega))
      (fun _ r _ _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_w
        (List.forall_mem_cons.mpr ⟨rgw_rd rfl, List.forall_mem_cons.mpr ⟨
          rgw_out (show s.regs.regs 2#5 = _ from (peq_x q _ (by decide)).trans I.x2) (by omega),
          List.forall_mem_nil _⟩⟩))⟩)
  have self : Ag K false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sLoad dLoad gLoad (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 49524) (by decide +kernel) I.A (mk s₁ _ O.p1 I.A.m1 I.B.sp self)
    (mk s₂ _ O.p2 I.A.m2 (I.A.ag.sp ▸ I.B.sp) I.A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iLoad s₁) := ⟨sp'.trans I.B.sp, (LoadSeg.out_x3 _).trans I.B.x3,
    (LoadSeg.out_x8 _).trans I.B.x8, (LoadSeg.out_x10 _).trans I.B.x10,
    (LoadSeg.out_x16 _).trans I.B.x16, (LoadSeg.out_x30 _).trans I.B.x30⟩
  have add4 : ∀ a : BitVec 64,
      a + BitVec.ofNat 64 (128 * 0) + 0x0000000000000020#64 + 0x0000000000000020#64 +
        0x0000000000000020#64 + 0x0000000000000020#64 = a + BitVec.ofNat 64 (128 * 1) := by
    intro a
    rw [show (0x0000000000000020#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e0 : (runI iLoad s₁).regs.regs 0#5 = g.inp + BitVec.ofNat 64 (128 * 1) := by
    rw [LoadSeg.out_x0, I.x0, add4]
  have e2 : (runI iLoad s₁).regs.regs 2#5 = g.out + BitVec.ofNat 64 (128 * 1) := by
    rw [LoadSeg.out_x2, I.x2, add4]
  have e4 := (LoadSeg.out_x4 s₁).trans I.x4
  have e5 := (LoadSeg.out_x5 s₁).trans I.x5
  have hf := LoadSeg.out_flags s₁
  rw [I.x0, I.x5, add4] at hf
  generalize runI iLoad s₁ = t₁ at fl' A' B' e0 e2 e4 e5 hf ⊢
  generalize runI iLoad s₂ = t₂ at fl' A' ⊢
  have fl := flags_ge_off O (128 * 1) (128 * ((g.N - 1) / 8)) (by omega) (by omega)
  rw [← hf] at fl
  refine oe_bc hc hP sl_38c (c := .GE) (off := 0x574#64) (T := 50920) (E := 49528)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel))
      (fun n hn A'' => ?_)
  by_cases h : (g.N - 1) / 8 ≤ 1
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_tail hc O hP (B := 1) (by omega) (by omega) A''
      ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩ e0 e2 e4 D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_loop hc O hP D ((g.N - 1) / 8 - 2) 1 (by omega) (by omega) _ _
      ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2, e4, e5⟩

/-- The counter blocks and the first branch, `+0x2c`. -/
theorem at_head (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) (D : Done pl ex ar g stop₁ stop₂)
    (hN : 1 ≤ g.N) {s₁ s₂ : State} (A : At pl ex g Ph 48396 s₁ s₂) (hsp : s₁.sp = g.b)
    (h0 : s₁.regs.regs 0#5 = g.inp) (h1 : s₁.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : s₁.regs.regs 2#5 = g.out) (h3 : s₁.regs.regs 3#5 = g.xi)
    (h8 : s₁.regs.regs 8#5 = g.key) (h9 : s₁.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
    (h16 : s₁.regs.regs 16#5 = g.iv) (h30 : s₁.regs.regs 30#5 = g.lr) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have hlen := O.len
  have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b → Ag Ph false s₁ s →
      chain (fun t => t = runI iHead s ∧ Mono s.mem t.mem ∧ t.sp = s.sp ∧
        Dlt (W g) s.mem t.mem) iHead s := by
    intro s m Pm M hsp q
    exact chainHead s _ (aligned O hsp)
      (rd_mono M Pm.ivR (show s.regs.regs 16#5 = _ from
        (peq_x q _ (by decide)).trans (h16.trans (z64 _))) (by omega))
      (rd_mono M Pm.keyR (show s.regs.regs 8#5 = _ from
        (peq_x q _ (by decide)).trans (h8.trans (z64 _))) (by omega))
      (rd_mono M Pm.xiR (show s.regs.regs 3#5 = _ from
        (peq_x q _ (by decide)).trans (h3.trans (z64 _))) (by omega))
      (fun _ r _ _ _ dl => ⟨rfl, r.mono, r.sp, dl.mono (rw_none (by rfl))⟩)
  have self : Ag Ph false s₁ s₁ := ag_refl _ _
  refine oe_seg hc hP sHead dHead gHead (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (n := 49412) (by decide +kernel) A (mk s₁ _ O.p1 A.m1 hsp self)
    (mk s₂ _ O.p2 A.m2 (A.ag.sp ▸ hsp) A.ag) (fun A' sp' fl' => ?_)
  have B' : Base g (runI iHead s₁) := by
    refine ⟨sp'.trans hsp, (HeadSeg.out_x3 _).trans h3, (HeadSeg.out_x8 _).trans h8, ?_,
      (HeadSeg.out_x16 _).trans h16, (HeadSeg.out_x30 _).trans h30⟩
    rw [HeadSeg.out_x10, hsp, show ((0x040#12).zeroExtend 64) = 64#64 by decide]
  have e0 : (runI iHead s₁).regs.regs 0#5 = g.inp + BitVec.ofNat 64 (128 * 0) := by
    rw [HeadSeg.out_x0, h0]; exact z64 _
  have e2 : (runI iHead s₁).regs.regs 2#5 = g.out + BitVec.ofNat 64 (128 * 0) := by
    rw [HeadSeg.out_x2, h2]; exact z64 _
  have e4 : (runI iHead s₁).regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N) := by
    rw [HeadSeg.out_x4, h0, h1]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have endp := end_ptr g.N hN hlen
  have e5 : (runI iHead s₁).regs.regs 5#5 =
      g.inp + BitVec.ofNat 64 (128 * ((g.N - 1) / 8)) := by
    rw [HeadSeg.out_x5, h0, h9, endp, BitVec.add_comm]
  have hf := HeadSeg.out_flags s₁
  rw [h0, h9, endp, BitVec.add_comm (BitVec.ofNat 64 _) g.inp] at hf
  rw [show AddWithCarry64 g.inp = AddWithCarry64 (g.inp + BitVec.ofNat 64 0) by
    rw [← z64]] at hf
  generalize runI iHead s₁ = t₁ at fl' A' B' e0 e2 e4 e5 hf ⊢
  generalize runI iHead s₂ = t₂ at fl' A' ⊢
  have fl := flags_ge_off O 0 (128 * ((g.N - 1) / 8)) (by omega) (by omega)
  rw [← hf] at fl
  refine oe_bc hc hP sl_31c (c := .GE) (off := 0xad4#64) (T := 52184) (E := 49416)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) rfl A' (fl' (by decide +kernel))
      (fun n hn A'' => ?_)
  by_cases h : (g.N - 1) / 8 = 0
  · rw [if_pos (fl.mpr (by omega))] at hn
    subst hn
    exact at_tstart hc O hP (B := 0) (by omega) (by omega) A''
      ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩ e0 e2 e4 D
  · rw [if_neg (fun x => absurd (fl.mp x) (by omega))] at hn
    subst hn
    exact at_load hc O hP D (by omega)
      ⟨A'', ⟨B'.sp, B'.x3, B'.x8, B'.x10, B'.x16, B'.x30⟩, e0, e2, e4, e5⟩

end

/-! ## The prologue -/

theorem f_stpPre (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.stpSimd .D64 a c (.PreIndex .sp o)) t
    t'.regs.regs = t.regs.regs ∧ t'.sp = t.sp + o ∧
      t'.mem = (t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
        ((t.vregs.regs c).truncate 64) := by
  intro t'
  simp only [t', eff_stpD_pre]
  exact ⟨rfl, rfl, rfl⟩

theorem f_stpOff (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.stpSimd .D64 a c (.Offset .sp o)) t
    t'.regs.regs = t.regs.regs ∧ t'.sp = t.sp ∧
      t'.mem = (t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
        ((t.vregs.regs c).truncate 64) := by
  intro t'
  simp only [t', eff_stpD_off]
  exact ⟨rfl, rfl, rfl⟩

theorem f_ubfm (t : State) :
    let t' := eff (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 1#5) 3 63) t
    t'.regs.regs = upd t.regs.regs 9#5 (t.regs.regs 1#5 >>> 3) ∧ t'.sp = t.sp ∧
      t'.mem = t.mem := by
  intro t'
  have ebf : ∀ x y : BitVec 64, evalBitfield .W64 .UBFM x y 3 63 = y >>> 3 := by
    intro x y
    simp [evalBitfield]
    intro hh
    exact absurd hh (by decide)
  have e : t' = mkS t (t.pc + 4#64) (upd t.regs.regs 9#5 (t.regs.regs 1#5 >>> 3)) t.sp t.pstate
      t.mem t.vregs.regs := by
    show execInstWithSvc id (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 1#5) 3 63) t = _
    refine (congrArg (execInstWithSvc id _) (mkS_self t).symm).trans ?_
    rw [ex_bitfield _ 9#5 1#5 (by decide) (by decide), ebf]
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

theorem or_zero_shl (x : BitVec 64) : 0#64 ||| (x <<< 0) = x := by
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

theorem f_mov16 (t : State) :
    let t' := eff (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 4#5) .LSL 0) t
    t'.regs.regs = upd t.regs.regs 16#5 (t.regs.regs 4#5) ∧ t'.sp = t.sp ∧ t'.mem = t.mem := by
  intro t'
  have e : t'.regs.regs = upd t.regs.regs 16#5 (0#64 ||| (t.regs.regs 4#5 <<< 0)) := rfl
  rw [or_zero_shl] at e
  exact ⟨e, rfl, rfl⟩

theorem f_mov8 (t : State) :
    let t' := eff (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0) t
    t'.regs.regs = upd t.regs.regs 8#5 (t.regs.regs 5#5) ∧ t'.sp = t.sp ∧ t'.mem = t.mem := by
  intro t'
  have e : t'.regs.regs = upd t.regs.regs 8#5 (0#64 ||| (t.regs.regs 5#5 <<< 0)) := rfl
  rw [or_zero_shl] at e
  exact ⟨e, rfl, rfl⟩

theorem f_movz (t : State) :
    let t' := eff (.moveWide .W64 .MOVZ (.gpr 5#5) 0xc200#16 48) t
    t'.regs.regs = upd t.regs.regs 5#5 0xc200000000000000#64 ∧ t'.sp = t.sp ∧
      t'.mem = t.mem := by
  intro t'
  have e : t' = mkS t (t.pc + 4#64) (upd t.regs.regs 5#5 0xc200000000000000#64) t.sp t.pstate
      t.mem t.vregs.regs := by
    show execInstWithSvc id (.moveWide .W64 .MOVZ (.gpr 5#5) 0xc200#16 48) t = _
    simp [execInstWithSvc, execMoveWide, State.writeReg]
    rfl
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

theorem chainPro {g : G} (s : State) (b : BitVec 64) (hb : s.sp + 0xffffffffffffffb0#64 = b)
    (hb16 : b &&& 0b1111#64 = 0#64) (hal : s.spAligned = true) (hw : Wr s.mem b 80)
    (hW : ∀ a, InR b 80 a → W g a) :
    chain (fun t => t = runI iPro s ∧ Mono s.mem t.mem ∧ t.sp = b ∧
      t.regs.regs = upd (upd (upd (upd s.regs.regs 9#5 (s.regs.regs 1#5 >>> 3)) 16#5
        (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)) 5#5 0xc200000000000000#64 ∧
      Dlt (W g) s.mem t.mem) iPro s := by
  have al : ∀ t : State, t.sp = b → t.spAligned = true := fun t ht => by
    simp [State.spAligned, ht, hb16]
  have two : ∀ (m : Memory), Mono s.mem m → ∀ k : Nat, k + 16 ≤ 80 →
      m.canWrite (b + BitVec.ofNat 64 k) 8 = true ∧
      m.canWrite (b + BitVec.ofNat 64 k + 8#64) 8 = true := fun m hm k hk => by
    refine ⟨(hm _ _).2 (hw k 8 (by omega)), ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hm _ _).2 (hw (k + 8) 8 (by omega))
  have mo : ∀ (m : Memory) (x y : BitVec 64) (v w : BitVec 64),
      Mono m ((m.write64 x v).write64 y w) := fun m x y v w =>
    (mono_write64 _ _ _).trans (mono_write64 _ _ _)
  have dl : ∀ (m : Memory) (k : Nat) (v w : BitVec 64), k + 16 ≤ 80 →
      Dlt (W g) m ((m.write64 (b + BitVec.ofNat 64 k) v).write64
        (b + BitVec.ofNat 64 k + 8#64) w) := fun m k v w hk => by
    refine Dlt.trans ((dlt_write64 _ _ _).mono fun a h => hW a (inR_sub (k := k) h (by omega)))
      ((dlt_write64 _ _ _).mono fun a h => hW a (inR_sub (k := k + 8) (n := 8) ?_ (by omega)))
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h
  unfold iPro
  have c0 := two s.mem (Mono.refl _) 0 (by omega)
  rw [show b + BitVec.ofNat 64 0 = b by simp] at c0
  have ok1 : Ok (.stpSimd .D64 8#5 9#5 (.PreIndex .sp 0xffffffffffffffb0#64)) s := by
    refine ⟨hal, ?_⟩
    show s.mem.canWrite (s.sp + 0xffffffffffffffb0#64) 8 = true ∧
      s.mem.canWrite (s.sp + 0xffffffffffffffb0#64 + 8#64) 8 = true
    rw [hb]; exact c0
  refine ⟨ok1, ?_⟩
  obtain ⟨r1, p1, m1⟩ := f_stpPre s 8#5 9#5 0xffffffffffffffb0#64
  rw [hb] at p1 m1
  have R : ∀ t : State, runI iPro s = t → t = runI iPro s := fun t h => h.symm
  unfold iPro at R
  simp only [runI, List.foldl_cons, List.foldl_nil] at R ⊢
  generalize eff (.stpSimd .D64 8#5 9#5 (.PreIndex .sp 0xffffffffffffffb0#64)) s = t1
    at r1 p1 m1 R ⊢
  have M1 : Mono s.mem t1.mem := by rw [m1]; exact mo _ _ _ _ _
  have D1 : Dlt (W g) s.mem t1.mem := by
    rw [m1]
    have := dl s.mem 0 ((s.vregs.regs 8#5).truncate 64) ((s.vregs.regs 9#5).truncate 64) (by omega)
    rwa [show b + BitVec.ofNat 64 0 = b by simp] at this
  refine ⟨trivial, ?_⟩
  obtain ⟨r2, p2, m2⟩ := f_ubfm t1
  generalize eff (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 1#5) 3 63) t1 = t2 at r2 p2 m2 R ⊢
  refine ⟨trivial, ?_⟩
  obtain ⟨r3, p3, m3⟩ := f_mov16 t2
  generalize eff (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 4#5) .LSL 0) t2 = t3
    at r3 p3 m3 R ⊢
  refine ⟨trivial, ?_⟩
  obtain ⟨r4, p4, m4⟩ := f_mov8 t3
  generalize eff (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0) t3 = t4
    at r4 p4 m4 R ⊢
  have sp4 : t4.sp = b := by rw [p4, p3, p2, p1]
  have em4 : t4.mem = t1.mem := by rw [m4, m3, m2]
  have M4 : Mono s.mem t4.mem := by rw [em4]; exact M1
  refine ⟨⟨al _ sp4, by
    show t4.mem.canWrite (t4.sp + 0x10#64) 8 = true ∧
      t4.mem.canWrite (t4.sp + 0x10#64 + 8#64) 8 = true
    rw [sp4]; exact two _ M4 16 (by omega)⟩, ?_⟩
  obtain ⟨r5, p5, m5⟩ := f_stpOff t4 10#5 11#5 0x10#64
  rw [sp4] at p5 m5
  generalize eff (.stpSimd .D64 10#5 11#5 (.Offset .sp 0x10#64)) t4 = t5 at r5 p5 m5 R ⊢
  have M5 : Mono s.mem t5.mem := by rw [m5]; exact M4.trans (mo _ _ _ _ _)
  have D5 : Dlt (W g) s.mem t5.mem := by
    rw [m5]; exact (em4 ▸ D1 : Dlt (W g) s.mem t4.mem).trans (dl _ 16 _ _ (by omega))
  refine ⟨⟨al _ p5, by
    show t5.mem.canWrite (t5.sp + 0x20#64) 8 = true ∧
      t5.mem.canWrite (t5.sp + 0x20#64 + 8#64) 8 = true
    rw [p5]; exact two _ M5 32 (by omega)⟩, ?_⟩
  obtain ⟨r6, p6, m6⟩ := f_stpOff t5 12#5 13#5 0x20#64
  rw [p5] at p6 m6
  generalize eff (.stpSimd .D64 12#5 13#5 (.Offset .sp 0x20#64)) t5 = t6 at r6 p6 m6 R ⊢
  have M6 : Mono s.mem t6.mem := by rw [m6]; exact M5.trans (mo _ _ _ _ _)
  have D6 : Dlt (W g) s.mem t6.mem := by rw [m6]; exact D5.trans (dl _ 32 _ _ (by omega))
  refine ⟨⟨al _ p6, by
    show t6.mem.canWrite (t6.sp + 0x30#64) 8 = true ∧
      t6.mem.canWrite (t6.sp + 0x30#64 + 8#64) 8 = true
    rw [p6]; exact two _ M6 48 (by omega)⟩, ?_⟩
  obtain ⟨r7, p7, m7⟩ := f_stpOff t6 14#5 15#5 0x30#64
  rw [p6] at p7 m7
  generalize eff (.stpSimd .D64 14#5 15#5 (.Offset .sp 0x30#64)) t6 = t7 at r7 p7 m7 R ⊢
  have M7 : Mono s.mem t7.mem := by rw [m7]; exact M6.trans (mo _ _ _ _ _)
  have D7 : Dlt (W g) s.mem t7.mem := by rw [m7]; exact D6.trans (dl _ 48 _ _ (by omega))
  refine ⟨trivial, ?_⟩
  obtain ⟨r8, p8, m8⟩ := f_movz t7
  generalize eff (.moveWide .W64 .MOVZ (.gpr 5#5) 0xc200#16 48) t7 = t8 at r8 p8 m8 R ⊢
  refine ⟨R t8 rfl, by rw [m8]; exact M7, p8.trans p7, ?_, by rw [m8]; exact D7⟩
  rw [r8, r7, r6, r5, r4, r3, r2, r1]
  rfl

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : G}
  {stop₁ stop₂ : State → Prop} {ar : String → Nat}

/-- The registers public at the entry: the six arguments and the link register. -/
def P0 : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 30#5]

/-- The entry, with the first run's arguments. -/
theorem at_entry (hc : StopCompat stop₁ stop₂) (O : GOk g)
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl)
    {s₁ s₂ : State} (A : At pl ex g P0 48352 s₁ s₂) (hsp : s₁.sp = g.b + 80#64)
    (h0 : s₁.regs.regs 0#5 = g.inp) (h1 : s₁.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : s₁.regs.regs 2#5 = g.out) (h3 : s₁.regs.regs 3#5 = g.xi)
    (h4 : s₁.regs.regs 4#5 = g.iv) (h5 : s₁.regs.regs 5#5 = g.key)
    (h30 : s₁.regs.regs 30#5 = g.lr) (D : Done pl ex ar g stop₁ stop₂) :
    OE pl ex ar stop₁ stop₂ s₁ s₂ := by
  have hlen := O.len
  -- `bti c`
  have e1 : ∀ s : State, s.pc = pl.base + BitVec.ofNat 64 48352 →
      execInstWithSvc (evalSvc (P pl ex).svc) (.hint 0x22#7) s =
        { s with pc := pl.base + BitVec.ofNat 64 48356 } := fun s hs => by
    have h : s.pc + 4#64 = pl.base + BitVec.ofNat 64 48356 := by
      rw [hs, BitVec.add_assoc]; congr 1
    simp only [execInstWithSvc, State.advancePC, h]
  refine oe_one hc hP sl_head0 (i := .hint 0x22#7) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) A rfl (e1 _ A.pc) (e1 _ A.pc2) (fun c1 c2 => ?_)
  have A1 := at_pc2 A 48356 c1 c2
  -- `cbz x1`
  have e2 : ∀ s : State, s.pc = pl.base + BitVec.ofNat 64 48356 →
      s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N) →
      execInstWithSvc (evalSvc (P pl ex).svc) (.cbz .W64 false (.gpr 1#5) 0x124c#64) s =
        { s with pc := pl.base + BitVec.ofNat 64 (if g.N = 0 then 53040 else 48360) } := by
    intro s hs hx
    have hz : (s.regs.regs 1#5 = 0#64) ↔ g.N = 0 := by
      rw [hx]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro h; rw [h]
    refine (congrArg (execInstWithSvc _ _) (mkS_self s).symm).trans ?_
    rw [ex_cbz 1#5 (by decide)]
    by_cases h : g.N = 0
    · rw [if_pos (hz.mpr h), if_pos h, hs, BitVec.add_assoc,
        show BitVec.ofNat 64 48356 + 0x124c#64 = BitVec.ofNat 64 53040 by decide]
      rfl
    · rw [if_neg (fun x => h (hz.mp x)), if_neg h, hs, BitVec.add_assoc,
        show BitVec.ofNat 64 48356 + 4#64 = BitVec.ofNat 64 48360 by decide]
      rfl
  have h1' : s₂.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N) :=
    (peq_x A.ag _ (by decide)).trans h1
  have leak : leakedValues (.cbz .W64 false (.gpr 1#5) 0x124c#64)
        { s₁ with pc := pl.base + BitVec.ofNat 64 48356 } =
      leakedValues (.cbz .W64 false (.gpr 1#5) 0x124c#64)
        { s₂ with pc := pl.base + BitVec.ofNat 64 48356 } := rfl
  refine oe_one hc hP sl_head1 (i := .cbz .W64 false (.gpr 1#5) 0x124c#64) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) A1 leak (e2 _ rfl h1) (e2 _ rfl h1')
    (fun c3 c4 => ?_)
  have A2 := at_pc2 A1 (if g.N = 0 then 53040 else 48360) c3 c4
  by_cases hN : g.N = 0
  · -- `mov w0, #0; ret`
    simp only [hN, if_true] at A2 ⊢
    generalize ht1 : ({ s₁ with pc := pl.base + BitVec.ofNat 64 53040 } : State) = u₁ at A2 ⊢
    generalize ht2 : ({ s₂ with pc := pl.base + BitVec.ofNat 64 53040 } : State) = u₂ at A2 ⊢
    have usp1 : u₁.sp = g.b + 80#64 := by rw [← ht1]; exact hsp
    have u30 : u₁.regs.regs 30#5 = g.lr := by rw [← ht1]; exact h30
    have e3 : ∀ s : State, execInstWithSvc (evalSvc (P pl ex).svc)
        (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) s =
        (s.writeReg64 (.gpr 0#5) 0#64).advancePC := fun s => by
      simp [execInstWithSvc, execMoveWide, State.writeReg]
    refine oe_one hc hP sEmpty0 (i := .moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) A2 rfl (e3 _) (e3 _) (fun c5 c6 => ?_)
    have q : Ag (newPub (.gpr 0#5) ++ P0) false (u₁.writeReg64 (.gpr 0#5) 0#64).advancePC
        (u₂.writeReg64 (.gpr 0#5) 0#64).advancePC := ag_adv (ag_write A2.ag _ _)
    have w : ∀ u : State, (u.writeReg64 (.gpr 0#5) 0#64).advancePC.pc = u.pc + 4#64 ∧
        (u.writeReg64 (.gpr 0#5) 0#64).advancePC.status = u.status ∧
        (u.writeReg64 (.gpr 0#5) 0#64).advancePC.sp = u.sp ∧
        (u.writeReg64 (.gpr 0#5) 0#64).advancePC.readReg64 (.gpr 30#5) =
          u.regs.regs 30#5 ∧
        (u.writeReg64 (.gpr 0#5) 0#64).advancePC.mem = u.mem ∧
        (∀ n : BitVec 5, n ≠ 0#5 →
          (u.writeReg64 (.gpr 0#5) 0#64).advancePC.regs.regs n = u.regs.regs n) := fun u =>
      ⟨rfl, rfl, rfl, rfl, rfl, fun n hn =>
        (writeReg64_fr u (.gpr 0#5) 0#64).2.2 n (fun e => hn (by cases e; rfl))⟩
    generalize hv1 : (u₁.writeReg64 (.gpr 0#5) 0#64).advancePC = v₁ at q c5 ⊢
    generalize hv2 : (u₂.writeReg64 (.gpr 0#5) 0#64).advancePC = v₂ at q c6 ⊢
    have w1 := w u₁
    have w2 := w u₂
    rw [hv1] at w1
    rw [hv2] at w2
    obtain ⟨p1, st1, sp1, lr1, me1, rg1⟩ := w1
    obtain ⟨p2, st2, sp2, -, me2, rg2⟩ := w2
    have vpc1 : v₁.pc = pl.base + BitVec.ofNat 64 53044 := by
      rw [p1, A2.pc, BitVec.add_assoc]; congr 1
    have vpc2 : v₂.pc = v₁.pc := by rw [p2, p1, A2.pc, A2.pc2]
    have r1 : v₁.status = .Running := st1.trans A2.r1
    have r2 : v₂.status = .Running := st2.trans A2.r2
    have l1 : v₁.readReg64 (.gpr 30#5) = g.lr := lr1.trans u30
    have l2 : v₂.readReg64 (.gpr 30#5) = g.lr := by
      refine Eq.trans ?_ l1
      exact (q.regs 30#5 (by decide)).symm
    have f1 := fetch1 (ex := ex) hP sEmpty1 (i := .ret (.gpr 30#5)) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) c5
    have f2 := fetch1 (ex := ex) hP sEmpty1 (i := .ret (.gpr 30#5)) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) c6
    rw [← vpc1] at f1
    rw [← vpc1, ← vpc2] at f2
    refine oe_exec hc vpc2.symm q.sp r1 r2 f1 f2 rfl ?_
    show ObsEquiv _ _ _ _ (execInstWithSvc (evalSvc (P pl ex).svc) (.ret (.gpr 30#5)) v₁)
      (execInstWithSvc (evalSvc (P pl ex).svc) (.ret (.gpr 30#5)) v₂)
    have e : ∀ t : State, execInstWithSvc (evalSvc (P pl ex).svc) (.ret (.gpr 30#5)) t =
        t.setPC (t.readReg64 (.gpr 30#5)) := fun t => by simp only [execInstWithSvc]
    rw [e, e]
    have s1 : v₁.sp = g.b + 80#64 := sp1.trans usp1
    have ne0 : ∀ n : BitVec 5, 19 ≤ n.toNat → n ≠ 0#5 := fun n h e => by
      rw [e] at h; exact absurd h (by decide)
    exact D _ _
      ⟨r1, l1, s1, c5, fun n a b => (rg1 n (ne0 n a)).trans (A2.k1 n a b),
        show Dlt _ _ v₁.mem by rw [me1]; exact A2.d1⟩
      ⟨r2, l2, q.sp ▸ s1, c6, fun n a b => (rg2 n (ne0 n a)).trans (A2.k2 n a b),
        show Dlt _ _ v₂.mem by rw [me2]; exact A2.d2⟩
  · simp only [hN, if_false] at A2 ⊢
    generalize ht1 : ({ s₁ with pc := pl.base + BitVec.ofNat 64 48360 } : State) = u₁ at A2 ⊢
    generalize ht2 : ({ s₂ with pc := pl.base + BitVec.ofNat 64 48360 } : State) = u₂ at A2 ⊢
    have usp1 : u₁.sp = g.b + 80#64 := by rw [← ht1]; exact hsp
    have ur : u₁.regs.regs = s₁.regs.regs := by rw [← ht1]
    have mk : ∀ (s : State) (m : Memory), Perms g m → Mono m s.mem → s.sp = g.b + 80#64 →
        chain (fun t => t = runI iPro s ∧ Mono s.mem t.mem ∧ t.sp = g.b ∧
          t.regs.regs = upd (upd (upd (upd s.regs.regs 9#5 (s.regs.regs 1#5 >>> 3)) 16#5
            (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)) 5#5 0xc200000000000000#64 ∧
          Dlt (W g) s.mem t.mem) iPro s := by
      intro s m Pm M hs
      refine chainPro s g.b ?_ O.al ?_ (wr_mono M Pm.stkW (z64 _) (by omega))
        (fun a h => Or.inr (Or.inr (Or.inr h)))
      · rw [hs, BitVec.add_assoc, show (80#64 : BitVec 64) + 0xffffffffffffffb0#64 = 0#64 by
          decide, BitVec.add_zero]
      · have : s.sp &&& 15#64 = 0#64 := by
          rw [hs]
          have a := O.al
          have h16 : ∀ x : BitVec 64, x &&& 15#64 = 0#64 ↔ x.toNat % 16 = 0 := by
            intro x
            rw [← BitVec.toNat_inj, BitVec.toNat_and]
            show x.toNat &&& (2 ^ 4 - 1) = 0 ↔ _
            rw [Nat.and_two_pow_sub_one_eq_mod]
          rw [h16] at a ⊢
          rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl]
          omega
        unfold State.spAligned; rw [this]; rfl
    have c1' := mk u₁ _ O.p1 A2.m1 usp1
    have c2' := mk u₂ _ O.p2 A2.m2 (A2.ag.sp ▸ usp1)
    refine oe_chain2 hc iPro P0 ((checkRun P0 false iPro).getD (P0, false)).1 false
      ((checkRun P0 false iPro).getD (P0, false)).2 u₁ u₂ gPro (by decide +kernel) A2.ag
      (A2.pc.trans A2.pc2.symm) A2.r1 A2.r2 A2.c1 A2.c2
      (fun m j h hm => by
        rw [A2.pc]
        exact fetch_block hP sPro dPro (by decide) (by decide) (by decide +kernel) m j h hm)
      c1' c2' (fun t₁ t₂ q1 q2 q hpc r1 r2 cl1 cl2 hpc' => ?_)
    obtain ⟨et1, mo1, sp1, rg1, dl1⟩ := q1
    obtain ⟨et2, mo2, sp2, -, dl2⟩ := q2
    have tpc : t₁.pc = pl.base + BitVec.ofNat 64 48392 := by
      rw [hpc', A2.pc, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 48360 + 4 * iPro.length = 48392 by decide +kernel]
    rw [ur] at rg1
    have kp : keptOk iPro = true := by decide +kernel
    have k1' : Kp g.r1 t₁ := et1 ▸ kp_run kp A2.k1
    have k2' : Kp g.r2 t₂ := et2 ▸ kp_run kp A2.k2
    have qP : Ag Ph false t₁ t₂ := ag_weaken q (by decide +kernel) (fun h => nomatch h)
    -- `stp x5, xzr, [sp, #0x40]`
    have A3 : At pl ex g Ph 48392 t₁ t₂ := ⟨qP, tpc, hpc ▸ tpc, r1, r2, cl1, cl2,
      A2.m1.trans mo1, A2.m2.trans mo2, A2.d1.trans dl1, A2.d2.trans dl2, k1', k2'⟩
    have stp : ∀ (t : State) (m : Memory), Perms g m → Mono m t.mem → t.sp = g.b →
        ∃ m' : Memory, Mono t.mem m' ∧ Dlt (W g) t.mem m' ∧
          execInstWithSvc (evalSvc (P pl ex).svc)
            (.stp .W64 (.gpr 5#5) .xzr (.Offset .sp 0x40#64)) t = (t.setMem m').advancePC := by
      intro t m Pm M hs
      have w1 : t.mem.canWrite (g.b + 64#64) 8 = true := by
        have := wr_mono M Pm.stkW (show g.b + 64#64 = g.b + BitVec.ofNat 64 64 from rfl)
          (len := 16) (by omega) 0 8 (by omega)
        simpa using this
      have w2 : t.mem.canWrite (g.b + 64#64 + 8#64) 8 = true := by
        have := wr_mono M Pm.stkW (show g.b + 64#64 = g.b + BitVec.ofNat 64 64 from rfl)
          (len := 16) (by omega) 8 8 (by omega)
        exact this
      have stk : ∀ a : BitVec 64, InR (g.b + BitVec.ofNat 64 64) 16 a → W g a := fun a h =>
        Or.inr (Or.inr (Or.inr (inR_sub h (by omega))))
      refine ⟨(t.mem.write64 (g.b + 64#64) (t.readReg64 (.gpr 5#5))).write64 (g.b + 64#64 + 8#64)
        0#64, (mono_write64 _ _ _).trans (mono_write64 _ _ _), ?_, ?_⟩
      · refine Dlt.trans ((dlt_write64 _ _ _).mono fun a h => stk a ?_)
          ((dlt_write64 _ _ _).mono fun a h => stk a ?_)
        · obtain ⟨i, hi, e⟩ := h; exact ⟨i, by omega, e⟩
        · exact inR_sub (k := 8) h (by omega)
      have al := aligned O hs
      simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hs, w1, w2,
        Memory.writeSized, AddrMode.baseReg, State.spAligned, State.readReg, State.readReg64,
        O.al]
    obtain ⟨m1, M1, D1, x1⟩ := stp t₁ _ O.p1 A3.m1 sp1
    obtain ⟨m2, M2, D2, x2⟩ := stp t₂ _ O.p2 A3.m2 sp2
    have leak : leakedValues (.stp .W64 (.gpr 5#5) .xzr (.Offset .sp 0x40#64)) t₁ =
        leakedValues (.stp .W64 (.gpr 5#5) .xzr (.Offset .sp 0x40#64)) t₂ := by
      simp only [leakedValues, addr_ag qP (.Offset .sp 0x40#64) rfl]
    refine oe_one hc hP sStp (i := .stp .W64 (.gpr 5#5) .xzr (.Offset .sp 0x40#64))
      (by decide +kernel) (by decide) (by decide) (by decide +kernel) A3 leak x1 x2
      (fun c7 c8 => ?_)
    have A4 : At pl ex g Ph 48396 (t₁.setMem m1).advancePC (t₂.setMem m2).advancePC := by
      refine ⟨⟨qP.sp, qP.regs, qP.flags⟩, ?_, ?_, r1, r2, c7, c8, A3.m1.trans M1,
        A3.m2.trans M2, A3.d1.trans D1, A3.d2.trans D2, k1', k2'⟩
      · show t₁.pc + 4#64 = _
        rw [tpc, BitVec.add_assoc]; congr 1
      · show t₂.pc + 4#64 = _
        rw [← hpc, tpc, BitVec.add_assoc]; congr 1
    have reg : ∀ r : BitVec 5, (t₁.setMem m1).advancePC.regs.regs r =
        upd (upd (upd (upd s₁.regs.regs 9#5 (s₁.regs.regs 1#5 >>> 3)) 16#5
          (s₁.regs.regs 4#5)) 8#5 (s₁.regs.regs 5#5)) 5#5 0xc200000000000000#64 r := fun r => by
      show t₁.regs.regs r = _
      rw [rg1]
    have asp : (t₁.setMem m1).advancePC.sp = g.b := sp1
    generalize (t₁.setMem m1).advancePC = w₁ at A4 reg asp ⊢
    generalize (t₂.setMem m2).advancePC = w₂ at A4 ⊢
    have n9 : s₁.regs.regs 1#5 >>> 3 = BitVec.ofNat 64 (16 * g.N) := by
      rw [h1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    refine at_head hc O hP D (by omega) A4 asp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [reg]
    · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide),
        upd_ne _ _ (by decide), h0]
    · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide),
        upd_ne _ _ (by decide), h1]
    · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide),
        upd_ne _ _ (by decide), h2]
    · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide),
        upd_ne _ _ (by decide), h3]
    · rw [upd_ne _ _ (by decide), upd_same, h5]
    · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_same, n9]
    · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_same, h4]
    · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), upd_ne _ _ (by decide),
        upd_ne _ _ (by decide), h30]

end

/-! ## The theorem -/

/-- A memory holding the precondition (with any frame) permits what the kernel does. -/
def Has (m : Memory) (P : SepProp) : Prop := ∃ F, m ⊨ P ∗ F

theorem has_left {m : Memory} {P Q : SepProp} (h : Has m (P ∗ Q)) : Has m P := by
  obtain ⟨F, h⟩ := h
  exact ⟨Q ∗ F, Satisfies.of_eq h (by ac_rfl)⟩

theorem has_right {m : Memory} {P Q : SepProp} (h : Has m (P ∗ Q)) : Has m Q := by
  obtain ⟨F, h⟩ := h
  exact ⟨P ∗ F, Satisfies.of_eq h (by ac_rfl)⟩

theorem has_pure {m : Memory} {φ : Prop} {Q : SepProp} (h : Has m (⌜φ⌝ ∗ Q)) : φ ∧ Has m Q := by
  have h2 := has_right h
  obtain ⟨F, h⟩ := h
  have : m ⊨ ⌜φ⌝ ∗ (Q ∗ F) := Satisfies.of_eq h (by ac_rfl)
  exact ⟨(sat_pure_sep.mp this).1, h2⟩

theorem has_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Has m (a ↦ₛ bs)) :
    Rd m a bs.length ∧ Wr m a bs.length := by
  obtain ⟨F, h⟩ := h
  refine ⟨fun k len hk => canRead_slice (readable_of_rw h) k len hk, fun k len hk => ?_⟩
  refine canWrite_of fun i hi => ?_
  have := sat_bytes_read h (k + i) (by omega)
  rw [add_add_ofNat]; exact this.2.1

theorem has_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    (h : Has m (AesGcmDebian.bytesIn ro a bs)) : Rd m a bs.length := by
  obtain ⟨F, h⟩ := h
  exact fun k len hk => canRead_slice (readable_of_bytesIn h) k len hk

theorem has_region {m : Memory} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : Has m (memRegion a n)) : Rd m a n ∧ Wr m a n := by
  obtain ⟨F, h⟩ := h
  have h' := sat_sep_mono h (memRegion_entails_bytes a n hn)
  rw [sepExists_sepConj, sat_sepExists] at h'
  obtain ⟨bs, h'⟩ := h'
  obtain ⟨hl, h''⟩ := has_pure (m := m) (φ := bs.length = n) (Q := a ↦ₛ bs)
    ⟨F, h'⟩
  have := has_rw h''
  rwa [hl] at this

/-- The permissions, from the kernel's precondition. -/
theorem perms_of {m : Memory} {inp out xiP ivP keyP b : BitVec 64} {N : Nat}
    {io : Option Bool} {roK roH : Bool} {ks x o xi ht ivb : List (BitVec 8)}
    (hx : x.length = 16 * N)
    (h : Has m (AesGcmDebianCt.bulkMem inp out xiP ivP keyP
      (io, roK, roH, ks, x, o, xi, ht, ivb)))
    (hs : Has m (memRegion b 80)) :
    Perms ⟨inp, out, xiP, ivP, keyP, b, N, 0, m, m, fun _ => 0, fun _ => 0⟩ m := by
  change Has m (⌜ks.length = 244 ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧
      AesGcmDebianCt.NoSignedWrap inp x.length ∧ o.length = x.length ∧ xi.length = 16 ∧
      ht.length = 192 ∧ ivb.length = 16⌝ ∗ AesGcmDebian.ioPre io inp out x o ∗ (xiP ↦ₛ xi) ∗
    AesGcmDebian.bytesIn roH (xiP + 32#64) ht ∗ (ivP ↦ₛ ivb) ∗
    AesGcmDebian.bytesIn roK keyP ks) at h
  obtain ⟨⟨hks, -, -, -, ho, hxi, hht, hiv⟩, h⟩ := has_pure h
  have hio := has_left h
  have h1 := has_right h
  have hXi := has_left h1
  have h2 := has_right h1
  have hHt := has_left h2
  have h3 := has_right h2
  have hIv := has_left h3
  have hKey := has_right h3
  have io3 : Rd m inp (16 * N) ∧ Rd m out (16 * N) ∧ Wr m out (16 * N) := by
    cases io with
    | none =>
      obtain ⟨e, h1⟩ := has_pure (show Has m (⌜inp = out⌝ ∗ (inp ↦ₛ x)) from hio)
      have := has_rw h1
      rw [hx] at this
      exact ⟨this.1, e ▸ this.1, e ▸ this.2⟩
    | some ro =>
      change Has m (AesGcmDebian.bytesIn ro inp x ∗ (out ↦ₛ o)) at hio
      have a := has_bytesIn (has_left hio)
      have b := has_rw (has_right hio)
      rw [hx] at a
      rw [ho, hx] at b
      exact ⟨a, b.1, b.2⟩
  have hxi' := has_rw hXi
  rw [hxi] at hxi'
  have hiv' := has_rw hIv
  rw [hiv] at hiv'
  have hht' := has_bytesIn hHt
  rw [hht] at hht'
  have hk' := has_bytesIn hKey
  rw [hks] at hk'
  have hstk := has_region (by omega) hs
  refine ⟨io3.1, io3.2.1, io3.2.2, fun k len hk => hk' k len (by omega), ?_, hxi'.1, hxi'.2,
    hiv'.1, hiv'.2, hstk.1, hstk.2⟩
  intro k len h1 h2
  have := hht' (k - 32) len (by omega)
  rwa [show xiP + 32#64 + BitVec.ofNat 64 (k - 32) = xiP + BitVec.ofNat 64 k by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat,
      show 32 + (k - 32) = k by omega]] at this

/-- What the precondition gives of one run: the lengths and the permissions. -/
theorem pre_of {pl : Placement} {s : State} {F : SepProp} {io : Option Bool} {roK roH : Bool}
    {ks x o xi ht ivb : List (BitVec 8)}
    (hp : s.mem ⊨ AesGcmDebianCt.kernelPre pl (io, roK, roH, ks, x, o, xi, ht, ivb) s ∗
      AesGcmDebianCt.lib.dataInit pl ∗ F) :
    (s.readReg64 .x1).toNat = 8 * x.length ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧
      AesGcmDebianCt.NoSignedWrap (s.readReg64 .x0) x.length ∧
      Has s.mem (AesGcmDebianCt.bulkMem (s.readReg64 .x0) (s.readReg64 .x2) (s.readReg64 .x3)
        (s.readReg64 .x4) (s.readReg64 .x5) (io, roK, roH, ks, x, o, xi, ht, ivb)) ∧
      Has s.mem (memRegion (s.sp - 80#64) 80) := by
  have h : Has s.mem (AesGcmDebianCt.kernelPre pl (io, roK, roH, ks, x, o, xi, ht, ivb) s) :=
    ⟨_, hp⟩
  change Has s.mem (⌜(s.readReg64 .x1).toNat = 8 * x.length⌝ ∗
    AesGcmDebianCt.bulkMem (s.readReg64 .x0) (s.readReg64 .x2) (s.readReg64 .x3)
      (s.readReg64 .x4) (s.readReg64 .x5) (io, roK, roH, ks, x, o, xi, ht, ivb) ∗
    memRegion (s.sp - 80#64) 80) at h
  obtain ⟨hlen, h⟩ := has_pure h
  have hb := has_left h
  have hst := has_right h
  have hb' := hb
  change Has s.mem (⌜ks.length = 244 ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧
      AesGcmDebianCt.NoSignedWrap (s.readReg64 .x0) x.length ∧ o.length = x.length ∧
      xi.length = 16 ∧ ht.length = 192 ∧ ivb.length = 16⌝ ∗ _) at hb'
  obtain ⟨⟨-, h16, h36, hw, -⟩, -⟩ := has_pure hb'
  exact ⟨hlen, h16, h36, hw, hb, hst⟩

/-- The kernel's footprint at the return of one run. -/
theorem ret_of {pl : Placement} {c f : State} {F : SepProp} {io : Option Bool} {roK roH : Bool}
    {ks x o xi ht ivb : List (BitVec 8)} {N : Nat} (hN : x.length = 16 * N)
    (hp : c.mem ⊨ AesGcmDebianCt.kernelPre pl (io, roK, roH, ks, x, o, xi, ht, ivb) c ∗
      AesGcmDebianCt.lib.dataInit pl ∗ F)
    (d : Dlt (fun a => InR (c.readReg64 .x2) (16 * N) a ∨ InR (c.readReg64 .x3) 16 a ∨
      InR (c.readReg64 .x4) 16 a ∨ InR (c.sp - 80#64) 80 a) c.mem f.mem) :
    AesGcmDebianCt.kernelRet pl (io, roK, roH, ks, x, o, xi, ht, ivb) c F f := by
  change c.mem ⊨ (⌜(c.readReg64 .x1).toNat = 8 * x.length⌝ ∗
    (⌜ks.length = 244 ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧
        AesGcmDebianCt.NoSignedWrap (c.readReg64 .x0) x.length ∧ o.length = x.length ∧
        xi.length = 16 ∧ ht.length = 192 ∧ ivb.length = 16⌝ ∗
      AesGcmDebian.ioPre io (c.readReg64 .x0) (c.readReg64 .x2) x o ∗
      (c.readReg64 .x3 ↦ₛ xi) ∗ AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗
      (c.readReg64 .x4 ↦ₛ ivb) ∗ AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks) ∗
    memRegion (c.sp - 80#64) 80) ∗ AesGcmDebianCt.lib.dataInit pl ∗ F at hp
  have hp0 : c.mem ⊨ ⌜(c.readReg64 .x1).toNat = 8 * x.length⌝ ∗
      ⌜ks.length = 244 ∧ x.length % 16 = 0 ∧ x.length ≤ 2 ^ 36 ∧
        AesGcmDebianCt.NoSignedWrap (c.readReg64 .x0) x.length ∧ o.length = x.length ∧
        xi.length = 16 ∧ ht.length = 192 ∧ ivb.length = 16⌝ ∗
      (AesGcmDebian.ioPre io (c.readReg64 .x0) (c.readReg64 .x2) x o ∗
        (c.readReg64 .x3 ↦ₛ xi) ∗ AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗
        (c.readReg64 .x4 ↦ₛ ivb) ∗ AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks ∗
        memRegion (c.sp - 80#64) 80 ∗ AesGcmDebianCt.lib.dataInit pl ∗ F) :=
    Satisfies.of_eq hp (by ac_rfl)
  obtain ⟨⟨-, -, -, -, ho, hxi, -, hiv⟩, hp3⟩ := sat_pure_sep.mp (sat_pure_sep.mp hp0).2
  -- the stack frame as bytes
  have hs : c.mem ⊨ memRegion (c.sp - 80#64) 80 ∗
      (AesGcmDebian.ioPre io (c.readReg64 .x0) (c.readReg64 .x2) x o ∗
        (c.readReg64 .x3 ↦ₛ xi) ∗ AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗
        (c.readReg64 .x4 ↦ₛ ivb) ∗ AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks ∗
        AesGcmDebianCt.lib.dataInit pl ∗ F) :=
    Satisfies.of_eq hp3 (by ac_rfl)
  have hs' := sat_sep_mono hs (memRegion_entails_bytes (c.sp - 80#64) 80 (by omega))
  rw [sepExists_sepConj, sat_sepExists] at hs'
  obtain ⟨st, hs'⟩ := hs'
  have hs2 := sat_pure_sep.mp (Satisfies.of_eq hs' (show _ =
    (⌜st.length = 80⌝ ∗ ((c.sp - 80#64) ↦ₛ st) ∗ _) by rw [sepConj_assoc]))
  obtain ⟨hst, hs3⟩ := hs2
  -- the output buffer, in either mode
  have main : ∀ (out0 : List (BitVec 8)) (R : SepProp), out0.length = 16 * N →
      (c.mem ⊨ (c.readReg64 .x2 ↦ₛ out0) ∗ (c.readReg64 .x3 ↦ₛ xi) ∗
        (c.readReg64 .x4 ↦ₛ ivb) ∗ ((c.sp - 80#64) ↦ₛ st) ∗ R) →
      ∃ y xi' ivb' : List (BitVec 8), y.length = 16 * N ∧ xi'.length = 16 ∧ ivb'.length = 16 ∧
        (f.mem ⊨ (c.readReg64 .x2 ↦ₛ y) ∗ (c.readReg64 .x3 ↦ₛ xi') ∗
          (c.readReg64 .x4 ↦ₛ ivb') ∗ memRegion (c.sp - 80#64) 80 ∗ R) := by
    intro out0 R hl h
    obtain ⟨y1, y2, y3, y4, e1, e2, e3, e4, hf⟩ := back4 h d (fun a w => by
      rw [hl, hxi, hiv, hst]; exact w)
    refine ⟨y1, y2, y3, e1.trans hl, e2.trans hxi, e3.trans hiv, ?_⟩
    have l4 : y4.length = 80 := e4.trans hst
    have reg := bytes_entails_memRegion (c.sp - 80#64) y4
    rw [l4] at reg
    have h5 : f.mem ⊨ ((c.sp - 80#64) ↦ₛ y4) ∗ ((c.readReg64 .x2 ↦ₛ y1) ∗
        (c.readReg64 .x3 ↦ₛ y2) ∗ (c.readReg64 .x4 ↦ₛ y3) ∗ R) := Satisfies.of_eq hf (by ac_rfl)
    exact Satisfies.of_eq (sat_sep_mono h5 reg) (by ac_rfl)
  unfold AesGcmDebianCt.kernelRet AesGcmDebianCt.Returns
  cases io with
  | none =>
    change c.mem ⊨ ((c.sp - 80#64) ↦ₛ st) ∗ ((⌜c.readReg64 .x0 = c.readReg64 .x2⌝ ∗
        (c.readReg64 .x0 ↦ₛ x)) ∗
      (c.readReg64 .x3 ↦ₛ xi) ∗ AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗
      (c.readReg64 .x4 ↦ₛ ivb) ∗ AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks ∗
      AesGcmDebianCt.lib.dataInit pl ∗ F) at hs3
    have h4 := sat_pure_sep.mp (Satisfies.of_eq hs3 (show _ =
      (⌜c.readReg64 .x0 = c.readReg64 .x2⌝ ∗ ((c.sp - 80#64) ↦ₛ st) ∗ (c.readReg64 .x0 ↦ₛ x) ∗
        (c.readReg64 .x3 ↦ₛ xi) ∗ AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗
        (c.readReg64 .x4 ↦ₛ ivb) ∗ AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks ∗
        AesGcmDebianCt.lib.dataInit pl ∗ F) by ac_rfl))
    obtain ⟨e, h4⟩ := h4
    obtain ⟨y, xi', ivb', ly, lx, li, hf⟩ := main x
      (AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗
        AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks ∗ AesGcmDebianCt.lib.dataInit pl ∗ F) hN
      (by rw [← e]; exact Satisfies.of_eq h4 (by ac_rfl))
    refine ⟨y, xi', ivb', ly.trans hN.symm, lx, li, ?_⟩
    change f.mem ⊨ (((c.readReg64 .x0 ↦ₛ y) ∗ (c.readReg64 .x3 ↦ₛ xi') ∗
      AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗ (c.readReg64 .x4 ↦ₛ ivb') ∗
      AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks) ∗ memRegion (c.sp - 80#64) 80) ∗
      AesGcmDebianCt.lib.dataInit pl ∗ F
    rw [e]
    exact Satisfies.of_eq hf (by ac_rfl)
  | some ro =>
    change c.mem ⊨ ((c.sp - 80#64) ↦ₛ st) ∗ ((AesGcmDebian.bytesIn ro (c.readReg64 .x0) x ∗
        (c.readReg64 .x2 ↦ₛ o)) ∗
      (c.readReg64 .x3 ↦ₛ xi) ∗ AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗
      (c.readReg64 .x4 ↦ₛ ivb) ∗ AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks ∗
      AesGcmDebianCt.lib.dataInit pl ∗ F) at hs3
    obtain ⟨y, xi', ivb', ly, lx, li, hf⟩ := main o
      (AesGcmDebian.bytesIn ro (c.readReg64 .x0) x ∗
        AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗
        AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks ∗ AesGcmDebianCt.lib.dataInit pl ∗ F)
      (ho.trans hN) (Satisfies.of_eq hs3 (by ac_rfl))
    refine ⟨y, xi', ivb', ly.trans hN.symm, lx, li, ?_⟩
    change f.mem ⊨ (((AesGcmDebian.bytesIn ro (c.readReg64 .x0) x ∗ (c.readReg64 .x2 ↦ₛ y)) ∗
      (c.readReg64 .x3 ↦ₛ xi') ∗
      AesGcmDebian.bytesIn roH (c.readReg64 .x3 + 32#64) ht ∗ (c.readReg64 .x4 ↦ₛ ivb') ∗
      AesGcmDebian.bytesIn roK (c.readReg64 .x5) ks) ∗ memRegion (c.sp - 80#64) 80) ∗
      AesGcmDebianCt.lib.dataInit pl ∗ F
    exact Satisfies.of_eq hf (by ac_rfl)

theorem fn_addr (pl : Placement) :
    AesGcmDebianCt.opensslDebianAesGcmCtLib.fnAddr pl "unroll8_eor3_aes_gcm_enc_256_kernel" =
      pl.base + BitVec.ofNat 64 48352 :=
  fnAddr_of (by unfold AesGcmDebianCt.opensslDebianAesGcmCtText; rfl)

theorem ct_kernel : AesGcmDebianCt.ctPublicCallOk "unroll8_eor3_aes_gcm_enc_256_kernel" 6
    AesGcmDebianCt.kernelPre AesGcmDebianCt.kernelPub AesGcmDebianCt.kernelPost := by
  refine ⟨by unfold AesGcmDebianCt.lib AesGcmDebianCt.opensslDebianAesGcmCtLib; decide +kernel,
    by unfold AesGcmDebianCt.opensslDebianAesGcmCtText; decide +kernel, fun pl externs henv => ?_⟩
  have hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl := henv.1
  intro stop₁ stop₂ hcompat c₁ c₂ x₁ x₂ F₁ F₂ E args _ hp1 hp2 cont
  change ObsEquiv (P pl externs) AesGcmDebianCt.arity stop₁ stop₂ c₁ c₂
  have hc : StopCompat stop₁ stop₂ := hcompat
  obtain ⟨io, roK, roH, ks, x, o, xi, ht, ivb⟩ := x₁
  obtain ⟨io', roK', roH', ks', x', o', xi', ht', ivb'⟩ := x₂
  have ag : Ag P0 false c₁ c₂ := by
    refine ⟨E.sp, fun n hn => ?_, fun h => nomatch h⟩
    by_cases h30 : n = 30#5
    · rw [h30]; exact E.lr
    · refine args n ?_
      have : ∀ m ∈ P0, m ≠ 30#5 → m.toNat < 6 := by decide +kernel
      exact this n hn h30
  have a1 : ∀ n : BitVec 5, n ∈ P0 → c₂.regs.regs n = c₁.regs.regs n := fun n hn =>
    (ag.regs n hn).symm
  have rd : ∀ n : BitVec 5, n ∈ P0 → n ≠ 31#5 → c₂.readReg64 (.gpr n) = c₁.readReg64 (.gpr n) :=
    fun n hn h31 => by
      rw [AesGcmCtFw.readGpr_eq _ _ h31, AesGcmCtFw.readGpr_eq _ _ h31, a1 n hn]
  obtain ⟨l1, h16, h36, hw, hb1, hst1⟩ := pre_of hp1
  obtain ⟨l2, -, -, -, hb2, hst2⟩ := pre_of hp2
  have r0 : c₂.readReg64 .x0 = c₁.readReg64 .x0 := rd 0#5 (by decide) (by decide)
  have r1 : c₂.readReg64 .x1 = c₁.readReg64 .x1 := rd 1#5 (by decide) (by decide)
  have r2 : c₂.readReg64 .x2 = c₁.readReg64 .x2 := rd 2#5 (by decide) (by decide)
  have r3 : c₂.readReg64 .x3 = c₁.readReg64 .x3 := rd 3#5 (by decide) (by decide)
  have r4 : c₂.readReg64 .x4 = c₁.readReg64 .x4 := rd 4#5 (by decide) (by decide)
  have r5 : c₂.readReg64 .x5 = c₁.readReg64 .x5 := rd 5#5 (by decide) (by decide)
  rw [r0, r2, r3, r4, r5] at hb2
  rw [← E.sp] at hst2
  rw [r1, l1] at l2
  have hx' : x'.length = x.length := by omega
  obtain ⟨N, hN⟩ : ∃ N, x.length = 16 * N := ⟨x.length / 16, by omega⟩
  let g : G := ⟨c₁.readReg64 .x0, c₁.readReg64 .x2, c₁.readReg64 .x3, c₁.readReg64 .x4,
    c₁.readReg64 .x5, c₁.sp - 80#64, N, c₁.regs.regs 30#5, c₁.mem, c₂.mem, c₁.regs.regs,
    c₂.regs.regs⟩
  have p1 := perms_of hN hb1 hst1
  have p2 := perms_of (N := N) (hx'.trans hN) hb2 hst2
  have O : GOk g := by
    refine ⟨⟨p1.inR, p1.outR, p1.outW, p1.keyR, p1.tabR, p1.xiR, p1.xiW, p1.ivR, p1.ivW, p1.stkR,
      p1.stkW⟩, ⟨p2.inR, p2.outR, p2.outW, p2.keyR, p2.tabR, p2.xiR, p2.xiW, p2.ivR, p2.ivW,
      p2.stkR, p2.stkW⟩, by show 16 * N ≤ 2 ^ 36; omega, ?_, ?_⟩
    · show (c₁.readReg64 .x0).toInt + 16 * (N : Int) ≤ 2 ^ 63
      have := hw
      unfold AesGcmDebianCt.NoSignedWrap at this
      omega
    · show (c₁.sp - 80#64) &&& 15#64 = 0#64
      have hal : c₁.sp &&& 15#64 = 0#64 := E.al
      have h16 : ∀ y : BitVec 64, y &&& 15#64 = 0#64 ↔ y.toNat % 16 = 0 := by
        intro y
        rw [← BitVec.toNat_inj, BitVec.toNat_and]
        show y.toNat &&& (2 ^ 4 - 1) = 0 ↔ _
        rw [Nat.and_two_pow_sub_one_eq_mod]
      rw [h16] at hal ⊢
      rw [BitVec.toNat_sub, show (80#64 : BitVec 64).toNat = 80 from rfl]
      omega
  have A : At pl externs g P0 48352 c₁ c₂ :=
    ⟨ag, E.pc₁.trans (fn_addr pl), E.pc₂.trans (fn_addr pl), E.run₁, E.run₂, E.code₁, E.code₂,
      Mono.refl _, Mono.refl _, Dlt.refl _ _, Dlt.refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have back : c₁.sp = g.b + 80#64 := by
    show c₁.sp = c₁.sp - 80#64 + 80#64
    rw [BitVec.sub_add_cancel]
  have D : Done pl externs AesGcmDebianCt.arity g stop₁ stop₂ := by
    intro f₁ f₂ o1 o2
    have ret1 : AesGcmDebianCt.Ret pl externs c₁ f₁ :=
      ⟨o1.pc, o1.sp.trans back.symm, o1.run, o1.code, o1.kept⟩
    have ret2 : AesGcmDebianCt.Ret pl externs c₂ f₂ :=
      ⟨o2.pc.trans E.lr, o2.sp.trans (back.symm.trans E.sp), o2.run, o2.code, o2.kept⟩
    have d2 : Dlt (fun a => InR (c₂.readReg64 .x2) (16 * N) a ∨ InR (c₂.readReg64 .x3) 16 a ∨
        InR (c₂.readReg64 .x4) 16 a ∨ InR (c₂.sp - 80#64) 80 a) c₂.mem f₂.mem := by
      rw [r2, r3, r4, ← E.sp]; exact o2.dlt
    exact cont f₁ f₂ ret1 ret2 ⟨ret_of hN hp1 o1.dlt, ret_of (hx'.trans hN) hp2 d2⟩
  refine at_entry hc O hP A back rfl ?_ rfl rfl rfl rfl rfl D
  show c₁.regs.regs 1#5 = BitVec.ofNat 64 (128 * N)
  apply BitVec.eq_of_toNat_eq
  have : (c₁.regs.regs 1#5).toNat = 8 * x.length := l1
  rw [this, BitVec.toNat_ofNat]
  omega

end AesGcmCtKenc
end

theorem solution :
    AesGcmDebianCt.ctPublicCallOk "unroll8_eor3_aes_gcm_enc_256_kernel" 6 AesGcmDebianCt.kernelPre
      AesGcmDebianCt.kernelPub AesGcmDebianCt.kernelPost :=
  AesGcmCtKenc.ct_kernel
