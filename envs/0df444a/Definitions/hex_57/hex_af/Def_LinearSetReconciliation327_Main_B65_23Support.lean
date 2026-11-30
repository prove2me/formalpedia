-- Prove2me | Definitions.hex_57.hex_af.Def_LinearSetReconciliation327_Main_B65_23Support
-- name    : LinearSetReconciliation327_Main_B65_23Support
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T10:05:09.236928+00:00
-- url     : https://prove2.me/theorems/57afd4cd-c973-5164-92df-375700f7c37f
-- title:
--   Theorem 6.5 supporting machine proof B65_23Support
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_2b.hex_d2.Def_LinearSetReconciliation327_Main_B65_18
import Definitions.hex_0d.hex_de.Def_LinearSetReconciliation327_Main_HintCRFrame20261120
import Definitions.hex_a5.hex_b6.Def_LinearSetReconciliation327_Main_TopLevel
set_option autoImplicit false

section S_RowCandidate6520261123
set_option autoImplicit false
namespace LinearSetReconciliation327.Main.Top65
open Finset

noncomputable def rowSyndrome {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (t : ℕ) (ht : t ≤ P.B) :
    Fin (t * P.w) → ZMod 2 :=
  pinBits b fun a => ((α ⟨a.val, a.isLt.trans_le ht⟩)⁻¹ : Fˣ) * P.wordOf b z a.val

private theorem pinBits_word_inj {F : Type} [Field F] [Algebra (ZMod 2) F] {t w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) : Function.Injective (pinBits (t := t) b) := by
  intro s u he
  funext a
  apply b.repr.injective
  ext k
  have hk := congrFun he (finProdFinEquiv (a, k))
  simpa only [pinBits, Equiv.symm_apply_apply] using hk

private theorem support_card_eq {N : ℕ} (x : Fin N → ZMod 2) :
    (support x).card = (binSupp x).card := by
  change ((binSupp x).image Fin.val).card = _
  exact Finset.card_image_of_injective _ Fin.val_injective

private theorem pin_eq_power_support {F : Type} [Field F] [Algebra (ZMod 2) F]
    {N t : ℕ} (ι : ℕ → F) (x : Fin N → ZMod 2) (a : Fin t) :
    pin ι t x a = TopParams.power ι (2 * a.val + 1) (support x) := by
  rw [pin, pinPower_eq_sum_supp]
  change _ = ∑ i ∈ (binSupp x).image Fin.val, ι i ^ (2 * a.val + 1)
  rw [Finset.sum_image (fun _ _ _ _ h => Fin.val_injective h)]

open Classical in
private theorem candidate_filter_mem {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (j : ℕ)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (t : ℕ) (ht : t ≤ P.B)
    {N : ℕ} (x : Fin N → ZMod 2) :
    let good := (range (rowLen P.n P.d j)).powerset.filter fun S =>
      S.card ≤ t ∧ ∀ a : Fin P.B, a.val < t →
        TopParams.power ι (2 * a.val + 1) S = ((α a)⁻¹ : Fˣ) * P.wordOf b z a.val
    support x ∈ good ↔ support x ⊆ range (rowLen P.n P.d j) ∧
      (binSupp x).card ≤ t ∧ pinBits b (pin ι t x) = rowSyndrome P b α z t ht := by
  classical
  dsimp only
  rw [Finset.mem_filter, Finset.mem_powerset, support_card_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hc, hcode⟩
    refine ⟨hc, congrArg (pinBits b) ?_⟩
    funext a
    rw [pin_eq_power_support]
    exact hcode ⟨a.val, a.isLt.trans_le ht⟩ a.isLt
  · rintro ⟨hc, hcode⟩
    refine ⟨hc, fun a ha => ?_⟩
    have h := congrFun (pinBits_word_inj b hcode) (⟨a.val, ha⟩ : Fin t)
    rw [pin_eq_power_support] at h
    exact h

/-- All rows can use the maximum row size as the Pinsketch universe. Its
candidate is admissible exactly when the reported coordinates fit this row. -/
theorem rowCandidate_of_decoderPost {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (j : ℕ)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (t : ℕ) (ht : t ≤ P.B)
    (N : ℕ) (hSize : rowLen P.n P.d j ≤ N)
    (h0 : ∀ a < N, ι a ≠ 0) (hinj : Set.InjOn ι (Set.Iio N)) (s : RAMState)
    (hOut : decoderPost (N := N) b ι (rowSyndrome P b α z t ht) s) :
    (s.regs r2 = 0 → P.cand b ι j α z t = none) ∧
      (s.regs r2 ≠ 0 → ∃ x : Fin N → ZMod 2, (binSupp x).card ≤ t ∧ OutputsSupport s x ∧
        P.cand b ι j α z t =
          if ∀ v ∈ outList s, v < rowLen P.n P.d j then some (support x) else none) := by
  classical
  let valid : Finset (Finset ℕ) := (range (rowLen P.n P.d j)).powerset.filter fun S =>
    S.card ≤ t ∧ ∀ a : Fin P.B, a.val < t →
      TopParams.power ι (2 * a.val + 1) S = ((α a)⁻¹ : Fˣ) * P.wordOf b z a.val
  have hMem (x : Fin N → ZMod 2) : support x ∈ valid ↔ _ :=
    candidate_filter_mem P b ι j α z t ht x
  change (_ → valid.toList.head? = none) ∧ (_ → ∃ x, _ ∧ _ ∧ valid.toList.head? = _)
  have hPreimage (S : Finset ℕ) (hS : S ∈ valid) :
      ∃ x : Fin N → ZMod 2, support x = S ∧
        (binSupp x).card ≤ t ∧ pinBits b (pin ι t x) = rowSyndrome P b α z t ht := by
    have hSub : S ⊆ range (rowLen P.n P.d j) := mem_powerset.mp (mem_filter.mp hS).1
    let x := crInput N S
    have hSupp : support x = S := crInput_support N S (hSub.trans (range_mono hSize))
    have hGood : support x ∈ valid := by rwa [hSupp]
    exact ⟨x, hSupp, ((hMem x).mp hGood).2⟩
  constructor
  · intro hReject
    have hEq : valid = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨x, _, hc, hs⟩ := hPreimage S hS
      exact hOut.2 hReject ⟨x, hc, hs⟩
    simp [hEq]
  · intro hAccept
    obtain ⟨x, hx, hSyn, hSupport⟩ := hOut.1 hAccept
    refine ⟨x, hx, hSupport, ?_⟩
    have hUniq : ∀ S ∈ valid, S = support x := by
      intro S hs
      obtain ⟨u, hu, huCard, huSyn⟩ := hPreimage S hs
      have h := LinearSetReconciliation327.Main.pinsketch_syndrome_recovery
        ι h0 hinj huCard hx (pinBits_word_inj b (huSyn.trans hSyn.symm))
      simpa [h] using hu.symm
    have hList (v : ℕ) : v ∈ outList s ↔ v ∈ support x := by
      rw [hSupport.2 v]
      simp only [support, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hv, hi⟩
        exact ⟨i, hi, hv⟩
      · rintro ⟨i, hi, hv⟩
        exact ⟨i, hv, hi⟩
    by_cases hIn : ∀ v ∈ outList s, v < rowLen P.n P.d j
    · have hSub : support x ⊆ range (rowLen P.n P.d j) := fun v hv =>
        mem_range.mpr (hIn v ((hList v).mpr hv))
      have hEq : valid = {support x} := by
        ext S
        simp only [mem_singleton]
        exact ⟨hUniq S, fun h => h ▸ (hMem x).mpr ⟨hSub, hx, hSyn⟩⟩
      rw [if_pos hIn, hEq]
      simp
    · have hEq : valid = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hS
        have hM : support x ∈ valid := (hUniq S hS) ▸ hS
        exact hIn (fun v hv => mem_range.mp (((hMem x).mp hM).1 ((hList v).mp hv)))
      rw [if_neg hIn, hEq]
      simp

end LinearSetReconciliation327.Main.Top65
#print axioms LinearSetReconciliation327.Main.Top65.rowCandidate_of_decoderPost
end S_RowCandidate6520261123
section S_RecordedList6520261123
set_option autoImplicit false
namespace LinearSetReconciliation327.Main.Top65

def recordedList (m : ℕ→ℕ) (result : ℕ) : List ℕ :=
  (List.range (m (result+1))).map fun i=>m (m result+i)

theorem recordedList_of_update (s : RAMState) (m : ℕ→ℕ) (result : ℕ)
    (hMem:m=Function.update (Function.update (Function.update s.mem result (s.regs r0))
        (result+1) (s.regs r1)) (result+2) (s.regs r2))
    (hAway:result+2<s.regs r0 ∨ s.regs r0+s.regs r1≤result) :
    m result=s.regs r0 ∧ m (result+1)=s.regs r1 ∧ m (result+2)=s.regs r2 ∧
      recordedList m result=outList s := by
  have hp : m result=s.regs r0 := by simp [hMem,Function.update_of_ne (by omega : result≠result+1),Function.update_of_ne (by omega : result≠result+2)]
  have hl : m (result+1)=s.regs r1 := by simp [hMem,Function.update_of_ne (by omega : result+1≠result+2)]
  have hs : m (result+2)=s.regs r2 := by simp [hMem]
  refine ⟨hp,hl,hs,?_⟩
  unfold recordedList outList
  rw [hp,hl]
  apply List.map_congr_left
  intro i hi
  have hlt := List.mem_range.mp hi
  have h0 : s.regs r0+i≠result := by rcases hAway with h|h <;> omega
  have h1 : s.regs r0+i≠result+1 := by rcases hAway with h|h <;> omega
  have h2 : s.regs r0+i≠result+2 := by rcases hAway with h|h <;> omega
  simp [hMem,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2]

theorem recordedList_frame (s : RAMState) (m : ℕ→ℕ) (result a : ℕ)
    (hMem:m=Function.update (Function.update (Function.update s.mem result (s.regs r0))
      (result+1) (s.regs r1)) (result+2) (s.regs r2))
    (ha:a<result ∨ result+2<a) : m a=s.mem a := by
  rw [hMem,Function.update_of_ne (by omega : a≠result+2),
    Function.update_of_ne (by omega : a≠result+1),Function.update_of_ne (by omega : a≠result)]

end LinearSetReconciliation327.Main.Top65
#print axioms LinearSetReconciliation327.Main.Top65.recordedList_of_update
end S_RecordedList6520261123
section S_CREnhanced6520261123
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem crSimulation_returns_frame65 (P source : Program) (E : RAMEnv) (src sourceOut p : RAMState)
    (w file memBase detBase logBase limit N : ℕ) (det : ℕ → ℕ) (base fail ok B : ℕ) (T : ℝ)
    (x : Fin N → ZMod 2)
    (hL : CRSimLayout E w file memBase detBase logBase limit det)
    (hS : CRSimState w file memBase detBase logBase limit src p)
    (hAt : At P base (crSpillCompile source base fail ok))
    (hOutputAt : At P ok crOutputPrepare)
    (hBudget : p.regs 14 = B) (hPc : p.pc = crSpillTarget source.length base fail src.pc)
    (hSource : HaltsWithin source (detEnv w det) T src sourceOut) (hTime : T ≤ (B : ℝ))
    (hOutput : OutputsSupport sourceOut x) :
    Sem P E (crSpillTarget source.length base fail src.pc) (ok + 7) p
      (fun k out => k ≤ 16 * B + 8 ∧ OutputsSupport out x ∧ memBase ≤ out.regs 0 ∧ out.regs 0 + out.regs 1 ≤ memBase + 2^(w+1) ∧ out.regs 6 = p.regs 6 ∧ CRMemFrame file (logBase + limit + 1) p.mem out.mem) := by
  obtain ⟨k, mid, hK, hRun, hOk, hState, hFrame, hMemory⟩ := crSimulation_of_within_frame P source E src sourceOut p
    w file memBase detBase logBase limit det base fail ok B T hL hS hAt hBudget hPc hSource hTime
  have hLogTop : logBase < 2 ^ E.W := by have h := hL.log_word; omega
  have hMemLog : memBase + 2 ^ w < logBase :=
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) (by omega)) memBase).trans_lt hL.mem_before_log
  have hRead : memBase + 2 ^ w < 2 ^ E.W := hMemLog.trans hLogTop
  have hFile : file + 16 ≤ 2 ^ E.W := hL.file_before.trans ((Nat.le_add_right memBase (2 ^ w)).trans hRead.le)
  have hWide : w < E.W := by have h := hL.wide; omega
  have hNo : NoBranch crOutputPrepare := by simp [crOutputPrepare, crSpillLoad, NoBranch, Instr.NoBranchI]
  have hAtMid : At P mid.pc crOutputPrepare := by rw [hOk]; exact hOutputAt
  generalize hPrep : runBlock crOutputPrepare E mid = out
  have hExec : (step P E)^[7] mid = out := by
    have h := iterate_runBlock_of_at P E crOutputPrepare mid hAtMid hNo
    rw [hPrep] at h
    simpa only [crOutputPrepare_length] using h
  have hSpec := crOutputPrepare_spec E mid sourceOut w file memBase hState.view hState.closed
    hWide hState.file_ptr hState.mem_ptr hFile hRead
  rw [hPrep] at hSpec
  obtain ⟨hOutPc, hOutMem, h0, h1, hOutFrame⟩ := hSpec
  have hSupport := crOutputPrepare_support E mid sourceOut w file memBase N x hState.view hState.closed
    hWide hState.file_ptr hState.mem_ptr hFile hRead hOutput
  rw [hPrep] at hSupport
  have hEndPc : out.pc = ok + 7 := by rw [hOutPc, hOk]
  refine ⟨hPc, 7 + k, out, ?_, hEndPc, by omega, hSupport, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_add_apply, hRun, hExec]
  · rw [h0]; omega
  · rw [h0,h1,pow_succ]
    have hA := hState.closed.1 0
    have hB := hState.closed.1 1
    change sourceOut.regs 0 ≤ 2^w at hA
    change sourceOut.regs 1 ≤ 2^w at hB
    omega
  · exact (hOutFrame 6 (by decide) (by decide)).trans (hFrame 6 (by unfold CRSpillStable; decide))
  · rw [hOutMem]
    exact hMemory

theorem crSource_native_returns_frame65 (S : CRSourceBundle) (P : Program) (E : RAMEnv)
    (N t file memBase detBase logBase limit base fail ok : ℕ) (p : RAMState)
    (x : Fin N → ZMod 2) (hN : 1 ≤ N) (ht : t ≤ N)
    (hSupport : (Finset.univ.filter fun i => x i = 1).card ≤ t)
    (hL : CRSimLayout E (S.data N t).W file memBase detBase logBase limit (S.data N t).det)
    (hS : CRSimState (S.data N t).W file memBase detBase logBase limit
      (decoderStart (S.data N t).W ((S.data N t).H x) []) p)
    (hAt : At P base (crSpillCompile S.progDec base fail ok))
    (hOutputAt : At P ok crOutputPrepare)
    (hBudget : p.regs 14 = crSourceSteps S N t)
    (hPc : p.pc = base) :
    Sem P E base (ok + 7) p
      (fun k out => k ≤ 16 * crSourceSteps S N t + 8 ∧ OutputsSupport out x ∧ memBase ≤ out.regs 0 ∧ out.regs 0 + out.regs 1 ≤ memBase + 2^((S.data N t).W+1) ∧ out.regs 6 = p.regs 6 ∧ CRMemFrame file (logBase + limit + 1) p.mem out.mem) := by
  obtain ⟨sourceOut, hRun, hOutput⟩ := (S.spec N t hN ht).2.2.2.2.2 x hSupport
  have hNative := crSimulation_returns_frame65 P S.progDec E
    (decoderStart (S.data N t).W ((S.data N t).H x) []) sourceOut p
    (S.data N t).W file memBase detBase logBase limit N (S.data N t).det
    base fail ok (crSourceSteps S N t)
    (S.K * max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((N : ℝ) + 2))) x
    hL hS hAt hOutputAt hBudget (by simpa only [decoderStart, initState, crSource_entry_zero] using hPc)
    hRun (crSourceSteps_ge S N t) hOutput
  simpa only [decoderStart, initState, crSource_entry_zero] using hNative

theorem crSource_call_returns_frame65 (S : CRSourceBundle) (G : Program) (E : RAMEnv)
    (N t off file memBase detBase logBase metaBase base fail ok : ℕ) (p : RAMState)
    (x : Fin N → ZMod 2) (hN : 1 ≤ N) (ht : t ≤ N)
    (hSupport : (Finset.univ.filter fun i => x i = 1).card ≤ t)
    (hL : CRSimLayout E (S.data N t).W file memBase detBase logBase (crSourceSteps S N t) (S.data N t).det)
    (h6 : p.regs 6 = metaBase) (hSpan : metaBase + 9 < 2 ^ E.W)
    (hHeader : CRCallHeader E metaBase (S.data N t).W (S.data N t).R off file memBase detBase logBase
      (crSourceSteps S N t))
    (hVM : ∀ a, a ≤ 2 ^ ((S.data N t).W + 1) →
      p.mem (memBase + a) = (decoderStart (S.data N t).W ((S.data N t).H x) []).mem a)
    (hInit : At G base crCallInit)
    (hCode : At G (base + 90) (crSpillCompile S.progDec (base + 90) fail ok))
    (hOutput : At G ok crOutputPrepare) (hPc : p.pc = base) :
    Sem G E base (ok + 7) p (fun k out =>
      k ≤ 16 * crSourceSteps S N t + 98 ∧ OutputsSupport out x ∧ memBase ≤ out.regs 0 ∧ out.regs 0 + out.regs 1 ≤ memBase + 2^((S.data N t).W+1) ∧ out.regs 6 = p.regs 6 ∧ CRMemFrame file (logBase + crSourceSteps S N t + 1) p.mem out.mem) := by
  have hSpec := S.spec N t hN ht
  have hw : 0 < (S.data N t).W := by have hh := hSpec.1.1; omega
  have hStart := crCallInit_sem G E p base (S.data N t).W (S.data N t).R off file memBase detBase
    logBase (crSourceSteps S N t) metaBase (S.data N t).det ((S.data N t).H x)
    hInit hPc hw hSpec.2.1 hL h6 hSpan hHeader hVM
  obtain ⟨_, ki, mid, hRunInit, hMidPc, hKi, hState, hBudget, hSix, hInitFrame⟩ := hStart
  have hInitMemory : CRMemFrame file (logBase + crSourceSteps S N t + 1) p.mem mid.mem := by
    intro addr hOutside
    apply hInitFrame addr
    have h1 := hL.file_before
    have h2 := hL.mem_before_log
    have hOrder : file + 16 ≤ logBase :=
      hL.file_before.trans ((Nat.le_add_right memBase _).trans hL.mem_before_log.le)
    rcases hOutside with hBefore | hAfter
    · exact Or.inl hBefore
    · exact Or.inr (by omega)
  have hNative := crSource_native_returns_frame65 S G E N t file memBase detBase logBase
    (crSourceSteps S N t) (base + 90) fail ok mid x hN ht hSupport hL hState hCode hOutput hBudget hMidPc
  obtain ⟨_, kd, out, hRunDecode, hOutPc, hKd, hRecover, hLow, hHigh, hSixOut, hNativeMemory⟩ := hNative
  refine ⟨hPc, kd + ki, out, ?_, hOutPc, by omega, hRecover, hLow, hHigh, hSixOut.trans hSix, crMemFrame_trans hInitMemory hNativeMemory⟩
  rw [Function.iterate_add_apply, hRunInit, hRunDecode]

theorem crSource_input_call_returns_frame65 (S : CRSourceBundle) (G : Program) (E : RAMEnv)
    (N t off file memBase detBase logBase metaBase base fail ok : ℕ) (p : RAMState)
    (x : Fin N → ZMod 2) (hN : 1 ≤ N) (ht : t ≤ N)
    (hSupport : (Finset.univ.filter fun i => x i = 1).card ≤ t)
    (hL : CRSimLayout E (S.data N t).W file memBase detBase logBase (crSourceSteps S N t) (S.data N t).det)
    (h6 : p.regs 6 = metaBase) (hSpan : metaBase + 9 < 2 ^ E.W)
    (hHeader : CRCallHeader E metaBase (S.data N t).W (S.data N t).R off file memBase detBase logBase
      (crSourceSteps S N t))
    (hInputSpan : off + (S.data N t).R < 2 ^ E.W)
    (hBelow : (off + (S.data N t).R) / E.W < memBase)
    (hBits : ∀ i : Fin (S.data N t).R, bitAt p.mem E.W 0 (off + i.val) =
      if (S.data N t).H x i = 1 then 1 else 0)
    (hFresh : ∀ a, a ≤ 2 ^ ((S.data N t).W + 1) → p.mem (memBase + a) = 0)
    (hPrepare : At G base crCallPrepare)
    (hCopy : At G (base + 24) (crCopyInputLoop (base + 24) (base + 41)))
    (hInit : At G (base + 41) crCallInit)
    (hCode : At G (base + 131) (crSpillCompile S.progDec (base + 131) fail ok))
    (hOutput : At G ok crOutputPrepare) (hPc : p.pc = base) :
    Sem G E base (ok + 7) p (fun k out =>
      k ≤ 17 * (S.data N t).R + 16 * crSourceSteps S N t + 124 ∧
      OutputsSupport out x ∧ memBase ≤ out.regs 0 ∧ out.regs 0 + out.regs 1 ≤ memBase + 2^((S.data N t).W+1) ∧ out.regs 6 = p.regs 6 ∧ CRMemFrame file (logBase + crSourceSteps S N t + 1) p.mem out.mem) := by
  have hSpec := S.spec N t hN ht
  have hw : 0 < (S.data N t).W := by have hh := hSpec.1.1; omega
  have hWide : (S.data N t).W < E.W := by have hh := hL.wide; omega
  have hMem : memBase + 2 ^ (S.data N t).W < 2 ^ E.W := by
    have hPow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : (S.data N t).W ≤ (S.data N t).W + 1)
    have hh := hL.mem_before_log
    have hh' := hL.log_word
    omega
  have hPrep := crCallPrepare_spec E p metaBase (S.data N t).W (S.data N t).R off file memBase detBase
    logBase (crSourceSteps S N t) h6 hSpan hHeader
  have hAtP : At G p.pc crCallPrepare := by rw [hPc]; exact hPrepare
  have hRunPrep := iterate_runBlock_of_at G E crCallPrepare p hAtP crCallPrepare_noBranch
  rw [crCallPrepare_length, crCallPrepare_run] at hRunPrep
  have hPcPrep : (crCallPreparedRun E p).pc = base + 24 := by rw [hPrep.1, hPc]
  have hBitsPrep : ∀ i : Fin (S.data N t).R,
      bitAt (crCallPreparedRun E p).mem E.W 0 (off + i.val) =
        if (S.data N t).H x i = 1 then 1 else 0 := by
    rw [hPrep.2.1]
    exact hBits
  have hFreshPrep : ∀ a, a ≤ 2 ^ ((S.data N t).W + 1) → (crCallPreparedRun E p).mem (memBase + a) = 0 := by
    rw [hPrep.2.1]
    exact hFresh
  obtain ⟨mid, hRunCopy, hMidPc, _, _, hVM, hRegs, hCopyFrame⟩ :=
    crCopyInput_full G E (crCallPreparedRun E p) (S.data N t).W (S.data N t).R off memBase
      (base + 24) (base + 41) ((S.data N t).H x) hw hWide hSpec.2.1 hInputSpan hMem hBelow
      hBitsPrep hCopy hPcPrep hPrep.2.2.1 hPrep.2.2.2.2.2.1 hFreshPrep
  have hSix : mid.regs 6 = metaBase :=
    (hRegs 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPrep.2.2.2.2.2.2.1
  have hCode' : At G ((base + 41) + 90) (crSpillCompile S.progDec ((base + 41) + 90) fail ok) := by
    simpa only [Nat.add_assoc] using hCode
  have hBeforeMemory : CRMemFrame file (logBase + crSourceSteps S N t + 1) p.mem mid.mem := by
    intro addr hOutside
    have h1 := hL.file_before
    have h2 := hL.mem_before_log
    have hCopyOutside : addr < memBase ∨ memBase + 2 ^ ((S.data N t).W + 1) < addr := by
      rcases hOutside with hBefore | hAfter
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact (hCopyFrame addr hCopyOutside).trans (congrFun hPrep.2.1 addr)
  have hNative := crSource_call_returns_frame65 S G E N t off file memBase detBase logBase metaBase
    (base + 41) fail ok mid x hN ht hSupport hL hSix hSpan hHeader hVM hInit hCode' hOutput hMidPc
  obtain ⟨_, kd, out, hRunNative, hOutPc, hKd, hRecover, hLow, hHigh, hSixOut, hNativeMemory⟩ := hNative
  refine ⟨hPc, (kd + (17 * (S.data N t).R + 2)) + 24, out, ?_, hOutPc,
    by omega, hRecover, hLow, hHigh, hSixOut.trans (hSix.trans h6.symm), crMemFrame_trans hBeforeMemory hNativeMemory⟩
  rw [Function.iterate_add_apply, hRunPrep, Function.iterate_add_apply, hRunCopy, hRunNative]


end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.crSource_input_call_returns_frame65
end S_CREnhanced6520261123


