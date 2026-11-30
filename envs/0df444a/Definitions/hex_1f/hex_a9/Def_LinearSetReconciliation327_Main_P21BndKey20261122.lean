-- Prove2me | Definitions.hex_1f.hex_a9.Def_LinearSetReconciliation327_Main_P21BndKey20261122
-- name    : LinearSetReconciliation327_Main_P21BndKey20261122
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-22T05:45:20.652276+00:00
-- url     : https://prove2.me/theorems/1fa926f8-95d9-47c5-b05e-c6ce5861f737
-- title:
--   Proposition 2.1's key-solver stage at a memory that is zero only inside the decoder's workspace (bounded-zero key solver, row-loop interface)
-- statement:
--   **The key-solver stage of Proposition 2.1, weakened to a *bounded* zero hypothesis.**  Write
--   $\mathsf{decoderSavedBase}(t)=128+3t$, $\mathsf{decoderCapacity}(t)=4t+2$,
--   $\mathsf{decoderLength}(t)=2t+1$ and $\mathsf{decoderAllocEnd}(t)=8t^2+44t+144$.
--
--   The published key-solver contract `pinsketch_decoder_key_solver` starts the 960-instruction stage
--   `keySolverProcedure` at a memory satisfying the **unbounded** tail hypothesis
--   `∀ addr, decoderSavedBase t + 2t ≤ addr → m addr = 0`.  Theorem 6.5's row loop cannot supply that:
--   it runs the decoder $d$ times in one memory, and after iteration $j$ the row-$j$ bitmap sits *above*
--   2.1's scratch.  What its clearing pass `clearFull 0 (decoderAllocEnd t)` gives is zero only on
--   $[0,\mathsf{decoderAllocEnd}(t))$.
--
--   This bundle re-derives the stage at the bounded hypothesis
--   `∀ addr, decoderSavedBase t + 2t ≤ addr → addr < decoderAllocEnd t → m addr = 0`.  In the same
--   $(34\,\mathsf{cap} + (48\,\mathsf{len}+187)\mathsf{len}+289)\mathsf{len} + 12\,\mathsf{cap} + 385$
--   steps the stage reaches a memory `m'` with `KeyReady b E t N e m'` — exactly the conclusion of the
--   published contract — and it carries the row-loop frame `MemoryFrame (solverInitWritable t) m m'`,
--   i.e. it touches only $\mathsf{solverInitWritable}(t)$, which is contained in
--   $[0,\mathsf{decoderAllocEnd}(t))$.
--
--   **Why the weakening is sound.**  Every address the stage reads from the ambient memory lies below
--   $\mathsf{decoderAllocEnd}(t)$: the saved syndrome block
--   $[\mathsf{decoderSavedBase}(t),\mathsf{decoderSavedBase}(t)+4t+2)$ and the eight row blocks
--   $\mathsf{decoderRowBase}(t,k)+[0,4t+2)$ for $k\le 7$, and
--   $\mathsf{decoderRowBase}(t,k)=128+5t+k(4t+2)$; the two layout estimates
--   $128+3t+j<8t^2+44t+144$ (for $j<4t+2$) and
--   $128+5t+8(4t+2)\le 8t^2+44t+144$ are the only arithmetic content, and they are proved over the two
--   variables $t,k$ alone (the project has measured 18–29 s `nlinarith` explosions in the key solver's
--   40-hypothesis context, so the polynomial facts are stated as standalone lemmas).
--
--   **Formalization note.**  Skeleton subtraction, done by subtracting the published skeleton: of the 159
--   declarations of the accepted key-solver module, **116 are byte-identical** to declarations already
--   published in `Definitions.Def_…_DecoderLemmas` (checked mechanically: 116 identical, 0 differing) and
--   are therefore *imported*, not copied.  Seven declarations extend an existing namespace
--   (`PadeRows.counter_update`, `NoBranch.append_blocks`, `MetadataExpr.noBranch`, `MetadataExpr.spec`,
--   `DecoderMetadata.of_preserved`, `PolynomialStored.zero_to_X_pow`, `RootConstants.after_pade`); they are
--   emitted at `LinearSetReconciliation327.Main` level because a dotted declaration inside a sub-namespace
--   would land at `…P21Bnd.PadeRows.counter_update` and the dot notation `hr.counter_update` would not
--   find it.  The 36 genuinely new declarations live in the sub-namespace
--   `LinearSetReconciliation327.Main.P21Bnd`, which keeps the bundle importable together with
--   `DecoderLemmas`.  The bundle is fully proved — `#print axioms` reports
--   `[propext, Classical.choice, Quot.sound]`, no `sorryAx` — and compiles in 12 s under
--   `autoImplicit false`.
-- source:
--   arXiv:2611.11409 (Tianren Liu, Rui Xu, Tong Yang, Kangyang Zhou, *Linear Set Reconciliation with O(d) Additive Redundancy*), Proposition 2.1 (the base-relative decoder) and Theorem 6.5 (the row loop); the verified development of the project (`Solutions/Sol_proposition_2_1.lean`, the accepted proof of `pinsketch_decoder_key_solver`), whose unbounded tail hypothesis is replaced here by the bounded one the row loop can supply.

import Mathlib
import Definitions.hex_4c.hex_79.Def_LinearSetReconciliation327_Main_DecoderLemmas

/-!
# The key-solver stage at a memory that is zero only inside the decoder's scratch

Proposition 2.1's key solver (`keySolverProcedure`, 960 instructions) is the one decoder stage whose
published contract still consumes an *unbounded* zero hypothesis,

  `hTail : ∀ addr, decoderSavedBase t + 2 * t ≤ addr → m addr = 0`,

while Theorem 6.5's row loop can only supply zeros on the decoder's own scratch
`[0, decoderAllocEnd t)`.  This bundle re-derives the stage at

  `hTailB : ∀ addr, decoderSavedBase t + 2 * t ≤ addr → addr < decoderAllocEnd t → m addr = 0`

and, like the bounded read stage, concludes the row-loop frame
`MemoryFrame (solverInitWritable t) m m'` with `solverInitWritable t ⊆ [0, decoderAllocEnd t)`.

Only five facts are new; everything else is the published development:

* `savedCapBoundB`, `rowBoundB` — the two layout estimates (linear, `omega`);
* `saved_rows_zeroB` — the first eight syndrome rows end inside the scratch;
* `solverInitializationProcedure_spec` — the initialization block, re-proved at `hTailB`;
* `pinsketch_decoder_key_solverB` — the stage itself.

The remaining 116 declarations of the accepted key-solver skeleton are **byte-identical** to ones
already published in `Definitions.Def_…_DecoderLemmas` and are therefore imported, not copied; the 7
namespace-extending lemmas (`PadeRows.counter_update`, `NoBranch.append_blocks`, …) are emitted at
`LinearSetReconciliation327.Main` level because dot notation cannot reach into `P21Bnd`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped ENNReal
open Finset Polynomial

namespace LinearSetReconciliation327.Main

namespace P21Bnd
end P21Bnd

open LinearSetReconciliation327.Main.P21Bnd

namespace P21Bnd

section FieldFacts

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

end FieldFacts

section PowerSums

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

variable {N : ℕ}

end PowerSums

@[simp] theorem noBranch_append (a b : List Instr) : NoBranch (a ++ b) ↔ NoBranch a ∧ NoBranch b := by
  induction a with
  | nil => simp
  | cons i t ih => simp [ih, and_assoc]

section Enc

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}

end Enc

section Tables

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}

end Tables

section ReadInt

end ReadInt

section ReadLoop

end ReadLoop

section ProgramAt

end ProgramAt

section ReadSpec

end ReadSpec

section ReadStmt

end ReadStmt

section Bounds

end Bounds

section Prologue

end Prologue

section ReadAssembly

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

end ReadAssembly

section Expand

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

end Expand

section ExpandStd

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

end ExpandStd

theorem divisionCount_spec (E : RAMEnv) (s : RAMState) (a d : ℕ)
    (hmeta : (95 : ℕ) < 2 ^ E.W) (ha : a < 2 ^ E.W) (hd : d ≤ a)
    (hm95 : s.mem 95 = a) (hm69 : s.mem 69 = d) :
    runBlock divisionCountCode E s = boundaryState (s.pc + 26) (Function.update s.mem 71 (a - d)) := by
  have hsmall : ∀ i ≤ 95, i % 2 ^ E.W = i := by
    intro i hi
    exact Nat.mod_eq_of_lt (by omega)
  have hsub : (a + 2 ^ E.W - d) % 2 ^ E.W = a - d := by
    rw [show a + 2 ^ E.W - d = (a - d) + 2 ^ E.W by omega]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show a - d < 2 ^ E.W by omega)]
  rw [divisionCountCode, runBlock_append, zeroRegs_spec]
  apply ramState_eq_of
  · have hp := runBlock_pc divisionCountCode E s (by
      simp [divisionCountCode, metaReadCode, metaStoreCode, zeroRegsCode])
    rw [divisionCountCode, runBlock_append, zeroRegs_spec] at hp
    change _ = s.pc + 26 at hp
    exact hp
  · simp [runBlock_append, metaRead_spec, metaStore_spec, runBlock_cons, runBlock_nil,
      execInstr, hsmall, hm95, hm69, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (show d < 2 ^ E.W by omega), hsub, boundaryState]
  · intro _; rfl

/-- Refinement of one full extended-Euclidean step, including physical row
exchange and a frame suitable for the enclosing counted loop. -/
theorem padeQuotient_spec {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ)
    (P : Program) (E : RAMEnv) (pc RB UB DB CB L cap : ℕ)
    (e : ℕ → F) (s : PadeState F) (m : ℕ → ℕ)
    (hAt : At P pc (Stmt.compile padeQuotientProcedure pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (ht : 1 ≤ t) (hL : L = 2 * t + 1) (hcap : cap = 2 * L)
    (hrows : PadeRows b E RB UB DB CB L cap m s) (hinv : PadeInv e t s)
    (hgo : t ≤ s.rem.natDegree) (hscan : m 95 = s.rem.natDegree + 1) :
    Sem P E pc (pc + 409) (boundaryState pc m)
      (fun k z => k ≤ 17 * cap + (48 * L + 187) * L + 164 ∧
        ∃ m' : ℕ → ℕ, z = boundaryState (pc + 409) m' ∧
          PadeRows b E DB CB RB UB L cap m' (padeNext s) ∧
          MemoryFrame (padeWritable RB UB DB CB cap) m m') := by
  let n := s.prevR.natDegree + 1 - s.rem.natDegree
  let m1 := Function.update (Function.update m 69 s.rem.natDegree) 70 (enc b s.rem.leadingCoeff⁻¹)
  let m2 := Function.update (Function.update m1 64 RB) 66 cap
  let m3 := Function.update m2 95 (degreeScan s.prevR cap)
  let m4 := Function.update m3 71 n
  have hdegR : s.prevR.natDegree < L := by have h := hinv.balance; omega
  have hdegD : s.rem.natDegree < L := by have h := hinv.rem_small; omega
  have hdegC : s.curC.natDegree < L := by have h := hinv.balance; omega
  have hdegU : s.prevC.natDegree < L := by have h := hinv.prev_small; omega
  have hnL : n ≤ L := by dsimp [n]; omega
  have hncap : n + L ≤ cap := by omega
  have hRbound : s.prevR.natDegree < s.rem.natDegree + n := by
    dsimp [n]
    have h := hinv.rem_small
    omega
  have hwidth : (95 : ℕ) < 2 ^ E.W := by
    have hp : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := by
      rw [hW]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le (by norm_num : (95 : ℕ) < 2 ^ 8) hp
  have hcapWord : cap < 2 ^ E.W := by have h := hrows.layout.Rlow; have h' := hrows.Rword; omega
  have hBword : RB < 2 ^ E.W := by have h := hrows.Rword; omega
  have hmf1 : MemoryFrame padeScratch m m1 :=
    MemoryFrame.trans (MemoryFrame.update_allowed padeScratch m 69 _ (by simp [padeScratch]))
      (MemoryFrame.update_allowed padeScratch _ 70 _ (by simp [padeScratch]))
  have hmf2 : MemoryFrame padeScratch m1 m2 :=
    MemoryFrame.trans (MemoryFrame.update_allowed padeScratch m1 64 _ (by simp [padeScratch]))
      (MemoryFrame.update_allowed padeScratch _ 66 _ (by simp [padeScratch]))
  have hmf3 : MemoryFrame padeScratch m2 m3 :=
    MemoryFrame.update_allowed padeScratch m2 95 _ (by simp [padeScratch])
  have hmf4 : MemoryFrame padeScratch m3 m4 :=
    MemoryFrame.update_allowed padeScratch m3 71 _ (by simp [padeScratch])
  have hr1 := hrows.of_scratch hmf1
  have hr2 := hr1.of_scratch hmf2
  have hr3 := hr2.of_scratch hmf3
  have hr4 := hr3.of_scratch hmf4
  have hscanR : degreeScan s.prevR cap = s.prevR.natDegree + 1 :=
    degreeScan_eq s.prevR hinv.prev_ne cap (by omega)
  obtain ⟨hInvAt, hRest1⟩ := At.seqStmt hAt
  obtain ⟨hSetupAt, hRest2⟩ := At.seqStmt hRest1
  obtain ⟨hScanAt, hRest3⟩ := At.seqStmt hRest2
  obtain ⟨hCountAt, hRest4⟩ := At.seqStmt hRest3
  obtain ⟨hDivAt, hSwapAt⟩ := At.seqStmt hRest4
  have hInv : Sem P E pc (pc + 39) (boundaryState pc m)
      (fun k z => k ≤ 39 ∧ z = boundaryState (pc + 39) m1) := by
    exact Sem.boundary_block P E pc cacheDivisorCode m m1 hInvAt
      (by simp [cacheDivisorCode, cacheDivisorReadCode, metaReadCode, metaStoreCode, fieldInvCode, zeroRegsCode])
      (cacheDivisor_spec b ι t N E _ s.rem DB cap hrows.layout.Dlow hw hW hdet
        (by have h := hrows.Dword; omega) (by omega) (by omega) hrows.rem hscan hrows.ptr74 hrows.dimension)
  have hSetup : Sem P E (pc + 39) (pc + 67) (boundaryState (pc + 39) m1)
      (fun k z => k ≤ 28 ∧ z = boundaryState (pc + 67) m2) := by
    exact Sem.boundary_block P E _ (scanSetupCode 72) m1 m2 hSetupAt
      (by simp [scanSetupCode, metaReadCode, metaStoreCode, zeroRegsCode])
      (scanSetup_spec E _ 72 RB cap (by omega) (by omega) hBword hcapWord hr1.ptr72 hr1.capacity)
  have hwe : w ≤ E.W := by omega
  have hScan := scanProcedure_spec b P E (pc + 67) RB cap s.prevR m2 hScanAt hwidth hwe
    hBword hcapWord hrows.Rword hr2.prevR (by simp [m2]) (by simp [m2])
  have hCount : Sem P E (pc + 109) (pc + 135) (boundaryState (pc + 109) m3)
      (fun k z => k ≤ 26 ∧ z = boundaryState (pc + 135) m4) := by
    exact Sem.boundary_block P E _ divisionCountCode m3 m4 hCountAt
      (by simp [divisionCountCode, metaReadCode, metaStoreCode, zeroRegsCode])
      (divisionCount_spec E _ (s.prevR.natDegree + 1) s.rem.natDegree hwidth (by omega)
        (by have h := hinv.rem_small; omega) (by simp [boundaryState, m3, hscanR]) (by simp [boundaryState, m3, m2, m1]))
  have hc4 : RowCache b s.rem RB UB DB CB L m4 n :=
    ⟨by simp [m4, m3, m2, m1], by simp [m4, m3, m2, m1], by simp [m4],
      hr4.ptr72, hr4.ptr73, hr4.ptr74, hr4.ptr75, hr4.length, hr4.dimension⟩
  have hDiv := longDivProcedure_spec b ι t N P E (pc + 135) RB UB DB CB L cap n
    s.prevR s.prevC s.rem s.curC m4 hDivAt hw hW hdet hrows.layout hncap
    hrows.Rword hrows.Uword hrows.Dword hrows.Cword (by omega) hdegD hdegC
    hr4.prevR hr4.prevC hr4.rem hr4.curC hc4 hRbound
  obtain ⟨_, kd, zd, hrunD, hpcD, hcostD, m5, hzD, hc5, hf5, hRm5, hUm5, hDm5, hCm5⟩ := hDiv
  have hDivExact : Sem P E (pc + 135) (pc + 369) (boundaryState (pc + 135) m4)
      (fun k z => k ≤ (48 * L + 187) * L + 4 ∧ z = boundaryState (pc + 369) m5) := by
    refine ⟨rfl, kd, zd, hrunD, hpcD, ?_, hzD⟩
    exact le_trans hcostD (by
      have hmul := Nat.mul_le_mul_left (48 * L + 187) hnL
      first | omega | nlinarith)
  let m6 := swapRowMemory m5 RB UB DB CB
  have hSwap : Sem P E (pc + 369) (pc + 409) (boundaryState (pc + 369) m5)
      (fun k z => k ≤ 40 ∧ z = boundaryState (pc + 409) m6) := by
    exact Sem.boundary_block P E _ swapRowsCode m5 m6 hSwapAt
      (by simp [swapRowsCode, metaReadCode, metaStoreCode, zeroRegsCode])
      (swapRows_spec E _ RB UB DB CB (by omega)
        (by have h := hrows.Rword; omega) (by have h := hrows.Uword; omega)
        (by have h := hrows.Dword; omega) (by have h := hrows.Cword; omega)
        hc5.prevR hc5.prevC hc5.curR hc5.curC)
  have hm6f : MemoryFrame (fun addr => addr < 128) m5 m6 := by
    apply MemoryFrame.trans (MemoryFrame.trans (MemoryFrame.trans
      (MemoryFrame.meta_update m5 72 DB (by norm_num))
      (MemoryFrame.meta_update _ 73 CB (by norm_num)))
      (MemoryFrame.meta_update _ 74 RB (by norm_num)))
      (MemoryFrame.meta_update _ 75 UB (by norm_num))
  have hcap5 : m5 81 = cap := by
    rw [hf5 81 (by dsimp [divisionWritable]; have h := hrows.layout.Rlow; have h' := hrows.layout.Ulow; omega)]
    exact hr4.capacity
  have hr6 : PadeRows b E DB CB RB UB L cap m6 (padeNext s) := by
    refine ⟨hrows.layout.swap, hrows.Dword, hrows.Cword, hrows.Rword, hrows.Uword,
      hDm5.of_metaFrame hrows.layout.Dlow hm6f, hCm5.of_metaFrame hrows.layout.Clow hm6f,
      hRm5.of_metaFrame hrows.layout.Rlow hm6f, hUm5.of_metaFrame hrows.layout.Ulow hm6f,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [m6, swapRowMemory]
    · simp [m6, swapRowMemory]
    · simp [m6, swapRowMemory]
    · simp [m6, swapRowMemory]
    · simpa [m6, swapRowMemory] using hc5.length
    · simpa [m6, swapRowMemory] using hc5.dim
    · simpa [m6, swapRowMemory] using hcap5
  have hScratchIncl : ∀ addr, padeScratch addr → padeWritable RB UB DB CB cap addr := by
    intro addr ha
    dsimp [padeScratch] at ha
    dsimp [padeWritable]
    omega
  have hf04 : MemoryFrame (padeWritable RB UB DB CB cap) m m4 :=
    (MemoryFrame.trans (MemoryFrame.trans (MemoryFrame.trans hmf1 hmf2) hmf3) hmf4).mono hScratchIncl
  have hf45 := hf5.mono (divisionWritable_le_pade RB UB DB CB cap)
  have hf56 : MemoryFrame (padeWritable RB UB DB CB cap) m5 m6 := by
    apply MemoryFrame.trans (MemoryFrame.trans (MemoryFrame.trans
      (MemoryFrame.update_allowed _ m5 72 DB (by simp [padeWritable]))
      (MemoryFrame.update_allowed _ _ 73 CB (by simp [padeWritable])))
      (MemoryFrame.update_allowed _ _ 74 RB (by simp [padeWritable])))
      (MemoryFrame.update_allowed _ _ 75 UB (by simp [padeWritable]))
  have hFull := Sem.seq_bound hInv (fun z _ hz => by
    subst z
    exact Sem.seq_bound hSetup (fun z _ hz => by
      subst z
      exact Sem.seq_bound hScan (fun z _ hz => by
        subst z
        exact Sem.seq_bound hCount (fun z _ hz => by
          subst z
          exact Sem.seq_bound hDivExact (fun z _ hz => by subst z; exact hSwap)))))
  refine Sem.mono hFull ?_
  intro k z hQ
  exact ⟨by omega, m6, hQ.2, hr6, MemoryFrame.trans (MemoryFrame.trans hf04 hf45) hf56⟩

theorem padeInv_tick {F : Type} [Field F] [Algebra (ZMod 2) F]
    {e : ℕ → F} {t : ℕ} {s : PadeState F} (ht : 1 ≤ t) (h : PadeInv e t s) :
    PadeInv e t (padeTick t s) := by
  by_cases hs : s.rem.natDegree < t
  · simpa only [padeTick, if_pos hs] using h
  · simpa only [padeTick, if_neg hs] using padeInv_next ht h (by omega)

theorem padeTestLoad_spec (E : RAMEnv) (pc : ℕ) (m : ℕ → ℕ) (t d : ℕ)
    (hmeta : (95 : ℕ) < 2 ^ E.W) (ht : t < 2 ^ E.W) (hd : d < 2 ^ E.W)
    (hm80 : m 80 = t) (hm95 : m 95 = d) :
    runBlock padeTestLoadCode E (boundaryState pc m) = padeTestState (pc + 6) m t d := by
  rw [padeTestLoadCode, runBlock_append, metaRead_spec E _ r0 80 (by decide),
    metaRead_spec E _ r1 95 (by decide)]
  have h80 : (80 : ℕ) % 2 ^ E.W = 80 := Nat.mod_eq_of_lt (by omega)
  have h95 : (95 : ℕ) % 2 ^ E.W = 95 := Nat.mod_eq_of_lt hmeta
  apply ramState_eq_of
  · rfl
  · rfl
  · intro r
    fin_cases r <;> simp [boundaryState, padeTestState, h80, h95, hm80, hm95,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hd]

/-- Select either a real quotient step or an idle step, returning the exact
abstract padded transition and preserving all non-workspace memory. -/
theorem padeSelect_spec {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ)
    (P : Program) (E : RAMEnv) (pc RB UB DB CB L cap : ℕ)
    (e : ℕ → F) (s : PadeState F) (m : ℕ → ℕ)
    (hAt : At P pc (Stmt.compile padeSelectStmt pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (ht : 1 ≤ t) (hL : L = 2 * t + 1) (hcap : cap = 2 * L)
    (hrows : PadeRows b E RB UB DB CB L cap m s) (hinv : PadeInv e t s)
    (hm80 : m 80 = t) (hm95 : m 95 = degreeScan s.rem cap) :
    Sem P E pc (pc + 451) (boundaryState pc m)
      (fun k z => k ≤ 17 * cap + (48 * L + 187) * L + 189 ∧
        ∃ m', z = boundaryState (pc + 451) m' ∧
          PadeAdvance b E RB UB DB CB L cap m m' (padeTick t s)) := by
  have hwidth : (95 : ℕ) < 2 ^ E.W := by
    have hp : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := by
      rw [hW]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le (by norm_num : (95 : ℕ) < 2 ^ 8) hp
  have hcapWord : cap < 2 ^ E.W := by have h := hrows.layout.Rlow; have h' := hrows.Rword; omega
  have hdegR : s.prevR.natDegree < L := by have h := hinv.balance; omega
  have hdegD : s.rem.natDegree < cap := by have h := hinv.rem_small; omega
  have htWord : t < 2 ^ E.W := by omega
  have hdWord : degreeScan s.rem cap < 2 ^ E.W := lt_of_le_of_lt (degreeScan_le _ _) hcapWord
  obtain ⟨hLoadAt, hSelectAt⟩ := At.seqStmt hAt
  obtain ⟨_, _, hTrueAt, _, hFalseAt, _⟩ := at_ite hSelectAt
  obtain ⟨hZeroAt, hQuotAt⟩ := At.seqStmt hTrueAt
  have hLoad : Sem P E pc (pc + 6) (boundaryState pc m)
      (fun k z => k ≤ 6 ∧ z = padeTestState (pc + 6) m t (degreeScan s.rem cap)) := by
    refine Sem.mono (Sem.block P E pc padeTestLoadCode _ hLoadAt
      (by simp [padeTestLoadCode, metaReadCode]) rfl) ?_
    intro k z hQ
    obtain ⟨hk, hz⟩ := hQ
    exact ⟨by change k = 6 at hk; omega,
      hz.trans (padeTestLoad_spec E pc m t (degreeScan s.rem cap) hwidth htWord hdWord hm80 hm95)⟩
  let z0 := padeTestState (pc + 6) m t (degreeScan s.rem cap)
  let c : Cond := .lt r15 r0 r1
  have htest : c.eval z0 ↔ t ≤ s.rem.natDegree := by
    change (t < degreeScan s.rem cap) ↔ _
    exact padeScan_go t cap s.rem ht hdegD
  have hIf : Sem P E (pc + 6) (pc + 451) z0
      (fun k z => k ≤ 17 * cap + (48 * L + 187) * L + 183 ∧
        ∃ m', z = boundaryState (pc + 451) m' ∧
          PadeAdvance b E RB UB DB CB L cap m m' (padeTick t s)) := by
    apply Sem.ite P E (pc + 6) c (.seq (.code zeroRegsCode) padeQuotientProcedure) (.code zeroRegsCode)
      z0 _ hSelectAt (by omega) rfl
    · intro hgo
      have hg : t ≤ s.rem.natDegree := htest.mp hgo
      have hne : s.rem ≠ 0 := by intro hz; simp [hz] at hg; omega
      have hscan : m 95 = s.rem.natDegree + 1 := by
        rw [hm95, degreeScan_eq s.rem hne cap hdegD]
      have hZero : Sem P E (pc + 8) (pc + 24)
          { runBlock c.code E z0 with pc := pc + 8 }
          (fun k z => k ≤ 16 ∧ z = boundaryState (pc + 24) m) := by
        refine Sem.mono (Sem.block P E _ zeroRegsCode _ hZeroAt (by simp [zeroRegsCode]) rfl) ?_
        intro k z hQ
        obtain ⟨hk, hz⟩ := hQ
        refine ⟨by change k = 16 at hk; omega, ?_⟩
        rw [hz, zeroRegs_spec]
        rfl
      have hQuot := padeQuotient_spec b ι t N P E (pc + 24) RB UB DB CB L cap e s m hQuotAt
        hw hW hdet ht hL hcap hrows hinv hg hscan
      have hTrue := Sem.seq_bound hZero (fun z _ hz => by subst z; exact hQuot)
      refine Sem.mono hTrue ?_
      intro k z hQ
      obtain ⟨hk, m', hz, hr, hf⟩ := hQ
      refine ⟨by change 1 + 1 + k + 1 ≤ _; omega, m', ?_, DB, CB, RB, UB, ?_, hf, ?_⟩
      · rw [hz]; rfl
      · simpa only [padeTick, if_neg (by omega : ¬ s.rem.natDegree < t)] using hr
      · exact padeWritable_swap RB UB DB CB cap
    · intro hstop
      have hs : s.rem.natDegree < t := by have h := (not_congr htest).mp hstop; omega
      have hZero : Sem P E (pc + 434) (pc + 450)
          { runBlock c.code E z0 with pc := pc + 434 }
          (fun k z => k ≤ 16 ∧ z = boundaryState (pc + 450) m) := by
        refine Sem.mono (Sem.block P E _ zeroRegsCode _ hFalseAt (by simp [zeroRegsCode]) rfl) ?_
        intro k z hQ
        obtain ⟨hk, hz⟩ := hQ
        refine ⟨by change k = 16 at hk; omega, ?_⟩
        rw [hz, zeroRegs_spec]
        rfl
      refine Sem.mono hZero ?_
      intro k z hQ
      obtain ⟨hk, hz⟩ := hQ
      refine ⟨by change 1 + 1 + k + 1 ≤ _; omega, m, ?_, RB, UB, DB, CB, ?_, ?_, ?_⟩
      · rw [hz]; rfl
      · simpa only [padeTick, if_pos hs] using hrows
      · intro addr _; rfl
      · intro addr; rfl
  have hFull := Sem.seq_bound hLoad (fun z _ hz => by subst z; exact hIf)
  exact Sem.mono hFull (fun k z hQ => ⟨by omega, hQ.2⟩)

theorem padeStep_spec {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ)
    (P : Program) (E : RAMEnv) (pc RB UB DB CB L cap : ℕ)
    (e : ℕ → F) (s : PadeState F) (m : ℕ → ℕ)
    (hAt : At P pc (Stmt.compile padeStepProcedure pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (ht : 1 ≤ t) (hL : L = 2 * t + 1) (hcap : cap = 2 * L)
    (hrows : PadeRows b E RB UB DB CB L cap m s) (hinv : PadeInv e t s) (hm80 : m 80 = t) :
    Sem P E pc (pc + 521) (boundaryState pc m)
      (fun k z => k ≤ 34 * cap + (48 * L + 187) * L + 244 ∧
        ∃ m', z = boundaryState (pc + 521) m' ∧
          PadeAdvance b E RB UB DB CB L cap m m' (padeTick t s)) := by
  let m1 := Function.update (Function.update m 64 DB) 66 cap
  let m2 := Function.update m1 95 (degreeScan s.rem cap)
  have hf1 : MemoryFrame padeScratch m m1 :=
    MemoryFrame.trans (MemoryFrame.update_allowed padeScratch m 64 _ (by simp [padeScratch]))
      (MemoryFrame.update_allowed padeScratch _ 66 _ (by simp [padeScratch]))
  have hf2 : MemoryFrame padeScratch m1 m2 :=
    MemoryFrame.update_allowed padeScratch m1 95 _ (by simp [padeScratch])
  have hr1 := hrows.of_scratch hf1
  have hr2 := hr1.of_scratch hf2
  have hwidth : (95 : ℕ) < 2 ^ E.W := by
    have hp : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := by
      rw [hW]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le (by norm_num : (95 : ℕ) < 2 ^ 8) hp
  have hcapWord : cap < 2 ^ E.W := by have h := hrows.layout.Rlow; have h' := hrows.Rword; omega
  have hDBword : DB < 2 ^ E.W := by have h := hrows.Dword; omega
  obtain ⟨hSetupAt, hRestAt⟩ := At.seqStmt hAt
  obtain ⟨hScanAt, hSelectAt⟩ := At.seqStmt hRestAt
  have hSetup : Sem P E pc (pc + 28) (boundaryState pc m)
      (fun k z => k ≤ 28 ∧ z = boundaryState (pc + 28) m1) := by
    exact Sem.boundary_block P E _ (scanSetupCode 74) m m1 hSetupAt
      (by simp [scanSetupCode, metaReadCode, metaStoreCode, zeroRegsCode])
      (scanSetup_spec E _ 74 DB cap (by omega) (by omega) hDBword hcapWord hrows.ptr74 hrows.capacity)
  have hScan := scanProcedure_spec b P E (pc + 28) DB cap s.rem m1 hScanAt hwidth (by omega)
    hDBword hcapWord hrows.Dword hr1.rem (by simp [m1]) (by simp [m1])
  have hSelect := padeSelect_spec b ι t N P E (pc + 70) RB UB DB CB L cap e s m2 hSelectAt
    hw hW hdet ht hL hcap hr2 hinv (by simpa [m2, m1] using hm80) (by simp [m2])
  have hFull := Sem.seq_bound hSetup (fun z _ hz => by
    subst z
    exact Sem.seq_bound hScan (fun z _ hz => by subst z; exact hSelect))
  refine Sem.mono hFull ?_
  intro k z hQ
  obtain ⟨hk, m', hz, RB', UB', DB', CB', hr', hf', hfoot⟩ := hQ
  refine ⟨by omega, m', hz, RB', UB', DB', CB', hr', ?_, hfoot⟩
  apply MemoryFrame.trans ((MemoryFrame.trans hf1 hf2).mono ?_) hf'
  intro addr ha
  dsimp [padeScratch] at ha
  dsimp [padeWritable]
  omega

end P21Bnd

theorem PadeRows.counter_update {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    {b : Module.Basis (Fin w) (ZMod 2) F} {E : RAMEnv} {RB UB DB CB L cap : ℕ}
    {m : ℕ → ℕ} {s : PadeState F} (h : PadeRows b E RB UB DB CB L cap m s) (n : ℕ) :
    PadeRows b E RB UB DB CB L cap (Function.update m 94 n) s := by
  apply h.of_scratchFrame (MemoryFrame.meta_update m 94 n (by norm_num))
  intro slot hs
  rw [Function.update_of_ne (by omega : slot ≠ 94)]

namespace P21Bnd

theorem padeLoopBody_spec {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ)
    (P : Program) (E : RAMEnv) (pc RB UB DB CB L cap n : ℕ)
    (e : ℕ → F) (s : PadeState F) (m : ℕ → ℕ)
    (hAt : At P pc (Stmt.compile padeLoopBody pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (ht : 1 ≤ t) (hL : L = 2 * t + 1) (hcap : cap = 2 * L)
    (hrows : PadeRows b E RB UB DB CB L cap m s) (hinv : PadeInv e t s)
    (hn : n + 1 < 2 ^ E.W) (hm80 : m 80 = t) (hm94 : m 94 = n + 1) :
    Sem P E pc (pc + 564) (rankState pc m (n + 1))
      (fun k z => k ≤ 34 * cap + (48 * L + 187) * L + 287 ∧
        ∃ m' RB' UB' DB' CB', z = rankState (pc + 564) m' n ∧ m' 94 = n ∧
          PadeRows b E RB' UB' DB' CB' L cap m' (padeTick t s) ∧
          MemoryFrame (padeLoopWritable RB UB DB CB cap) m m' ∧
          ∀ addr, padeWritable RB' UB' DB' CB' cap addr ↔ padeWritable RB UB DB CB cap addr) := by
  obtain ⟨hZeroAt, hRestAt⟩ := At.seqStmt hAt
  obtain ⟨hStepAt, hTailAt⟩ := At.seqStmt hRestAt
  have hwidth : (94 : ℕ) < 2 ^ E.W := by
    have hp : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := by
      rw [hW]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le (by norm_num : (94 : ℕ) < 2 ^ 8) hp
  have hZero : Sem P E pc (pc + 16) (rankState pc m (n + 1))
      (fun k z => k ≤ 16 ∧ z = boundaryState (pc + 16) m) := by
    refine Sem.mono (Sem.block P E _ zeroRegsCode _ hZeroAt (by simp [zeroRegsCode]) rfl) ?_
    intro k z hQ
    obtain ⟨hk, hz⟩ := hQ
    refine ⟨by change k = 16 at hk; omega, ?_⟩
    rw [hz, zeroRegs_spec]
    rfl
  have hStep := padeStep_spec b ι t N P E (pc + 16) RB UB DB CB L cap e s m hStepAt
    hw hW hdet ht hL hcap hrows hinv hm80
  have hRest : Sem P E (pc + 16) (pc + 564) (boundaryState (pc + 16) m)
      (fun k z => k ≤ (34 * cap + (48 * L + 187) * L + 244) + 27 ∧
        ∃ m' RB' UB' DB' CB', z = rankState (pc + 564) m' n ∧ m' 94 = n ∧
          PadeRows b E RB' UB' DB' CB' L cap m' (padeTick t s) ∧
          MemoryFrame (padeLoopWritable RB UB DB CB cap) m m' ∧
          ∀ addr, padeWritable RB' UB' DB' CB' cap addr ↔ padeWritable RB UB DB CB cap addr) := by
    refine Sem.seq_bound hStep ?_
    intro z hzpc hQ
    obtain ⟨m1, hz, RB', UB', DB', CB', hr, hf, hfoot⟩ := hQ
    subst z
    have h94 : m1 94 = n + 1 := by
      rw [hf 94 (by dsimp [padeWritable]; have h := hrows.layout.Rlow; have h' := hrows.layout.Ulow
                    have h'' := hrows.layout.Dlow; have h''' := hrows.layout.Clow; omega)]
      exact hm94
    have hTailRun := countdown_spec E (boundaryState (pc + 537) m1) 94 n hwidth hn h94
    refine Sem.mono (Sem.block P E (pc + 537) (countdownCode 94) _ hTailAt
      (by simp [countdownCode, metaReadCode, metaStoreCode, zeroRegsCode]) rfl) ?_
    intro k z hQ
    obtain ⟨hk, hz⟩ := hQ
    refine ⟨by change k = 27 at hk; omega,
      Function.update m1 94 n, RB', UB', DB', CB', ?_, by simp, hr.counter_update n, ?_, hfoot⟩
    · rw [hz, hTailRun]
      rfl
    · exact MemoryFrame.trans (hf.mono (by intro addr ha; exact Or.inr ha))
        (MemoryFrame.update_allowed _ m1 94 n (Or.inl rfl))
  have hFull := Sem.seq_bound hZero (fun z _ hz => by subst z; exact hRest)
  exact Sem.mono hFull (fun k z hQ => ⟨by omega, hQ.2⟩)

theorem imageZero_spec {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ) (E : RAMEnv) (s : RAMState)
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι) :
    runBlock imageZeroCode E s =
      { s with pc := s.pc + 3, regs := Function.update (Function.update (Function.update s.regs r15 10) r14 (detImgBase w)) r10 (enc b (ι 0)) } := by
  have hpow : (2 : ℕ) ^ w ≤ 2 ^ E.W := by
    rw [hW]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hend : detEnd w < 2 ^ E.W := by rw [hW]; exact detEnd_lt hw
  have hbase : detImgBase w < 2 ^ E.W := by
    have hpos := Nat.two_pow_pos w
    unfold detEnd at hend
    omega
  have hsmall : (10 : ℕ) < 2 ^ E.W := by
    have hp8 : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := by
      rw [hW]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le (by norm_num : (10 : ℕ) < 2 ^ 8) hp8
  have hheader : E.det 10 = detImgBase w := by
    rw [hdet, detStd_hdr t N w b ι (by decide : 10 < 13)]
    rfl
  have himage : E.det (detImgBase w) = enc b (ι 0) := by
    rw [hdet]
    simpa only [Nat.add_zero] using detStd_img t N b ι (Nat.two_pow_pos w)
  have hv : enc b (ι 0) < 2 ^ E.W := lt_of_lt_of_le (enc_lt b _) hpow
  apply ramState_eq_of
  · simp [imageZeroCode, runBlock_cons, runBlock_nil, execInstr] <;> omega
  · rfl
  · intro r
    fin_cases r <;> simp [imageZeroCode, runBlock_cons, runBlock_nil, execInstr,
      Nat.mod_eq_of_lt hsmall, hheader, Nat.mod_eq_of_lt hbase, himage, Nat.mod_eq_of_lt hv]

theorem cacheUnit_spec {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ) (E : RAMEnv) (s : RAMState)
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (h0 : ι 0 ≠ 0) (hm77 : s.mem 77 = w) :
    runBlock cacheUnitCode E s = boundaryState (s.pc + 40) (Function.update s.mem 78 (enc b 1)) := by
  have hwidth : (78 : ℕ) < 2 ^ E.W := by
    have hp8 : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := by
      rw [hW]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le (by norm_num : (78 : ℕ) < 2 ^ 8) hp8
  have hwWord : w % 2 ^ E.W = w := Nat.mod_eq_of_lt
    (lt_of_lt_of_le (Nat.lt_two_pow_self (n := w)) (by rw [hW]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
  let sM := runBlock (metaReadCode r3 77) E s
  have hM3 : sM.regs r3 = w := by
    simp [sM, metaRead_spec, Nat.mod_eq_of_lt (show (77 : ℕ) < 2 ^ E.W by omega), hm77, hwWord]
  let sA := runBlock imageZeroCode E sM
  have hA := imageZero_spec b ι t N E sM hw hW hdet
  have hA3 : sA.regs r3 = w := by
    dsimp only [sA]
    rw [hA]
    simpa using hM3
  have hA10 : sA.regs r10 = enc b (ι 0) := by dsimp only [sA]; rw [hA]; simp
  let sB := runBlock fieldInvCode E sA
  have hInv := fieldInvCode_spec b ι t N E sA (ι 0) hw hW hdet hA10
  have hB3 : sB.regs r3 = w := by
    dsimp only [sB]
    rw [hInv]
    simpa using hA3
  have hB10 : sB.regs r10 = enc b ((ι 0)⁻¹) := by dsimp only [sB]; rw [hInv]; simp
  let sCopy := runBlock [iBor r11 r10 r10] E sB
  have hCopy3 : sCopy.regs r3 = w := by simp [sCopy, runBlock_cons, runBlock_nil, execInstr, hB3]
  have hCopy11 : sCopy.regs r11 = enc b ((ι 0)⁻¹) := by
    have hpow : (2 : ℕ) ^ w ≤ 2 ^ E.W := by rw [hW]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [sCopy, runBlock_cons, runBlock_nil, execInstr, hB10,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (enc_lt b ((ι 0)⁻¹)) hpow)]
  let sC := runBlock imageZeroCode E sCopy
  have hC := imageZero_spec b ι t N E sCopy hw hW hdet
  have hC3 : sC.regs r3 = w := by dsimp only [sC]; rw [hC]; simpa using hCopy3
  have hC10 : sC.regs r10 = enc b (ι 0) := by dsimp only [sC]; rw [hC]; simp
  have hC11 : sC.regs r11 = enc b ((ι 0)⁻¹) := by dsimp only [sC]; rw [hC]; simpa using hCopy11
  let sD := runBlock fieldMulCode E sC
  have hMul := fieldMulCode_spec b ι t N E sC (ι 0) (ι 0)⁻¹ hw hW hdet hC3 hC10 hC11
  have hD10 : sD.regs r10 = enc b 1 := by
    dsimp only [sD]
    rw [hMul]
    simp [mul_inv_cancel₀ h0]
  let sE := runBlock (metaStoreCode r10 78) E sD
  have hmD : sD.mem = s.mem := rfl
  have hmE : sE.mem = Function.update s.mem 78 (enc b 1) := by
    dsimp only [sE]
    rw [metaStore_spec E _ r10 78 (by decide)]
    change Function.update sD.mem (78 % 2 ^ E.W) (sD.regs r10) = Function.update s.mem 78 (enc b 1)
    rw [Nat.mod_eq_of_lt hwidth, hD10, hmD]
  have hfinish : runBlock cacheUnitCode E s = boundaryState (sE.pc + 16) sE.mem := by
    have he : runBlock cacheUnitCode E s = runBlock zeroRegsCode E sE := by
      simp only [cacheUnitCode, runBlock_append] <;> rfl
    rw [he, zeroRegs_spec]
  have hpc : sE.pc + 16 = s.pc + 40 := by
    have hp := runBlock_pc cacheUnitCode E s (by
      simp [cacheUnitCode, metaReadCode, imageZeroCode, fieldInvCode, fieldMulCode, metaStoreCode, zeroRegsCode])
    rw [hfinish] at hp
    exact hp
  rw [hfinish, hpc, hmE]

theorem decoderRows_pade (t : ℕ) :
    RowsLayout (decoderRowBase t 0) (decoderRowBase t 1) (decoderRowBase t 2) (decoderRowBase t 3) (decoderCapacity t) := by
  have hc := decoderCapacity_pos t
  constructor <;> dsimp [decoderRowBase, decoderSavedBase] <;> omega

theorem decoderQueue0_pade_separated (t : ℕ) :
    QueueWorkspaceSeparated (decoderRowBase t 0) (decoderRowBase t 1) (decoderRowBase t 2) (decoderRowBase t 3)
      (decoderRowBase t 4) (decoderRowBase t 5) (decoderCapacity t) (decoderQueue0 t) t :=
  ⟨Or.inr (decoderRow_end_le_queue t 0 (by norm_num)), Or.inr (decoderRow_end_le_queue t 1 (by norm_num)),
   Or.inr (decoderRow_end_le_queue t 2 (by norm_num)), Or.inr (decoderRow_end_le_queue t 3 (by norm_num)),
   Or.inr (decoderRow_end_le_queue t 4 (by norm_num)), Or.inr (decoderRow_end_le_queue t 5 (by norm_num))⟩

theorem saved_rows_zero {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (t : ℕ) (m : ℕ → ℕ)
    (htail : ∀ addr, decoderSavedBase t + 2 * t ≤ addr → m addr = 0) (k : ℕ) :
    PolynomialStored b m (decoderRowBase t k) (decoderCapacity t) 0 := by
  intro j hj
  rw [Polynomial.coeff_zero, enc_zero]
  apply htail
  unfold decoderRowBase
  omega

end P21Bnd

theorem NoBranch.append_blocks {a b : List Instr} (ha : NoBranch a) (hb : NoBranch b) : NoBranch (a ++ b) := by
  exact (noBranch_append a b).mpr ⟨ha, hb⟩

namespace P21Bnd

end P21Bnd

theorem MetadataExpr.noBranch (expr : MetadataExpr) : NoBranch expr.code := by
  cases expr <;> simp [MetadataExpr.code]

namespace P21Bnd

theorem metadata_poly_intermediates (a b c t M : ℕ) (hM : 0 < M) (h : a * t * t + b * t + c < M) :
    a * t < M ∧ a * t * t < M ∧ b * t < M ∧ a * t * t + b * t < M := by
  have hm : a * t ≤ a * t * t := by
    by_cases ht : t = 0
    · simp [ht]
    · simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a * t) (show 1 ≤ t by omega)
  omega

end P21Bnd

theorem MetadataExpr.spec (expr : MetadataExpr) (E : RAMEnv) (s : RAMState) (t : ℕ)
    (hf : expr.fits E t) (ht : s.regs r0 = t) :
    ∃ z, runBlock expr.code E s = z ∧ z.pc = s.pc + expr.code.length ∧ z.mem = s.mem ∧
      z.regs r10 = expr.value E t ∧ z.regs r0 = t := by
  cases expr with
  | poly a b c =>
    obtain ⟨ha, hb, hc, hv⟩ := hf
    have hInt := metadata_poly_intermediates a b c t (2 ^ E.W) (Nat.two_pow_pos _) hv
    let z := runBlock (MetadataExpr.poly a b c).code E s
    refine ⟨z, rfl, runBlock_pc _ E s (by simp [MetadataExpr.code]), rfl, ?_, ?_⟩
    · simp [z, MetadataExpr.code, MetadataExpr.value, runBlock_cons, runBlock_nil, execInstr, ht,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hv,
        Nat.mod_eq_of_lt hInt.1, Nat.mod_eq_of_lt hInt.2.1, Nat.mod_eq_of_lt hInt.2.2.1, Nat.mod_eq_of_lt hInt.2.2.2]
    · simp [z, MetadataExpr.code, runBlock_cons, runBlock_nil, execInstr, ht]
  | header slot =>
    let z := runBlock (MetadataExpr.header slot).code E s
    refine ⟨z, rfl, runBlock_pc _ E s (by simp [MetadataExpr.code]), rfl, ?_, ?_⟩
    · simp [z, MetadataExpr.code, MetadataExpr.value, runBlock_cons, runBlock_nil, execInstr, Nat.mod_eq_of_lt hf]
    · simp [z, MetadataExpr.code, runBlock_cons, runBlock_nil, execInstr, ht]

namespace P21Bnd

theorem metadataAssignment_spec (a : ℕ × MetadataExpr) (E : RAMEnv) (s : RAMState) (t : ℕ)
    (hslot : a.1 < 2 ^ E.W) (hf : a.2.fits E t) (ht : s.regs r0 = t) :
    ∃ z, runBlock (metadataAssignmentCode a) E s = z ∧ z.pc = s.pc + (metadataAssignmentCode a).length ∧
      z.mem = Function.update s.mem a.1 (a.2.value E t) ∧ z.regs r0 = t := by
  obtain ⟨z1, hz1, hpc1, hmem1, h10, h0⟩ := a.2.spec E s t hf ht
  let z2 := runBlock (metaStoreCode r10 a.1) E z1
  have hm : z2.mem = Function.update s.mem a.1 (a.2.value E t) := by
    dsimp only [z2]
    rw [metaStore_spec E _ r10 a.1 (by decide)]
    change Function.update z1.mem (a.1 % 2 ^ E.W) (z1.regs r10) = _
    rw [Nat.mod_eq_of_lt hslot, h10, hmem1]
  have he : runBlock (metadataAssignmentCode a) E s = z2 := by rw [metadataAssignmentCode, runBlock_append, hz1]
  refine ⟨z2, he, ?_, hm, ?_⟩
  · have hp := runBlock_pc (metadataAssignmentCode a) E s (by
      exact a.2.noBranch.append_blocks (by simp [metaStoreCode]))
    rw [he] at hp
    exact hp
  · simp [z2, metaStore_spec, h0]

theorem metadataAssignments_spec (as : List (ℕ × MetadataExpr)) (E : RAMEnv) (s : RAMState) (t : ℕ)
    (hf : ∀ a ∈ as, a.1 < 2 ^ E.W ∧ a.2.fits E t) (ht : s.regs r0 = t) :
    ∃ z, runBlock (metadataAssignmentsCode as) E s = z ∧ z.pc = s.pc + (metadataAssignmentsCode as).length ∧
      z.mem = metadataAssignmentsMemory E t s.mem as ∧ z.regs r0 = t := by
  induction as generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl, ht⟩
  | cons a as ih =>
    have ha := hf a (by simp)
    obtain ⟨z1, hz1, hpc1, hmem1, h0⟩ := metadataAssignment_spec a E s t ha.1 ha.2 ht
    obtain ⟨z2, hz2, hpc2, hmem2, h20⟩ := ih z1 (fun a ha => hf a (by simp [ha])) h0
    refine ⟨z2, ?_, ?_, ?_, h20⟩
    · simp only [metadataAssignmentsCode, List.flatMap_cons, runBlock_append]
      rw [hz1]
      exact hz2
    · rw [hpc2, hpc1]
      simp only [metadataAssignmentsCode, List.flatMap_cons, List.length_append]
      omega
    · rw [hmem2, hmem1]
      rfl

theorem metadataAssignments_frame (as : List (ℕ × MetadataExpr)) (E : RAMEnv) (t : ℕ) (m : ℕ → ℕ)
    (hs : ∀ a ∈ as, a.1 < 128) : MemoryFrame (fun addr => addr < 128) m (metadataAssignmentsMemory E t m as) := by
  induction as generalizing m with
  | nil => intro addr _; rfl
  | cons a as ih =>
    apply MemoryFrame.trans (MemoryFrame.meta_update m a.1 (a.2.value E t) (hs a (by simp)))
    exact ih _ (fun a ha => hs a (by simp [ha]))

theorem metadataAssignments_noBranch (as : List (ℕ × MetadataExpr)) : NoBranch (metadataAssignmentsCode as) := by
  induction as with
  | nil => trivial
  | cons a as ih => exact (a.2.noBranch.append_blocks (by simp [metaStoreCode])).append_blocks ih

theorem decoderMetadata_fits (E : RAMEnv) (t : ℕ) (hEnd : decoderAllocEnd t < 2 ^ E.W) :
    ∀ a ∈ decoderMetadataAssignments, metadataAssignmentFits E t a := by
  have hsmall (i : ℕ) (hi : i ≤ 144) : i < 2 ^ E.W := by
    have he := decoderAllocEnd_eq t
    omega
  have hpoly (a b c : ℕ) (ha : a ≤ 8) (hb : b ≤ 44) (hc : c ≤ 144) : a * t * t + b * t + c < 2 ^ E.W := by
    calc
      a * t * t + b * t + c ≤ 8 * t * t + 44 * t + 144 := by gcongr
      _ = decoderAllocEnd t := (decoderAllocEnd_eq t).symm
      _ < 2 ^ E.W := hEnd
  have hPolyAssignment (slot a b c : ℕ) (hs : slot ≤ 144) (ha : a ≤ 8) (hb : b ≤ 44) (hc : c ≤ 144) :
      metadataAssignmentFits E t (slot, .poly a b c) :=
    ⟨hsmall slot hs, hsmall a (by omega), hsmall b (by omega), hsmall c hc, hpoly a b c ha hb hc⟩
  have hHeaderAssignment (slot h : ℕ) (hs : slot ≤ 144) (hh : h ≤ 144) :
      metadataAssignmentFits E t (slot, .header h) := ⟨hsmall slot hs, hsmall h hh⟩
  intro a ha
  simp [decoderMetadataAssignments] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hPolyAssignment _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    | exact hHeaderAssignment _ _ (by norm_num) (by norm_num)

end P21Bnd

theorem DecoderMetadata.of_preserved {t w N : ℕ} {m m' : ℕ → ℕ} (h : DecoderMetadata t w N m)
    (hs : ∀ slot, decoderMetadataSlots slot → m' slot = m slot) : DecoderMetadata t w N m' := by
  constructor
  · exact (hs 72 (by norm_num [decoderMetadataSlots])).trans h.rowR
  · exact (hs 73 (by norm_num [decoderMetadataSlots])).trans h.rowU
  · exact (hs 74 (by norm_num [decoderMetadataSlots])).trans h.rowD
  · exact (hs 75 (by norm_num [decoderMetadataSlots])).trans h.rowC
  · exact (hs 76 (by norm_num [decoderMetadataSlots])).trans h.length
  · exact (hs 77 (by norm_num [decoderMetadataSlots])).trans h.dimension
  · exact (hs 79 (by norm_num [decoderMetadataSlots])).trans h.saved
  · exact (hs 80 (by norm_num [decoderMetadataSlots])).trans h.capacityParameter
  · exact (hs 81 (by norm_num [decoderMetadataSlots])).trans h.capacity
  · exact (hs 82 (by norm_num [decoderMetadataSlots])).trans h.universeSize
  · exact (hs 83 (by norm_num [decoderMetadataSlots])).trans h.firstQueue
  · exact (hs 84 (by norm_num [decoderMetadataSlots])).trans h.secondQueue
  · exact (hs 85 (by norm_num [decoderMetadataSlots])).trans h.output
  · exact (hs 86 (by norm_num [decoderMetadataSlots])).trans h.verification
  · exact (hs 94 (by norm_num [decoderMetadataSlots])).trans h.padeCounter
  · exact (hs 102 (by norm_num [decoderMetadataSlots])).trans h.fixedR
  · exact (hs 103 (by norm_num [decoderMetadataSlots])).trans h.fixedD
  · exact (hs 104 (by norm_num [decoderMetadataSlots])).trans h.fixedU
  · exact (hs 105 (by norm_num [decoderMetadataSlots])).trans h.fixedC
  · exact (hs 106 (by norm_num [decoderMetadataSlots])).trans h.fixedT
  · exact (hs 107 (by norm_num [decoderMetadataSlots])).trans h.fixedQ1
  · exact (hs 108 (by norm_num [decoderMetadataSlots])).trans h.fixedZ

namespace P21Bnd

theorem decoderMetadataMemory_spec (E : RAMEnv) (t w N : ℕ) (m : ℕ → ℕ)
    (h1 : E.det 1 % 2 ^ E.W = w) (h2 : E.det 2 % 2 ^ E.W = N) :
    DecoderMetadata t w N (decoderMetadataMemory E t m) := by
  constructor <;>
    norm_num [decoderMetadataMemory, metadataAssignmentsMemory, decoderMetadataAssignments, MetadataExpr.value,
      h1, h2, decoderRowBase, decoderSavedBase, decoderCapacity, decoderLength, decoderQueue0, decoderQueue1, decoderOutputBase, decoderVerifyBase] <;> ring

theorem decoderMetadataCode_noBranch : NoBranch decoderMetadataCode := by
  exact ((by simp : NoBranch [iImm r15 0, iTbl r0 r15]).append_blocks
    (metadataAssignments_noBranch decoderMetadataAssignments)).append_blocks (by simp [zeroRegsCode])

theorem decoderMetadataCode_spec (E : RAMEnv) (pc t : ℕ) (m : ℕ → ℕ)
    (hEnd : decoderAllocEnd t < 2 ^ E.W) (h0 : E.det 0 % 2 ^ E.W = t) :
    runBlock decoderMetadataCode E (boundaryState pc m) = boundaryState (pc + 248) (decoderMetadataMemory E t m) := by
  let s1 := runBlock [iImm r15 0, iTbl r0 r15] E (boundaryState pc m)
  have h10 : s1.regs r0 = t := by simp [s1, runBlock_cons, runBlock_nil, execInstr, h0]
  have h1mem : s1.mem = m := rfl
  obtain ⟨s2, hs2, hpc2, hmem2, h20⟩ := metadataAssignments_spec decoderMetadataAssignments E s1 t
    (decoderMetadata_fits E t hEnd) h10
  have he : runBlock decoderMetadataCode E (boundaryState pc m) = runBlock zeroRegsCode E s2 := by
    simp only [decoderMetadataCode, runBlock_append]
    rw [hs2]
  have hfinish : runBlock decoderMetadataCode E (boundaryState pc m) = boundaryState (s2.pc + 16) s2.mem := by rw [he, zeroRegs_spec]
  have hpc : s2.pc + 16 = pc + 248 := by
    have hp := runBlock_pc decoderMetadataCode E (boundaryState pc m) decoderMetadataCode_noBranch
    rw [decoderMetadataCode_length, hfinish] at hp
    exact hp
  rw [hfinish, hpc, hmem2, h1mem]
  rfl

theorem decoderMetadataMemory_frame (E : RAMEnv) (t : ℕ) (m : ℕ → ℕ) :
    MemoryFrame (fun addr => addr < 128) m (decoderMetadataMemory E t m) :=
  metadataAssignments_frame decoderMetadataAssignments E t m (by
    intro a ha
    simp [decoderMetadataAssignments] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num)

theorem padeLoop_strong_spec {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ)
    (P : Program) (E : RAMEnv) (pc RB UB DB CB L cap n0 : ℕ)
    (e : ℕ → F) (s0 : PadeState F) (m : ℕ → ℕ)
    (hAt : At P pc (Stmt.compile padeLoopStmt pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (ht : 1 ≤ t) (hL : L = 2 * t + 1) (hcap : cap = 2 * L)
    (hrows : PadeRows b E RB UB DB CB L cap m s0) (hinv : PadeInv e t s0)
    (hn0 : n0 < 2 ^ E.W) (hm80 : m 80 = t) (hm94 : m 94 = n0) :
    Sem P E pc (pc + 566) (rankState pc m n0)
      (fun k z => k ≤ (34 * cap + (48 * L + 187) * L + 289) * n0 + 1 ∧
        z.regs = (fun _ => 0) ∧ z.mem 94 = 0 ∧ z.mem 80 = t ∧
        MemoryFrame (padeLoopWritable RB UB DB CB cap) m z.mem ∧
        ∃ RB' UB' DB' CB', PadeRows b E RB' UB' DB' CB' L cap z.mem (padeRun t n0 s0) ∧
          ∀ addr, padeWritable RB' UB' DB' CB' cap addr ↔ padeWritable RB UB DB CB cap addr) := by
  let I := fun n z => n ≤ n0 ∧ padeLoopInvariant b E RB UB DB CB L cap e t (padeRun t n0 s0) m n z
  have hW1 : 1 < 2 ^ E.W := by have h := hrows.layout.Rlow; have h' := hrows.Rword; omega
  have hframe : ∀ n z pc', I n z → I n { z with pc := pc' } := by
    intro n z pc' h
    simpa only [I, padeLoopInvariant] using h
  have hcounter : ∀ n z, I n z → z.regs r9 = n := by
    intro n z h
    rw [h.2.1, Function.update_self]
  obtain ⟨_, _, hBodyAt, hJumpAt⟩ := at_loop hAt
  have hbody : ∀ n z, I (n + 1) z → z.pc = pc →
      Sem P E (pc + 1) pc { z with pc := pc + 1 }
        (fun k z' => k ≤ 34 * cap + (48 * L + 187) * L + 288 ∧ I n z') := by
    intro n z hI hpc
    obtain ⟨hn, hregs, h94, h80, hframe0, RB1, UB1, DB1, CB1, s, hr, hi, hremaining, hfoot0⟩ := hI
    have hz : { z with pc := pc + 1 } = rankState (pc + 1) z.mem (n + 1) := by
      apply ramState_eq_of
      · rfl
      · rfl
      · intro r; exact congrFun hregs r
    rw [hz]
    have hrun := padeLoopBody_spec b ι t N P E (pc + 1) RB1 UB1 DB1 CB1 L cap n e s z.mem
      hBodyAt hw hW hdet ht hL hcap hr hi (by omega) h80 h94
    refine Sem.jmp_append (hAt := hJumpAt) (Sem.mono hrun ?_)
    intro k z' hQ
    obtain ⟨hk, m', RB2, UB2, DB2, CB2, hz', h94', hr', hf', hfoot'⟩ := hQ
    refine ⟨by omega, by omega, ?_⟩
    rw [hz']
    refine ⟨rfl, h94', ?_, ?_, RB2, UB2, DB2, CB2, padeTick t s,
      hr', padeInv_tick ht hi, ?_, ?_⟩
    · change m' 80 = t
      have hnot : ¬ padeLoopWritable RB1 UB1 DB1 CB1 cap 80 := by
        dsimp [padeLoopWritable, padeWritable]
        have hR := hr.layout.Rlow
        have hU := hr.layout.Ulow
        have hD := hr.layout.Dlow
        have hC := hr.layout.Clow
        omega
      exact (hf' 80 hnot).trans h80
    · exact MemoryFrame.trans hframe0 (hf'.mono (by
        intro addr ha
        rcases ha with h94 | hp
        · exact Or.inl h94
        · exact Or.inr ((hfoot0 addr).mp hp)))
    · exact (padeRun_succ_tick t n s).trans hremaining
    · intro addr
      exact (hfoot' addr).trans (hfoot0 addr)
  have hinit : I n0 (rankState pc m n0) := by
    refine ⟨le_rfl, rfl, hm94, hm80, ?_, RB, UB, DB, CB, s0, hrows, hinv, rfl, ?_⟩
    · intro addr _; rfl
    · intro addr; rfl
  have hloop := Sem.loop_invariant P E pc padeLoopBody hAt hW1 I
    (34 * cap + (48 * L + 187) * L + 288) hframe hcounter hbody n0 (rankState pc m n0) hinit rfl
  refine Sem.mono hloop ?_
  intro k z hQ
  obtain ⟨hk, _, hregs, h94, h80, hf, RB', UB', DB', CB', s, hr, _, hremaining, hfoot⟩ := hQ
  have hs : s = padeRun t n0 s0 := hremaining
  refine ⟨hk, ?_, h94, h80, hf, RB', UB', DB', CB', ?_, hfoot⟩
  · rw [hregs]
    funext r
    simp [Function.update_apply]
  · simpa only [hs] using hr

theorem padeSolveProcedure_strong_spec {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ)
    (P : Program) (E : RAMEnv) (pc RB UB DB CB L cap n0 : ℕ)
    (e : ℕ → F) (s0 : PadeState F) (m : ℕ → ℕ)
    (hAt : At P pc (Stmt.compile padeSolveProcedure pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (ht : 1 ≤ t) (hL : L = 2 * t + 1) (hcap : cap = 2 * L)
    (hrows : PadeRows b E RB UB DB CB L cap m s0) (hinv : PadeInv e t s0)
    (hn0 : n0 < 2 ^ E.W) (hm80 : m 80 = t) (hm94 : m 94 = n0) :
    Sem P E pc (pc + 569) (boundaryState pc m)
      (fun k z => k ≤ (34 * cap + (48 * L + 187) * L + 289) * n0 + 4 ∧
        ∃ m' RB' UB' DB' CB', z = boundaryState (pc + 569) m' ∧ m' 94 = 0 ∧ m' 80 = t ∧
          MemoryFrame (padeLoopWritable RB UB DB CB cap) m m' ∧
          PadeRows b E RB' UB' DB' CB' L cap m' (padeRun t n0 s0) ∧
          ∀ addr, padeWritable RB' UB' DB' CB' cap addr ↔ padeWritable RB UB DB CB cap addr) := by
  obtain ⟨hReadAt, hLoopAt⟩ := At.seqStmt hAt
  have hwidth : (94 : ℕ) < 2 ^ E.W := by
    have hp : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := by
      rw [hW]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le (by norm_num : (94 : ℕ) < 2 ^ 8) hp
  have hRead : Sem P E pc (pc + 3) (boundaryState pc m)
      (fun k z => k ≤ 3 ∧ z = rankState (pc + 3) m n0) := by
    refine Sem.mono (Sem.block P E pc (metaReadCode r9 94) _ hReadAt (by simp [metaReadCode]) rfl) ?_
    intro k z hQ
    obtain ⟨hk, hz⟩ := hQ
    exact ⟨by change k = 3 at hk; omega, hz.trans (rankReadSlot_spec E pc m 94 n0 hwidth hn0 hm94)⟩
  have hLoop := padeLoop_strong_spec b ι t N P E (pc + 3) RB UB DB CB L cap n0 e s0 m hLoopAt
    hw hW hdet ht hL hcap hrows hinv hn0 hm80 hm94
  have hFull := Sem.seq_bound hRead (fun z _ hz => by subst z; exact hLoop)
  obtain ⟨hpc, k, z, hrun, hreturn, hk, hregs, h94, h80, hf, RB', UB', DB', CB', hr, hfoot⟩ := hFull
  refine ⟨hpc, k, z, hrun, hreturn, by omega, z.mem, RB', UB', DB', CB', ?_, h94, h80, hf, hr, hfoot⟩
  apply ramState_eq_of
  · exact hreturn
  · rfl
  · intro r
    simpa only [boundaryState] using congrFun hregs r

theorem padeSolveProcedure_minimal_strong {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ)
    (P : Program) (E : RAMEnv) (pc RB UB DB CB L cap : ℕ) (e : ℕ → F) (m : ℕ → ℕ)
    (hAt : At P pc (Stmt.compile padeSolveProcedure pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (ht : 1 ≤ t) (hL : L = 2 * t + 1) (hcap : cap = 2 * L)
    (hrows : PadeRows b E RB UB DB CB L cap m (padeInitial e t))
    (hm80 : m 80 = t) (hm94 : m 94 = L) :
    Sem P E pc (pc + 569) (boundaryState pc m)
      (fun k z => k ≤ (34 * cap + (48 * L + 187) * L + 289) * L + 4 ∧
        ∃ m' RB' UB' DB' CB', z = boundaryState (pc + 569) m' ∧
          PadeRows b E RB' UB' DB' CB' L cap m' (padeSolve e t) ∧
          KeySolEMin e t (padeSolve e t).curC (padeSolve e t).rem ∧
          MemoryFrame (padeLoopWritable RB UB DB CB cap) m m' ∧
          ∀ addr, padeWritable RB' UB' DB' CB' cap addr ↔ padeWritable RB UB DB CB cap addr) := by
  have hLWord : L < 2 ^ E.W := by have h := hrows.Rword; have h' := hrows.layout.Rlow; omega
  have h := padeSolveProcedure_strong_spec b ι t N P E pc RB UB DB CB L cap L e (padeInitial e t) m hAt
    hw hW hdet ht hL hcap hrows (padeInv_initial e t ht) hLWord hm80 hm94
  refine Sem.mono h ?_
  intro k z hQ
  obtain ⟨hk, m', RB', UB', DB', CB', hz, _, _, hf, hr, hfoot⟩ := hQ
  refine ⟨hk, m', RB', UB', DB', CB', hz, ?_, padeSolve_minimal e t ht, hf, hfoot⟩
  simpa only [padeSolve, hL] using hr

theorem initialPolynomials_spec {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (E : RAMEnv) (s : RAMState) (R C L : ℕ)
    (hmeta : (78 : ℕ) < 2 ^ E.W) (hwe : w ≤ E.W) (hR : 128 ≤ R) (hC : C < 2 ^ E.W)
    (hL : 1 ≤ L) (hLword : L < 2 ^ E.W) (hRword : R + L ≤ 2 ^ E.W)
    (hm72 : s.mem 72 = R) (hm75 : s.mem 75 = C) (hm76 : s.mem 76 = L) (hm78 : s.mem 78 = enc b 1) :
    runBlock initialPolynomialsCode E s = boundaryState (s.pc + 33)
      (Function.update (Function.update s.mem (R + (L - 1)) (enc b 1)) C (enc b 1)) := by
  have hsmall (i : ℕ) (hi : i ≤ 78) : i % 2 ^ E.W = i := Nat.mod_eq_of_lt (by omega)
  have hR0 : R % 2 ^ E.W = R := Nat.mod_eq_of_lt (by omega)
  have hL0 : L % 2 ^ E.W = L := Nat.mod_eq_of_lt hLword
  have hC0 : C % 2 ^ E.W = C := Nat.mod_eq_of_lt hC
  have hsub : (L + 2 ^ E.W - 1) % 2 ^ E.W = L - 1 := by
    simpa [positionValidBit, show 0 < L by omega] using position_index_word L (2 ^ E.W) (by omega) hLword
  have haddr : (R + (L - 1)) % 2 ^ E.W = R + (L - 1) := Nat.mod_eq_of_lt (by omega)
  have hUnit : enc b (1 : F) % 2 ^ E.W = enc b (1 : F) :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (enc_lt b _) (Nat.pow_le_pow_right (by norm_num) hwe))
  let sA := runBlock initialRowOffsetCode E s
  have hA2 : sA.regs r2 = R + (L - 1) := by
    simp [sA, initialRowOffsetCode, runBlock_append, metaRead_spec, runBlock_cons, runBlock_nil, execInstr,
      hsmall, hm72, hm76, hR0, hL0, hsub, haddr]
  have hAmem : sA.mem = s.mem := rfl
  let sB := runBlock (metaReadCode r10 78) E sA
  have hB2 : sB.regs r2 = R + (L - 1) := by simp [sB, metaRead_spec, hA2]
  have hB10 : sB.regs r10 = enc b (1 : F) := by simp [sB, metaRead_spec, hsmall, hAmem, hm78, hUnit]
  let sC := runBlock [iSt r2 r10] E sB
  have hCmem : sC.mem = Function.update s.mem (R + (L - 1)) (enc b 1) := by
    simp [sC, runBlock_cons, runBlock_nil, execInstr, hB2, hB10] <;> rfl
  have hC10 : sC.regs r10 = enc b (1 : F) := by simp [sC, runBlock_cons, runBlock_nil, execInstr, hB10]
  let sD := runBlock (metaReadCode r2 75) E sC
  have hD2 : sD.regs r2 = C := by
    simp [sD, metaRead_spec, hsmall, hCmem, show 75 ≠ R + (L - 1) by omega, hm75, hC0]
  have hD10 : sD.regs r10 = enc b (1 : F) := by simp [sD, metaRead_spec, hC10]
  let sE := runBlock [iSt r2 r10] E sD
  have hEmem : sE.mem = Function.update (Function.update s.mem (R + (L - 1)) (enc b 1)) C (enc b 1) := by
    change Function.update sD.mem (sD.regs r2) (sD.regs r10) = _
    rw [hD2, hD10]
    have hmD : sD.mem = sC.mem := rfl
    rw [hmD, hCmem]
  have hfinish : runBlock initialPolynomialsCode E s = boundaryState (sE.pc + 16) sE.mem := by
    have he : runBlock initialPolynomialsCode E s = runBlock zeroRegsCode E sE := by
      simp only [initialPolynomialsCode, runBlock_append]
      rfl
    rw [he, zeroRegs_spec]
  have hpc : sE.pc + 16 = s.pc + 33 := by
    have hp := runBlock_pc initialPolynomialsCode E s (by
      simp [initialPolynomialsCode, initialRowOffsetCode, metaReadCode, zeroRegsCode])
    rw [hfinish] at hp
    exact hp
  rw [hfinish, hpc, hEmem]

end P21Bnd

theorem PolynomialStored.zero_to_X_pow {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    {b : Module.Basis (Fin w) (ZMod 2) F} {m : ℕ → ℕ} {B cap : ℕ}
    (h : PolynomialStored b m B cap 0) (n : ℕ) :
    PolynomialStored b (Function.update m (B + n) (enc b 1)) B cap (Polynomial.X ^ n) := by
  intro j hj
  by_cases he : j = n
  · subst j
    rw [Function.update_self]
    simp
  · rw [Function.update_of_ne (by omega : B + j ≠ B + n)]
    rw [h j hj]
    simp [Polynomial.coeff_X_pow, he, Ne.symm he]

namespace P21Bnd

/-- The polynomial core of `rowBoundB`, stated over the two variables only.  `nlinarith` in the key
solver's 40-hypothesis context has cost 18-29 s in this project; here it sees three hypotheses. -/
theorem rowBoundB_arith (t k : ℕ) (hk : k ≤ 7) :
    decoderSavedBase t + 2 * t + k * decoderCapacity t + decoderCapacity t
      ≤ 8 * t * t + 44 * t + 144 := by
  unfold decoderSavedBase decoderCapacity decoderLength
  have h : k * (4 * t + 2) ≤ 7 * (4 * t + 2) := Nat.mul_le_mul_right _ hk
  nlinarith


/-- The syndrome-polynomial slot block ends inside the decoder's scratch. -/
theorem savedCapBoundB (t j : ℕ) (hj : j < decoderCapacity t) :
    decoderSavedBase t + j < decoderAllocEnd t := by
  rw [decoderAllocEnd_eq]
  unfold decoderSavedBase
  unfold decoderCapacity decoderLength at hj
  omega

/-- Any row block of the eight first rows ends inside the decoder's scratch. -/
theorem rowBoundB (t k : ℕ) (hk : k ≤ 7) :
    decoderRowBase t k + decoderCapacity t ≤ decoderAllocEnd t := by
  rw [decoderAllocEnd_eq]
  unfold decoderRowBase
  exact rowBoundB_arith t k hk


/-- **The bounded-tail form of `saved_rows_zero`**: a row of the first eight ends inside the
decoder's scratch, so zeros are needed only there. -/
theorem saved_rows_zeroB {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (t : ℕ) (m : ℕ → ℕ)
    (htail : ∀ addr, decoderSavedBase t + 2 * t ≤ addr → addr < decoderAllocEnd t → m addr = 0)
    (k : ℕ) (hk : k ≤ 7) :
    PolynomialStored b m (decoderRowBase t k) (decoderCapacity t) 0 := by
  intro j hj
  rw [Polynomial.coeff_zero, enc_zero]
  apply htail
  · unfold decoderRowBase
    omega
  · exact lt_of_lt_of_le (Nat.add_lt_add_left hj _) (rowBoundB t k hk)

/-- **The bounded-tail form of `saved_syndrome_polynomial`**: the syndrome slot block is
`[decoderSavedBase t, decoderSavedBase t + decoderCapacity t)`, which ends inside the scratch, so
zeros are needed only there. -/
theorem saved_syndrome_polynomialB {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (t : ℕ) (e : ℕ → F) (m : ℕ → ℕ)
    (hstored : FieldArrayStored b m (decoderSavedBase t) (2 * t) e)
    (htail : ∀ addr, decoderSavedBase t + 2 * t ≤ addr → addr < decoderAllocEnd t → m addr = 0) :
    PolynomialStored b m (decoderSavedBase t) (decoderCapacity t) (syndromePoly e t) := by
  intro j hj
  rw [syndromePoly_coeff]
  by_cases h : j < 2 * t
  · rw [if_pos h]
    exact hstored j h
  · rw [if_neg h, enc_zero]
    exact htail _ (by omega) (savedCapBoundB t j hj)


theorem solverInitializationProcedure_spec {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ) (P : Program) (E : RAMEnv) (pc : ℕ)
    (e : ℕ → F) (m : ℕ → ℕ) (hAt : At P pc (Stmt.compile solverInitializationProcedure pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι)
    (hEnd : decoderAllocEnd t < 2 ^ E.W) (h0 : ι 0 ≠ 0)
    (hh0 : E.det 0 % 2 ^ E.W = t) (hh1 : E.det 1 % 2 ^ E.W = w) (hh2 : E.det 2 % 2 ^ E.W = N)
    (hSaved : FieldArrayStored b m (decoderSavedBase t) (2 * t) e)
    (hTail : ∀ addr, decoderSavedBase t + 2 * t ≤ addr → addr < decoderAllocEnd t → m addr = 0) :
    Sem P E pc (pc + 391) (boundaryState pc m)
      (fun k z => k ≤ 12 * decoderCapacity t + 381 ∧ ∃ m', z = boundaryState (pc + 391) m' ∧
        DecoderMetadata t w N m' ∧
        PadeRows b E (decoderRowBase t 0) (decoderRowBase t 1) (decoderRowBase t 2) (decoderRowBase t 3)
          (decoderLength t) (decoderCapacity t) m' (padeInitial e t) ∧
        RootConstants b (decoderRowBase t 0) (decoderRowBase t 6) (decoderRowBase t 1) (decoderRowBase t 7)
          (decoderRowBase t 4) (decoderRowBase t 5) (decoderCapacity t) (decoderLength t) m' ∧
        FieldArrayStored b m' (decoderSavedBase t) (2 * t) e ∧ MemoryFrame (solverInitWritable t) m m') := by
  let R := decoderRowBase t 0
  let U := decoderRowBase t 1
  let D := decoderRowBase t 2
  let C := decoderRowBase t 3
  let cap := decoderCapacity t
  let L := decoderLength t
  have hl := decoderRows_pade t
  have hcap2 : 2 ≤ cap := decoderCapacity_pos t
  have hindex : 2 * t < cap := by dsimp [cap, decoderCapacity, decoderLength]; omega
  have hmeta : (108 : ℕ) < 2 ^ E.W := by
    have hh := decoderAllocEnd_eq t
    omega
  have hword (j : ℕ) (hj : j < 8) : decoderRowBase t j + cap ≤ 2 ^ E.W := decoderRow_word E t j hj (le_of_lt hEnd)
  have hSourceWord : decoderSavedBase t + cap ≤ 2 ^ E.W := by
    have hDword := hword 2 (by norm_num)
    dsimp [decoderRowBase] at hDword
    omega
  let m1 := decoderMetadataMemory E t m
  let m2 := Function.update m1 78 (enc b 1)
  have hm1 := decoderMetadataMemory_spec E t w N m hh1 hh2
  have hm2 : DecoderMetadata t w N m2 := hm1.of_preserved (by
    intro slot hs
    have hne : slot ≠ 78 := by dsimp [decoderMetadataSlots] at hs; omega
    simp [m2, m1, hne])
  have hf01 := decoderMetadataMemory_frame E t m
  have hf12 : MemoryFrame (fun addr => addr < 128) m1 m2 := MemoryFrame.meta_update m1 78 (enc b 1) (by norm_num)
  have hf02 := MemoryFrame.trans hf01 hf12
  have hSource2 : PolynomialStored b m2 (decoderSavedBase t) cap (syndromePoly e t) :=
    (saved_syndrome_polynomialB b t e m hSaved hTail).of_frame hf02 (by intro j hj; dsimp [decoderSavedBase]; omega)
  have hZero2 (j : ℕ) (hj7 : j ≤ 7) : PolynomialStored b m2 (decoderRowBase t j) cap 0 :=
    (saved_rows_zeroB b t m hTail j hj7).of_frame hf02 (by intro i hi; exact not_lt_of_ge (le_trans (decoderRow_low t j) (by omega)))
  obtain ⟨hMetaAt, hRestRaw⟩ := At.seqStmt hAt
  have hRestAt : At P (pc + 248)
      (Stmt.compile (.seq (.code cacheUnitCode) (.seq (copyFromSlotsProcedure 74 79) (.code initialPolynomialsCode))) (pc + 248)) := by
    simpa only [Stmt.len, decoderMetadataCode_length] using hRestRaw
  obtain ⟨hUnitAt, hRest2⟩ := At.seqStmt hRestAt
  obtain ⟨hCopyAt, hInitialAt⟩ := At.seqStmt hRest2
  have hMetadata : Sem P E pc (pc + 248) (boundaryState pc m)
      (fun k z => k ≤ 248 ∧ z = boundaryState (pc + 248) m1) := by
    have hrun : runBlock decoderMetadataCode E (boundaryState pc m) = boundaryState (pc + decoderMetadataCode.length) m1 := by
      rw [decoderMetadataCode_length]
      exact decoderMetadataCode_spec E pc t m hEnd hh0
    have hs := Sem.boundary_block P E pc decoderMetadataCode m m1 hMetaAt decoderMetadataCode_noBranch hrun
    simpa only [decoderMetadataCode_length] using hs
  have hUnit : Sem P E (pc + 248) (pc + 288) (boundaryState (pc + 248) m1)
      (fun k z => k ≤ 40 ∧ z = boundaryState (pc + 288) m2) :=
    Sem.boundary_block P E _ cacheUnitCode m1 m2 hUnitAt
      (by simp [cacheUnitCode, metaReadCode, imageZeroCode, fieldInvCode, fieldMulCode, metaStoreCode, zeroRegsCode])
      (cacheUnit_spec b ι t N E _ hw hW hdet h0 hm1.dimension)
  have hCopy := copyFromSlots_spec b P E (pc + 288) 74 79 D (decoderSavedBase t) cap (syndromePoly e t) m2 hCopyAt
    (by omega) (by omega) (by omega) (by omega) (by omega) hl.Dlow (by dsimp [decoderSavedBase]; omega)
    (hword 2 (by norm_num)) hSourceWord (by left; dsimp [D, decoderRowBase]; omega) hSource2 hm2.rowD hm2.saved hm2.capacity
  obtain ⟨_, k3, z3, hRun3, hPc3, hCost3, m3, hz3, hD3, hf23raw⟩ := hCopy
  have hm3 : DecoderMetadata t w N m3 := hm2.of_preserved (by
    intro slot hs
    apply root_copy_meta hf23raw hl.Dlow
    · dsimp [decoderMetadataSlots] at hs; omega
    · dsimp [decoderMetadataSlots] at hs; omega)
  have hunit3 : m3 78 = enc b (1 : F) :=
    (root_copy_meta hf23raw hl.Dlow (by norm_num) (by norm_num)).trans (by simp [m2])
  have hR3 : PolynomialStored b m3 R cap 0 :=
    (hZero2 0 (by norm_num)).after_root_copy hl.Rlow (hl.RD.elim Or.inr Or.inl) hf23raw
  have hU3 : PolynomialStored b m3 U cap 0 :=
    (hZero2 1 (by norm_num)).after_root_copy hl.Ulow (hl.UD.elim Or.inr Or.inl) hf23raw
  have hC3 : PolynomialStored b m3 C cap 0 := (hZero2 3 (by norm_num)).after_root_copy hl.Clow hl.DC hf23raw
  let mR := Function.update m3 (R + 2 * t) (enc b 1)
  let m4 := Function.update mR C (enc b 1)
  have hPointFrame : MemoryFrame (fun addr => addr = R + 2 * t ∨ addr = C) m3 m4 :=
    MemoryFrame.trans (MemoryFrame.update_allowed _ m3 (R + 2 * t) _ (Or.inl rfl))
      (MemoryFrame.update_allowed _ _ C _ (Or.inr rfl))
  have hm4 : DecoderMetadata t w N m4 := hm3.of_preserved (by
    intro slot hs
    have hslt : slot < 128 := by dsimp [decoderMetadataSlots] at hs; omega
    apply hPointFrame
    change ¬ (slot = R + 2 * t ∨ slot = C)
    have hRlo := hl.Rlow
    have hClo := hl.Clow
    omega)
  have hunit4 : m4 78 = enc b (1 : F) := by
    have hRlo := hl.Rlow
    have hClo := hl.Clow
    simpa [m4, mR, show 78 ≠ C by omega, show 78 ≠ R + 2 * t by omega] using hunit3
  have hR4 : PolynomialStored b m4 R cap (Polynomial.X ^ (2 * t)) :=
    (hR3.zero_to_X_pow (2 * t)).of_frame (MemoryFrame.update _ C (enc b 1)) (by
      intro j hj
      have hsep := hl.RC
      change R + j ≠ C
      omega)
  have hU4 : PolynomialStored b m4 U cap 0 := hU3.of_frame hPointFrame (by
    intro j hj
    have hRsep := hl.RU
    have hCsep := hl.UC
    change ¬ (U + j = R + 2 * t ∨ U + j = C)
    omega)
  have hD4 : PolynomialStored b m4 D cap (syndromePoly e t) := hD3.of_frame hPointFrame (by
    intro j hj
    have hRsep := hl.RD
    have hCsep := hl.DC
    change ¬ (D + j = R + 2 * t ∨ D + j = C)
    omega)
  have hCzeroR : PolynomialStored b mR C cap 0 := hC3.of_frame (MemoryFrame.update _ (R + 2 * t) (enc b 1)) (by
    intro j hj
    have hsep := hl.RC
    change C + j ≠ R + 2 * t
    omega)
  have hC4 : PolynomialStored b m4 C cap 1 := by
    simpa only [Nat.add_zero, pow_zero] using hCzeroR.zero_to_X_pow 0
  have hf23 : MemoryFrame (solverInitWritable t) m2 m3 := hf23raw.mono (by
    intro addr ha
    dsimp [copyFromSlotsWritable] at ha
    dsimp [solverInitWritable, D, decoderRowBase, cap] at ha ⊢
    omega)
  have hf34 : MemoryFrame (solverInitWritable t) m3 m4 := hPointFrame.mono (by
    intro addr ha
    dsimp [solverInitWritable, R, C, decoderRowBase, cap] at ha ⊢
    dsimp only [cap] at hindex
    omega)
  have hf04 : MemoryFrame (solverInitWritable t) m m4 :=
    MemoryFrame.trans (MemoryFrame.trans (hf02.mono (fun _ ha => Or.inl ha)) hf23) hf34
  have hSaved4 : FieldArrayStored b m4 (decoderSavedBase t) (2 * t) e := hSaved.of_frame hf04 (by
    intro j hj
    dsimp [solverInitWritable, decoderRowBase, decoderSavedBase]
    omega)
  have hZero4 : PolynomialStored b m4 (decoderRowBase t 5) cap 0 :=
    (saved_rows_zeroB b t m hTail 5 (by norm_num)).of_frame hf04 (by
    intro j hj
    dsimp [solverInitWritable, decoderRowBase, decoderSavedBase]
    have hc := decoderCapacity_pos t
    omega)
  have hRows4 : PadeRows b E R U D C L cap m4 (padeInitial e t) :=
    ⟨hl, hword 0 (by norm_num), hword 1 (by norm_num), hword 2 (by norm_num), hword 3 (by norm_num),
      hR4, hU4, hD4, hC4, hm4.rowR, hm4.rowU, hm4.rowD, hm4.rowC, hm4.length, hm4.dimension, hm4.capacity⟩
  have hRoot4 : RootConstants b R (decoderRowBase t 6) U (decoderRowBase t 7) (decoderRowBase t 4) (decoderRowBase t 5) cap L m4 :=
    ⟨hm4.length, hm4.dimension, hunit4, hm4.capacity, hm4.fixedR, hm4.fixedD, hm4.fixedU, hm4.fixedC, hm4.fixedT, hm4.fixedZ, hZero4⟩
  have hCopyExact : Sem P E (pc + 288) (pc + 358) (boundaryState (pc + 288) m2)
      (fun k z => k ≤ 12 * cap + 60 ∧ z = boundaryState (pc + 358) m3) :=
    ⟨rfl, k3, z3, hRun3, hPc3, hCost3, hz3⟩
  have hInitial : Sem P E (pc + 358) (pc + 391) (boundaryState (pc + 358) m3)
      (fun k z => k ≤ 33 ∧ z = boundaryState (pc + 391) m4) :=
    Sem.boundary_block P E _ initialPolynomialsCode m3 m4 hInitialAt
      (by simp [initialPolynomialsCode, initialRowOffsetCode, metaReadCode, zeroRegsCode])
      (by
        have hp := initialPolynomials_spec b E (boundaryState (pc + 358) m3) R C L (by omega) (by omega) hl.Rlow
          (by have hh := hword 3 (by norm_num); omega) (by dsimp [L, decoderLength]; omega)
          (by have hh := hword 0 (by norm_num); dsimp [cap, decoderCapacity] at hh; omega)
          (by have hh := hword 0 (by norm_num); dsimp [cap, decoderCapacity] at hh; omega)
          hm3.rowR hm3.rowC hm3.length hunit3
        simpa [L, decoderLength, m4, mR, boundaryState, initialPolynomialsCode_length] using hp)
  have hFull := Sem.seq_bound hMetadata (fun z _ hz => by
    subst z
    exact Sem.seq_bound hUnit (fun z _ hz => by
      subst z
      exact Sem.seq_bound hCopyExact (fun z _ hz => by subst z; exact hInitial)))
  exact Sem.mono hFull (fun k z hQ => ⟨by omega, m4, hQ.2, hm4, hRows4, hRoot4, hSaved4, hf04⟩)

theorem pade_write_le_solver_init (t addr : ℕ)
    (ha : padeLoopWritable (decoderRowBase t 0) (decoderRowBase t 1) (decoderRowBase t 2) (decoderRowBase t 3) (decoderCapacity t) addr) :
    solverInitWritable t addr := by
  dsimp [padeLoopWritable, padeWritable, decoderRowBase] at ha
  dsimp [solverInitWritable, decoderRowBase]
  omega

theorem solver_saved_readonly (t j : ℕ) (hj : j < 2 * t) : ¬ solverInitWritable t (decoderSavedBase t + j) := by
  dsimp [solverInitWritable, decoderRowBase, decoderSavedBase]
  omega

theorem solver_zero_readonly (t j : ℕ) : ¬ solverInitWritable t (decoderRowBase t 5 + j) := by
  dsimp [solverInitWritable, decoderRowBase, decoderSavedBase]
  have hc := decoderCapacity_pos t
  omega

theorem pade_preserved_meta {t : ℕ} {m m' : ℕ → ℕ}
    (hf : MemoryFrame (padeLoopWritable (decoderRowBase t 0) (decoderRowBase t 1) (decoderRowBase t 2) (decoderRowBase t 3) (decoderCapacity t)) m m')
    (slot : ℕ) (hlo : 76 ≤ slot) (hhi : slot < 128) (h94 : slot ≠ 94) (h95 : slot ≠ 95) : m' slot = m slot := by
  apply hf
  have hR := decoderRow_low t 0
  have hU := decoderRow_low t 1
  have hD := decoderRow_low t 2
  have hC := decoderRow_low t 3
  dsimp [padeLoopWritable, padeWritable]
  omega

end P21Bnd

theorem RootConstants.after_pade {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    {b : Module.Basis (Fin w) (ZMod 2) F} {t : ℕ} {m m' : ℕ → ℕ}
    (h : RootConstants b (decoderRowBase t 0) (decoderRowBase t 6) (decoderRowBase t 1) (decoderRowBase t 7)
      (decoderRowBase t 4) (decoderRowBase t 5) (decoderCapacity t) (decoderLength t) m)
    (hf : MemoryFrame (padeLoopWritable (decoderRowBase t 0) (decoderRowBase t 1) (decoderRowBase t 2) (decoderRowBase t 3) (decoderCapacity t)) m m') :
    RootConstants b (decoderRowBase t 0) (decoderRowBase t 6) (decoderRowBase t 1) (decoderRowBase t 7)
      (decoderRowBase t 4) (decoderRowBase t 5) (decoderCapacity t) (decoderLength t) m' := by
  have hm (slot : ℕ) (hs : 76 ≤ slot) (hh : slot < 128) (h94 : slot ≠ 94) (h95 : slot ≠ 95) := pade_preserved_meta hf slot hs hh h94 h95
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.zero.of_frame (hf.mono (pade_write_le_solver_init t)) (by intro j hj; exact solver_zero_readonly t j)⟩
  · exact (hm 76 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.length
  · exact (hm 77 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.dimension
  · exact (hm 78 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.unit
  · exact (hm 81 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.capacity
  · exact (hm 102 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.fixedR
  · exact (hm 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.fixedD
  · exact (hm 104 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.fixedU
  · exact (hm 105 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.fixedC
  · exact (hm 106 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.fixedT
  · exact (hm 108 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h.fixedZ

namespace P21Bnd

section PinBits

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

end PinBits

section Uniqueness

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

end Uniqueness

section Slp

variable {F : Type} [Field F]

end Slp

/-- **The key solver at a memory that is zero only inside the decoder's scratch.**  Everything the
solver reads of the ambient memory lies in `[0, decoderAllocEnd t)`, so the published unbounded tail
hypothesis can be weakened to the bounded one that Theorem 6.5's clearing pass supplies. -/
theorem pinsketch_decoder_key_solverB {F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (t N : ℕ) (P : Program) (E : RAMEnv) (pc : ℕ)
    (e : ℕ → F) (m : ℕ → ℕ) (hAt : At P pc (Stmt.compile keySolverProcedure pc))
    (hw : 1 ≤ w) (hW : E.W = 8 * w) (hdet : E.det = detStd t N b ι) (ht : 1 ≤ t)
    (hEnd : decoderAllocEnd t < 2 ^ E.W) (h0 : ι 0 ≠ 0)
    (hh0 : E.det 0 % 2 ^ E.W = t) (hh1 : E.det 1 % 2 ^ E.W = w) (hh2 : E.det 2 % 2 ^ E.W = N)
    (hSaved : FieldArrayStored b m (decoderSavedBase t) (2 * t) e)
    (hTail : ∀ addr, decoderSavedBase t + 2 * t ≤ addr → addr < decoderAllocEnd t → m addr = 0) :
    Sem P E pc (pc + 960) (boundaryState pc m)
      (fun k z => k ≤ (34 * decoderCapacity t + (48 * decoderLength t + 187) * decoderLength t + 289) * decoderLength t +
          12 * decoderCapacity t + 385 ∧ ∃ m', z = boundaryState (pc + 960) m' ∧
        KeyReady b E t N e m' ∧
        MemoryFrame (solverInitWritable t) m m') := by
  obtain ⟨hInitAt, hPadeRaw⟩ := At.seqStmt hAt
  have hPadeAt : At P (pc + 391) (Stmt.compile padeSolveProcedure (pc + 391)) := by
    simpa only [solverInitializationProcedure_length] using hPadeRaw
  have hInit := solverInitializationProcedure_spec b ι t N P E pc e m hInitAt hw hW hdet hEnd h0 hh0 hh1 hh2
    hSaved hTail
  obtain ⟨_, k1, z1, hRun1, hPc1, hCost1, m1, hz1, hm1, hRows1, hRoot1, hSaved1, hf01⟩ := hInit
  have hInitExact : Sem P E pc (pc + 391) (boundaryState pc m)
      (fun k z => k ≤ 12 * decoderCapacity t + 381 ∧ z = boundaryState (pc + 391) m1) :=
    ⟨rfl, k1, z1, hRun1, hPc1, hCost1, hz1⟩
  have hPade := padeSolveProcedure_minimal_strong b ι t N P E (pc + 391)
    (decoderRowBase t 0) (decoderRowBase t 1) (decoderRowBase t 2) (decoderRowBase t 3)
    (decoderLength t) (decoderCapacity t) e m1 hPadeAt hw hW hdet ht rfl rfl hRows1 hm1.capacityParameter hm1.padeCounter
  have hFull := Sem.seq_bound hInitExact (fun z _ hz => by subst z; exact hPade)
  refine Sem.mono hFull ?_
  intro k z hQ
  obtain ⟨hk, m2, R', U', D', C', hz2, hRows2, hmin, hf12, hfoot⟩ := hQ
  have hRoot2 := hRoot1.after_pade hf12
  have hSaved2 := hSaved1.of_frame (hf12.mono (pade_write_le_solver_init t)) (solver_saved_readonly t)
  have hm (slot : ℕ) (hs : 76 ≤ slot) (hh : slot < 128) (h94 : slot ≠ 94) (h95 : slot ≠ 95) :=
    pade_preserved_meta hf12 slot hs hh h94 h95
  have hrange : ∀ j < decoderCapacity t, padeWritable (decoderRowBase t 0) (decoderRowBase t 1)
      (decoderRowBase t 2) (decoderRowBase t 3) (decoderCapacity t) (C' + j) := by
    intro j hj
    apply (hfoot (C' + j)).mp
    dsimp [padeWritable]
    omega
  have hdisj := (decoderQueue0_pade_separated t).gcd_output_disjoint (decoderRow_low t 8)
    (by have h := decoderCapacity_pos t; omega) ht hrange
  have hReady : KeyReady b E t N e m2 := by
    refine ⟨hRoot2, hSaved2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, C', hRows2.ptr75, hRows2.layout.Clow, hRows2.Cword,
      hRows2.curC, hdisj⟩
    · exact (hm 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hm1.saved
    · exact (hm 80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hm1.capacityParameter
    · exact (hm 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hm1.universeSize
    · exact (hm 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hm1.firstQueue
    · exact (hm 85 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hm1.output
    · exact (hm 86 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hm1.verification
    · exact (hm 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hm1.fixedQ1
  exact ⟨by omega, m2, hz2, hReady, MemoryFrame.trans hf01 (hf12.mono (pade_write_le_solver_init t))⟩

end P21Bnd

end LinearSetReconciliation327.Main


