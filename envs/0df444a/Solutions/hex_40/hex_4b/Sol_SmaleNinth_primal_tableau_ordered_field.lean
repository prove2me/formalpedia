-- Prove2me | solution 1 for SmaleNinth.primal_tableau_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:32:12.851969+00:00
-- url     : https://prove2.me/submissions/c1232be4-ef54-4ba4-b4a4-29a589678d5f

-- Adapted from OpenAI's PrimalTable.lean and PassesRAM.lean (Apache-2.0).
import Definitions.hex_60.hex_8a.Def_OAILP_Recovery_PrimalTableCode
import Definitions.hex_56.hex_88.Def_OAILP_Recovery_PrimalHeader
import Definitions.hex_17.hex_5f.Def_OAILP_Recovery_SlackRAM
import Definitions.hex_fb.hex_8a.Def_OAILP_RAM_CallableRawTapes
import Definitions.hex_80.hex_d2.Def_OAILP_Elimination_Augmented
import Definitions.hex_66.hex_45.Def_OAILP_Geometry_GramEncoding
import Definitions.hex_ac.hex_b1.Def_OAILP_Geometry_UniformTable
import Theorems.hex_9b.hex_4a.Thm_OAI_Optimization_LinearProgramming_PrimalDual_OutputPass_scanFromRegs_correct
import Theorems.hex_d1.hex_b5.Thm_OAI_Optimization_LinearProgramming_Recovery_InitialPair_copy_to_spec
import Theorems.hex_2c.hex_a9.Thm_OAI_Optimization_LinearProgramming_Recovery_PairBuilder_dense_encoded
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery
open OAI.Optimization.LinearProgramming.Recovery.PrimalOutput OAI.Optimization.LinearProgramming.PrimalDual
open scoped Matrix

private theorem subtractTape {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (x y : Fin n → K) (a b dst ar br dr nr : ℕ) (s : Memory K)
    (hra : 6 ≤ ar) (hrb : 6 ≤ br) (hrd : 6 ≤ dr) (hrn : 6 ≤ nr)
    (hA : s.index ar = a) (hB : s.index br = b) (hD : s.index dr = dst) (hsz : s.index nr = n)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hd : 4 ≤ dst)
    (sa : a+n ≤ dst) (sb : b+n ≤ dst)
    (rx : ∀ i : Fin n, s.data (a+i.val) = x i) (ry : ∀ i : Fin n, s.data (b+i.val) = y i) :
    ∃ t, Block.Eval (Memory.AllData (fun _ : K => True))
        (OutputPass.scanFromRegs .difference ar br dr nr) s (10*n+6) t ∧
      (∀ i : Fin n, t.data (dst+i.val) = x i - y i) ∧
      (∀ k, 4 ≤ k → (k < dst ∨ dst+n ≤ k) → t.data k = s.data k) ∧
      (∀ k, 6 ≤ k → t.index k = s.index k) := by
  let result (j : ℕ) := s.data (a+j) - s.data (b+j)
  obtain ⟨t, run, _, output, frame, indices⟩ := OutputPass.scanFromRegs_correct
    (P := fun _ : K => True) .difference n a b dst ar br dr nr s (fun _ => True.intro)
    True.intro hra hrb hrd hrn hA hB hD hsz ha hb hd (.inr (.inr (.inl sa))) (.inr (.inr (.inl sb)))
    (fun _ => s.data 3) result rfl (fun _ _ => rfl) (fun _ _ => rfl) (by simp)
    (fun _ _ => True.intro) (fun _ _ => True.intro)
  have invariants : (Tape.Good (fun _ : K => True)) = Memory.AllData (fun _ : K => True) := by
    funext state
    apply propext
    exact ⟨fun _ _ => True.intro, fun _ _ => True.intro⟩
  refine ⟨t, by simpa [invariants] using run, ?_,
    fun k hk sep => frame k hk (.inr sep), indices⟩
  intro i
  exact (output i.val i.isLt (by decide)).trans (congrArg₂ Sub.sub (rx i) (ry i))

theorem solution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m+1) → K)
    (s : Memory K) (raw atW cap : ℕ) (headers : Header m d raw atW cap s)
    (origin : SlackRAM.InputAt s raw A b) (wdata : ∀ j : Fin (m+1), s.data (atW+j.val) = w j)
    (high : 7 ≤ raw) (sep : raw+(m*d+m) ≤ atW) :
    ∃ t k, k ≤ assembleTime m d ∧ Block.Eval (Memory.AllData (fun _ : K => True)) assemble s k t ∧
      RawTapes t (tableauBase atW m) 208 cap
        (encodedGramInput (Elimination.augmentedRows A (b-Fin.tail w))) [d+1,m] ∧
      t.index 210 = pointBase atW m d ∧ t.index 211 = d := by
  let base := tableauBase atW m
  have br (i : Fin m) : s.data (raw+m*d+i.val) = b i := by
    simpa only [Nat.add_assoc] using origin.2 i
  have wr (i : Fin m) : s.data (atW+1+i.val) = Fin.tail w i := by
    rw [show atW+1+i.val = atW+i.succ.val by change atW+1+i.val=atW+(i.val+1); omega]
    exact wdata i.succ
  obtain ⟨u, diff, rhs, df, di⟩ := subtractTape b (Fin.tail w) (raw+m*d) (atW+1) base 220 221 222 28 s
    (by decide) (by decide) (by decide) (by decide) headers.bSource headers.wSource headers.rhsBase headers.originalRows
    (by omega) (by omega) (by dsimp [base, tableauBase]; omega)
    (by dsimp [base, tableauBase]; omega) (by dsimp [base, tableauBase]; omega) br wr
  have original : uniformRect m d raw u = A := by
    ext i j
    have v := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at v
    have below : raw+i.val*d+j.val < base := by dsimp [base, tableauBase]; omega
    exact (df _ (by omega) (Or.inl below)).trans (by simpa only [Nat.add_assoc] using origin.1 i j)
  obtain ⟨t, k, hk, transpose, rect, tf, ti⟩ := InitialPair.copy_to_spec (fun _ : K => True)
    u raw (base+m) d m high (by dsimp [base, tableauBase]; omega) diff.safe_end
    ((di 31 (by decide)).trans headers.rows) ((di 33 (by decide)).trans headers.columns)
    ((di 35 (by decide)).trans headers.transpose) ((di 40 (by decide)).trans headers.matrix)
    ((di 41 (by decide)).trans headers.stride)
  rw [original] at rect
  have table : uniformRect (d+1) m base t = Elimination.augmentedRows A (b-Fin.tail w) := by
    ext j i
    refine Fin.cases ?_ (fun a => ?_) j
    · change t.data (base+0*m+i.val) = (b-Fin.tail w) i
      rw [Nat.zero_mul, Nat.add_zero]
      exact (tf _ (by dsimp [base, tableauBase]; omega) (Or.inl (by omega))).trans (rhs i)
    · change t.data (base+(a.val+1)*m+i.val) = A i a
      have eq := congrFun (congrFun rect a) i
      change t.data (base+m+a.val*m+i.val) = A i a at eq
      rw [show base+(a.val+1)*m+i.val = base+m+a.val*m+i.val by ring]
      exact eq
  have keep (j : ℕ) (lo : 50 ≤ j) : t.index j = s.index j :=
    (ti j (by unfold InitialPair.CopyIndex; omega)).trans (di j (by omega))
  have wordLength : (encodedGramInput (Elimination.augmentedRows A (b-Fin.tail w))).length = (d+1)*m := by
    simp [encodedGramInput]
  have rawTape : RawTapes t base 208 cap
      (encodedGramInput (Elimination.augmentedRows A (b-Fin.tail w))) [d+1,m] := by
    refine ⟨(keep 55 (by decide)).trans headers.array, by simpa only [wordLength] using (keep 56 (by decide)).trans headers.words,
      (keep 57 (by decide)).trans headers.dimensionArray, (keep 58 (by decide)).trans headers.dimensionWords,
      (keep 60 (by decide)).trans headers.capacity, PairBuilder.dense_encoded t _ table, ?_⟩
    intro j hj
    have two : j < 2 := by simpa using hj
    interval_cases j <;> first | exact (keep 208 (by decide)).trans headers.solverRows | exact (keep 209 (by decide)).trans headers.solverColumns
  exact ⟨t, _, Nat.add_le_add_left hk _, diff.seq transpose, rawTape,
    (keep 210 (by decide)).trans headers.destination, (keep 211 (by decide)).trans headers.objectiveWidth⟩
