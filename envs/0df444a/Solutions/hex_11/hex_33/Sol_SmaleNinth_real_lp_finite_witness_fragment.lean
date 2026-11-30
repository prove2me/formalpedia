-- Prove2me | solution 1 for SmaleNinth.real_lp_finite_witness_fragment
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T20:24:41.912251+00:00
-- url     : https://prove2.me/submissions/15ffef5c-ee7f-4ccc-a8e9-d225d1b5fe54
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f0.hex_a9.Def_OAILP_Recovery_FinalDual
import Definitions.hex_68.hex_56.Def_OAILP_Recovery_FinalPrimalCode
import Definitions.hex_06.hex_30.Def_OAILP_PrimalDual_InputSize
import Theorems.hex_34.hex_4e.Thm_SmaleNinth_dual_readout_from_virtual_bank
import Theorems.hex_32.hex_69.Thm_SmaleNinth_primal_readout_ordered_field
import Theorems.hex_6f.hex_9c.Thm_SmaleNinth_fixed_access_finite_boot
import Theorems.hex_ae.hex_e9.Thm_SmaleNinth_real_normalized_witness_worker
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.OfFn

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Recovery

private def orientation : Cond := Odd.cond (.addrLT 159 156)

private def signal (primal : Bool) : Fragment :=
  .ofBlock (.seq (.op (.addrConst (Odd.slot 159) 0)) (.op (.addrConst (Odd.slot 156) primal.toNat)))

private instance signalAccess (primal : Bool) : (signal primal).FixedAccess := by
  unfold signal
  infer_instance

private theorem signal_run (primal : Bool) (s : Memory ℝ) :
    ∃ t, (signal primal).Run (fun _ : ℝ => True) s 2 t ∧ orientation.test t = primal ∧
      t.data = s.data ∧ ∀ i, i ≠ Odd.slot 159 → i ≠ Odd.slot 156 → t.index i = s.index i := by
  let u := s.putIndex (Odd.slot 159) 0
  let t := u.putIndex (Odd.slot 156) primal.toNat
  have step1 : Block.Eval (Memory.AllData (fun _ : ℝ => True))
      (.op (.addrConst (Odd.slot 159) 0)) s 1 u :=
    .op_addrConst _ _ _ (fun _ => True.intro) (fun _ => True.intro)
  have step2 : Block.Eval (Memory.AllData (fun _ : ℝ => True))
      (.op (.addrConst (Odd.slot 156) primal.toNat)) u 1 t :=
    .op_addrConst _ _ _ (fun _ => True.intro) (fun _ => True.intro)
  refine ⟨t, Fragment.Run.ofBlock (step1.seq step2), ?_, rfl, ?_⟩
  · cases primal <;> simp [orientation, Odd.cond, Cond.test, t, u, Memory.putIndex, Odd.slot]
  · intro i h1 h2
    simp [t, u, Memory.putIndex, h1, h2]

private def WitnessOutput {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (z : Memory ℝ) : Prop :=
  (orientation.test z = true ∧ ∃ x : Fin d → ℝ, Feasible A b x ∧
    (∀ i : Fin d, z.data i.val = x i) ∧ z.index 16 = 0 ∧ z.index 17 = 0) ∨
  (orientation.test z = false ∧ ∃ (src : ℕ) (y : Fin m → ℝ), m ≤ src ∧ z.index 14 = src ∧
    z.index 15 = m ∧ (∀ i : Fin m, z.data (src+2*i.val) = y i) ∧ Certificate A b y ∧ b ⬝ᵥ y = -1)

private theorem WitnessOutput.transfer {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {z t : Memory ℝ} (h : WitnessOutput A b z) (data : t.data = z.data)
    (indices : ∀ i ≤ 400, t.index i = z.index i) : WitnessOutput A b t := by
  have test : orientation.test t = orientation.test z := by
    change decide (t.index (Odd.slot 159) < t.index (Odd.slot 156)) =
      decide (z.index (Odd.slot 159) < z.index (Odd.slot 156))
    rw [indices (Odd.slot 159) (by decide), indices (Odd.slot 156) (by decide)]
  simpa only [WitnessOutput, data, indices 14 (by decide), indices 15 (by decide),
    indices 16 (by decide), indices 17 (by decide), test] using h

theorem solution :
    ∃ (f : Fragment) (C E : ℕ),
      ∀ (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ), 0 < m → 0 < d →
        ∃ z, f.Run (fun _ : ℝ => True) (start [m, d] (lpInput A b)).memory
          (polyBound C E (m + d)) z ∧
          (((Odd.cond (.addrLT 159 156)).test z = true ∧
              ∃ x : Fin d → ℝ, Feasible A b x ∧
                (∀ i : Fin d, z.data i.val = x i) ∧ z.index 16 = 0 ∧ z.index 17 = 0) ∨
           ((Odd.cond (.addrLT 159 156)).test z = false ∧
              ∃ (src : ℕ) (y : Fin m → ℝ), m ≤ src ∧ z.index 14 = src ∧ z.index 15 = m ∧
                (∀ i : Fin m, z.data (src + 2 * i.val) = y i) ∧
                Certificate A b y ∧ b ⬝ᵥ y = -1)) := by
  obtain ⟨worker, C, E, workerFixed, find⟩ := SmaleNinth.real_normalized_witness_worker
  obtain ⟨dual, dualFixed, prepareDual⟩ := SmaleNinth.dual_readout_from_virtual_bank (K := ℝ)
  letI : worker.FixedAccess := workerFixed
  letI : dual.FixedAccess := dualFixed
  let reset := Odd.leaf (.op (.addrConst 159 0))
  haveI : reset.FixedAccess := by unfold reset Odd.leaf; infer_instance
  let primalCode := PrimalOutput.program.seq (signal true)
  let dualCode := dual.seq (signal false)
  let dispatch := Fragment.branch orientation primalCode dualCode
  let whole := worker.seq (reset.seq dispatch)
  haveI : whole.FixedAccess := by unfold whole dispatch primalCode dualCode; infer_instance
  obtain ⟨ordinary, C', E', boot⟩ := SmaleNinth.fixed_access_finite_boot (K := ℝ) whole 400 (2*C) E
  refine ⟨ordinary, C', E', ?_⟩
  intro m d A b hm hd
  obtain ⟨native, caller, raw, atW, cap, limit, primal, w, started, foot, two, space, stored, high, sep,
    bound, source, rows, columns, capAt, pointAt, modeAt, values, witness, clock⟩ := find m d A b hm hd
  let caller' := caller.putIndex 159 0
  let P := fun _ : ℝ => True
  have resetting : reset.Run P (Odd.memory native caller) 4 (Odd.memory native caller') :=
    Odd.leaf_run P native (fun _ => True.intro)
      (Block.Eval.op_addrConst (safe := Memory.AllData P) caller 159 0 (fun _ => True.intro) (fun _ => True.intro))
  have choose : orientation.test (Odd.memory native caller') = primal := by
    rw [orientation, Odd.cond_test]
    cases primal <;> simp [Cond.test, caller', Memory.putIndex, modeAt]
  have final : ∃ z, (reset.seq dispatch).Run P (Odd.memory native caller) (polyBound C E (m+d)) z ∧
      WitnessOutput A b z := by
    cases primal
    · have cert : Certificate A b (Fin.tail w) ∧ b ⬝ᵥ Fin.tail w = -1 := by simpa using witness
      obtain ⟨z, run, data, addr, count⟩ := prepareDual native caller' m atW
        (by simpa [caller', Memory.putIndex] using rows) (by simpa [caller', Memory.putIndex] using pointAt)
      obtain ⟨t, mark, tag, data', keep⟩ := signal_run false z
      have executed := resetting.seq (Fragment.Run.branchFalse choose primalCode (run.seq mark))
      have size : m ≤ Odd.slot (atW+1) := by unfold Odd.slot; omega
      have wire (i : Fin m) : t.data (Odd.slot (atW+1)+2*i.val) = (Fin.tail w) i := by
        rw [data', data, show Odd.slot (atW+1)+2*i.val = Odd.slot (atW+i.succ.val) by
          unfold Odd.slot; change 2*(atW+1)+1+2*i.val = 2*(atW+(i.val+1))+1; omega, Odd.data_slot]
        exact values i.succ
      exact ⟨t, executed.mono (by omega), Or.inr ⟨tag, Odd.slot (atW+1), Fin.tail w, size,
        (keep 14 (by decide) (by decide)).trans addr, (keep 15 (by decide) (by decide)).trans count,
        wire, cert.1, cert.2⟩⟩
    · obtain ⟨x, answer, feasible⟩ : ∃ x, Elimination.solve A (b-Fin.tail w) = some x ∧ Feasible A b x := by
        simpa using witness
      have limitStill (j : ℕ) : caller'.index j ≤ limit := by
        by_cases eq : j = 159 <;> simp [caller', Memory.putIndex, eq, bound]
      obtain ⟨z, run, data, tag, clear⟩ := SmaleNinth.primal_readout_ordered_field
        A b w native caller' raw atW cap limit hm hd foot two space stored values high sep limitStill
        (by simpa [caller', Memory.putIndex] using source) (by simpa [caller', Memory.putIndex] using rows)
        (by simpa [caller', Memory.putIndex] using columns) (by simpa [caller', Memory.putIndex] using capAt)
        (by simpa [caller', Memory.putIndex] using pointAt) x answer
      obtain ⟨t, mark, isPrimal, data', keep⟩ := signal_run true z
      have executed := resetting.seq (Fragment.Run.branchTrue choose (run.seq mark) dualCode)
      exact ⟨t, executed.mono (by omega), Or.inl ⟨isPrimal, x, feasible, fun j => by rw [data', data j],
        (keep 16 (by decide) (by decide)).trans tag, (keep 17 (by decide) (by decide)).trans clear⟩⟩
  obtain ⟨z, last, output⟩ := final
  have executed := started.seq last
  have time : polyBound C E (m+d) + polyBound C E (m+d) = polyBound (2*C) E (m+d) := by
    unfold polyBound
    rw [Nat.mul_assoc, two_mul]
  rw [time] at executed
  have length : (lpInput A b).length = m*d+m := by
    unfold lpInput
    rw [List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn]
    have rowLengths : List.length ∘ (fun i : Fin m => List.ofFn (A i)) = fun _ => d := by
      funext i
      exact List.length_ofFn
    rw [rowLengths, List.ofFn_const, List.sum_replicate_nat]
  obtain ⟨t, quantified, data, indices⟩ := boot m d (lpInput A b) z length executed
  exact ⟨t, quantified, output.transfer data indices⟩
