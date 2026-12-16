-- Prove2me | Definitions.hex_4c.hex_25.Def_CVQC_Compiler_4613863376
-- name    : CVQC_Compiler_4613863376
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:12:21.355833+00:00
-- url     : https://prove2.me/theorems/4c251e4d-420c-5d9d-bc2d-2af981d105dd
-- title:
--   Real circuit compilation and native encoding correctness
-- statement:
--   - **Real Circuit Compiler.** Place an elementary compiled instruction on the global register. All T calls use the same precision word and share a phase wire and workspace.
--   - **Real Compiler Native Encoding.** A description of the compiled H/CCZ circuit in the published prover instruction model.
--   - **Bounded Stack Native Indices.** Cell position and fixed symbol kind from an arbitrarily large wire number.
--   - **Final Compiler Reduction.** A signed preparation analysis gives the native comparison needed by Theorem 14.5 by testing both its accepted law and its acceptance mass.
--
--   The corresponding formal source files are [Lem_QSampVerif_RealCircuitCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCircuitCompiler.lean), [Lem_QSampVerif_RealCompilerNativeEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCompilerNativeEncoding.lean), [Lem_QSampVerif_BoundedStackNativeIndices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackNativeIndices.lean), [Lem_QSampVerif_FinalCompilerReduction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FinalCompilerReduction.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCircuitCompiler.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_f4.hex_80.Def_CVQC_QuantumCircuits_406c54402f
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_58.hex_9f.Def_CVQC_QuantumCircuits_78a26fb0a2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCircuitCompiler


set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Place an elementary compiled instruction on the global register. All T calls use the same
precision word and share a phase wire and workspace. -/
def compileRealInstr {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits))) :
    Instr n → List (RealInstr (ambientWidth n bits))
  | .h i => [.h (ambientData n bits i)]
  | .s i => RealInstr.czWord (ambientData n bits i) (ambientPhase n bits) (ambientSpare n bits) ++
      RealInstr.cxWord (ambientData n bits i) (ambientPhase n bits) (ambientSpare n bits)
  | .t i => tWord.map (RealInstr.embed (placement bits i))
  | .x i => RealInstr.xWord (ambientData n bits i) (ambientZero n bits) (ambientSpare n bits)
  | .cnot i j _ => RealInstr.cxWord (ambientData n bits i) (ambientData n bits j) (ambientSpare n bits)

/-- Apply the instruction compiler in execution order. -/
def compileRealCircuit {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (c : List (Instr n)) : List (RealInstr (ambientWidth n bits)) :=
  c.flatMap (compileRealInstr bits tWord)

theorem compileRealInstr_length {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits))) (g : Instr n) :
    (compileRealInstr bits tWord g).length ≤ max 30 tWord.length := by
  cases g <;> simp [compileRealInstr]

theorem compileRealCircuit_length {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (c : List (Instr n)) : (compileRealCircuit bits tWord c).length ≤ c.length * max 30 tWord.length := by
  induction c with
  | nil => simp [compileRealCircuit]
  | cons g gs ih =>
    change (compileRealInstr bits tWord g ++ compileRealCircuit bits tWord gs).length ≤
      (gs.length + 1) * max 30 tWord.length
    rw [List.length_append, Nat.add_mul, one_mul]
    have h := compileRealInstr_length bits tWord g
    omega

private theorem cvqcPrivate1_embed_distinct {m n : ℕ} (wire : Fin m ↪ Fin n) (g : RealInstr m)
    (h : g.DistinctWires) : (g.embed wire).DistinctWires := by
  cases g with
  | h => trivial
  | ccz i j k => exact ⟨wire.injective.ne h.1, wire.injective.ne h.2.1, wire.injective.ne h.2.2⟩

theorem compileRealInstr_distinct {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (hT : ∀ k ∈ tWord, k.DistinctWires) (g : Instr n) :
    ∀ k ∈ compileRealInstr bits tWord g, k.DistinctWires := by
  cases g with
  | h i => simp [compileRealInstr, RealInstr.DistinctWires]
  | s i =>
    intro k hk
    simp only [compileRealInstr, List.mem_append] at hk
    rcases hk with hk | hk
    · exact RealInstr.czWord_distinct _ _ _ (ambientData_ne_phase n bits i)
        (ambientData_ne_spare n bits i) (ambientPhase_ne_spare n bits) k hk
    · exact RealInstr.cxWord_distinct _ _ _ (ambientData_ne_phase n bits i)
        (ambientData_ne_spare n bits i) (ambientPhase_ne_spare n bits) k hk
  | t i =>
    intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact cvqcPrivate1_embed_distinct _ _ (hT a ha)
  | x i =>
    have hI : ambientData n bits i ≠ ambientZero n bits :=
      fun h => ambientData_not_mem_blank n bits i (h ▸ ambientZero_mem_blank n bits)
    exact RealInstr.xWord_distinct _ _ _ hI (ambientData_ne_spare n bits i) (ambientZero_ne_spare n bits)
  | cnot i j hij =>
    exact RealInstr.cxWord_distinct _ _ _ ((ambientData n bits).injective.ne hij)
      (ambientData_ne_spare n bits i) (ambientData_ne_spare n bits j)

theorem compileRealCircuit_distinct {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (hT : ∀ k ∈ tWord, k.DistinctWires) (c : List (Instr n)) :
    ∀ k ∈ compileRealCircuit bits tWord c, k.DistinctWires := by
  intro k hk
  obtain ⟨g, _, hk⟩ := List.mem_flatMap.mp hk
  exact compileRealInstr_distinct bits tWord hT g k hk

private abbrev cvqcPrivate1_workspaceState {n : ℕ} (bits : ℕ) (ψ : QState n) : Qubits (ambientWidth n bits) → ℝ :=
  rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ

private noncomputable def cvqcPrivate1_workspaceVec {n : ℕ} (bits : ℕ) (ψ : QState n) :
    EuclideanSpace ℝ (Qubits (ambientWidth n bits)) := WithLp.toLp 2 (cvqcPrivate1_workspaceState bits ψ)

private noncomputable def cvqcPrivate1_logicalVec {n : ℕ} (ψ : QState n) : EuclideanSpace ℝ (Qubits n × Bool) :=
  WithLp.toLp 2 (realifyState ψ)

private theorem cvqcPrivate1_norm_logicalVec_sq {n : ℕ} (ψ : QState n) :
    ‖cvqcPrivate1_logicalVec ψ‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [cvqcPrivate1_logicalVec, WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type]
  simp only [realifyState_marginal]

private theorem cvqcPrivate1_norm_logicalVec_gate {n : ℕ} (g : Instr n) (ψ : QState n) :
    ‖cvqcPrivate1_logicalVec (g.apply ψ)‖ = ‖cvqcPrivate1_logicalVec ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [cvqcPrivate1_norm_logicalVec_sq, cvqcPrivate1_norm_logicalVec_sq]
  exact runLayered_preserves_born_weight [[g]] ψ

/-- A certified initialized T approximation suffices for every target instruction.
The four Clifford instructions are exact. -/
theorem compileRealInstr_error {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hT : ∀ v : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix tWord) (Matrix.toEuclideanLin (initialization bits) v) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) v)‖ ≤ ε * ‖v‖)
    (g : Instr n) (ψ : QState n) :
    ‖RealInstr.wordCLM (compileRealInstr bits tWord g) (cvqcPrivate1_workspaceVec bits ψ) -
      cvqcPrivate1_workspaceVec bits (g.apply ψ)‖ ≤ ε * ‖cvqcPrivate1_logicalVec ψ‖ := by
  rw [RealInstr.wordCLM_eq_evalWord]
  simp only [cvqcPrivate1_workspaceVec, WithLp.ofLp_toLp]
  cases g with
  | h i =>
    have h := rebitWithWorkspace_h (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) i
      (ambientData_ne_phase n bits i) (ambientData_not_mem_blank n bits i) ψ
    simp only [compileRealInstr, RealInstr.evalWord_singleton, h, sub_self, norm_zero]
    positivity
  | s i =>
    have h := rebitWithWorkspace_s (ambientData n bits) (ambientPhase n bits) (ambientSpare n bits)
      (ambientBlank n bits) i (ambientData_ne_phase n bits) (ambientPhase_not_mem_blank n bits)
      (ambientData_ne_spare n bits i) (ambientPhase_ne_spare n bits) ψ
    simp only [compileRealInstr, h, sub_self, norm_zero]
    positivity
  | t i => exact norm_rebitWithWorkspace_t_sub_le bits i tWord ε hε hT ψ
  | x i =>
    have h := rebitWithWorkspace_x (ambientData n bits) (ambientPhase n bits) (ambientZero n bits)
      (ambientSpare n bits) (ambientBlank n bits) i (ambientData_ne_phase n bits i)
      (ambientData_not_mem_blank n bits i) (ambientZero_mem_blank n bits) (ambientData_ne_spare n bits i)
      (ambientZero_ne_spare n bits) ψ
    simp only [compileRealInstr, h, sub_self, norm_zero]
    positivity
  | cnot i j hij =>
    have h := rebitWithWorkspace_cnot (ambientData n bits) (ambientPhase n bits) (ambientSpare n bits)
      (ambientBlank n bits) i j hij (ambientData_ne_phase n bits j) (ambientData_not_mem_blank n bits j)
      (ambientData_ne_spare n bits i) (ambientData_ne_spare n bits j) ψ
    simp only [compileRealInstr, h, sub_self, norm_zero]
    positivity

private theorem cvqcPrivate1_wordCLM_append_eval {n : ℕ} (u v : List (RealInstr n))
    (x : EuclideanSpace ℝ (Qubits n)) :
    RealInstr.wordCLM (u ++ v) x = RealInstr.wordCLM v (RealInstr.wordCLM u x) := by
  simp only [RealInstr.wordCLM_eq_evalWord, RealInstr.evalWord_append]

/-- Hybrid estimate for the full compiled word. Every approximate physical gate is
norm preserving on the entire register. The local approximation only needs to be proved
on ideal prefix states, where all workspace is still clean. -/
theorem compileRealCircuit_error {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hT : ∀ v : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix tWord) (Matrix.toEuclideanLin (initialization bits) v) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) v)‖ ≤ ε * ‖v‖)
    (c : List (Instr n)) (ψ : QState n) (v : EuclideanSpace ℝ (Qubits (ambientWidth n bits))) :
    ‖RealInstr.wordCLM (compileRealCircuit bits tWord c) v - cvqcPrivate1_workspaceVec bits (runLayer c ψ)‖ ≤
      ‖v - cvqcPrivate1_workspaceVec bits ψ‖ + (c.length : ℝ) * ε * ‖cvqcPrivate1_logicalVec ψ‖ := by
  induction c generalizing v ψ with
  | nil => simp [compileRealCircuit, runLayer, RealInstr.wordCLM_eq_evalWord]
  | cons g gs ih =>
    let U := RealInstr.wordCLM (compileRealInstr bits tWord g)
    have hStep : ‖U v - cvqcPrivate1_workspaceVec bits (g.apply ψ)‖ ≤
        ‖v - cvqcPrivate1_workspaceVec bits ψ‖ + ε * ‖cvqcPrivate1_logicalVec ψ‖ := by
      rw [show U v - cvqcPrivate1_workspaceVec bits (g.apply ψ) =
        U (v - cvqcPrivate1_workspaceVec bits ψ) + (U (cvqcPrivate1_workspaceVec bits ψ) - cvqcPrivate1_workspaceVec bits (g.apply ψ)) by
          rw [map_sub]
          abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ (compileRealInstr_error bits tWord ε hε hT g ψ))
      exact (RealInstr.norm_wordCLM_apply _ _).le
    change ‖RealInstr.wordCLM (compileRealInstr bits tWord g ++ compileRealCircuit bits tWord gs) v -
        cvqcPrivate1_workspaceVec bits (runLayer gs (g.apply ψ))‖ ≤ _
    rw [cvqcPrivate1_wordCLM_append_eval]
    refine (ih (g.apply ψ) (U v)).trans ?_
    rw [cvqcPrivate1_norm_logicalVec_gate]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (‖v - cvqcPrivate1_workspaceVec bits ψ‖ + ε * ‖cvqcPrivate1_logicalVec ψ‖) +
          (gs.length : ℝ) * ε * ‖cvqcPrivate1_logicalVec ψ‖ := add_le_add hStep le_rfl
      _ = _ := by ring

/-- The physical output law, starting the real word on the all-zero computational basis. -/
noncomputable def compiledReadoutLaw (C : TargetCircuit) (bits : ℕ)
    (tWord : List (RealInstr (width bits))) : Option Str → ℝ :=
  realBornReadout
    (WithLp.toLp 2 (RealInstr.run (compileRealCircuit bits tWord C.circ.flatten) (fun _ => false)) :
      EuclideanSpace ℝ (Qubits (ambientWidth C.n bits))) (ambientReadout bits C)

private theorem cvqcPrivate1_compiledReadoutLaw_eq (C : TargetCircuit) (bits : ℕ)
    (tWord : List (RealInstr (width bits))) :
    compiledReadoutLaw C bits tWord =
      realBornReadout (RealInstr.wordCLM (compileRealCircuit bits tWord C.circ.flatten)
        (cvqcPrivate1_workspaceVec bits (zeroState C.n))) (ambientReadout bits C) := by
  unfold compiledReadoutLaw
  rw [RealInstr.wordCLM_eq_evalWord]
  simp only [cvqcPrivate1_workspaceVec, WithLp.ofLp_toLp, rebitWithWorkspace_zeroState]
  rfl

/-- The concrete target output error is at most the number of gates times the initialized
error of the one local T word. The readout keeps exactly the original output wires. -/
theorem compiledReadoutLaw_tv_le (C : TargetCircuit) (bits : ℕ)
    (tWord : List (RealInstr (width bits))) (ε : ℝ) (hε : 0 ≤ ε)
    (hT : ∀ v : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix tWord) (Matrix.toEuclideanLin (initialization bits) v) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) v)‖ ≤ ε * ‖v‖) :
    tvDist (compiledReadoutLaw C bits tWord) C.pushSome ≤ C.circ.flatten.length * ε := by
  let ψ := zeroState C.n
  let v := cvqcPrivate1_workspaceVec bits ψ
  have hZero : ‖v‖ = 1 := norm_ambientRebit_zeroState C.n bits
  have hLogical : ‖cvqcPrivate1_logicalVec ψ‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [cvqcPrivate1_norm_logicalVec_sq]
    simp [ψ, zeroState, apply_ite]
  let y := RealInstr.wordCLM (compileRealCircuit bits tWord C.circ.flatten) v
  have hY : ‖y‖ = 1 := (RealInstr.norm_wordCLM_apply _ _).trans hZero
  let z := cvqcPrivate1_workspaceVec bits (runLayered C.circ ψ)
  have hZ : ‖z‖ = 1 := norm_ambientRebit_target bits C
  have hRef : realBornReadout z (ambientReadout bits C) = C.pushSome :=
    realBornReadout_ambient_reference bits C
  rw [cvqcPrivate1_compiledReadoutLaw_eq, ← hRef]
  refine (realBornReadout_tv_le y z hY hZ (ambientReadout bits C)).trans ?_
  have h := compileRealCircuit_error bits tWord ε hε hT C.circ.flatten ψ v
  rw [← runLayered_eq_runLayer_flatten, hLogical, mul_one] at h
  simpa only [v, sub_self, norm_zero, zero_add] using h

/-- Precision for the concrete real compiler, with the target's number of gates and the
security scale from the final protocol. -/
def targetTicketBits (lam : ℕ) (C : TargetCircuit) : ℕ :=
  realCompilerTicketBits (2 * protocolScale lam C.encode.length) C.circ.flatten.length

/-- The compiled word, including the shared realification and amplification workspace. -/
def compiledTargetWord (lam : ℕ) (C : TargetCircuit) : List (RealInstr (ambientWidth C.n (targetTicketBits lam C))) :=
  compileRealCircuit (targetTicketBits lam C) (amplifiedTWord (targetTicketBits lam C)) C.circ.flatten

/-- The compiler's exact output distribution on the original target output alphabet. -/
noncomputable def compiledTargetLaw (lam : ℕ) (C : TargetCircuit) : Option Str → ℝ :=
  compiledReadoutLaw C (targetTicketBits lam C) (amplifiedTWord (targetTicketBits lam C))

/-- The explicit H/CCZ word fits the compilation error in the final protocol. -/
theorem compiledTargetLaw_tv_le (lam : ℕ) (C : TargetCircuit) :
    tvDist (compiledTargetLaw lam C) C.pushSome ≤
      Real.exp (-(protocolScale lam C.encode.length : ℝ)) := by
  let bits := targetTicketBits lam C
  let ε := Real.sqrt (240 / (2 : ℝ) ^ bits)
  have hBits : 1 ≤ bits := realCompilerTicketBits_pos ..
  refine (compiledReadoutLaw_tv_le C bits (amplifiedTWord bits) ε (Real.sqrt_nonneg _)
    (norm_amplifiedTWord_initialized_error bits hBits)).trans ?_
  exact realCompilerTicketBits_protocol_error (protocolScale lam C.encode.length) C.circ.flatten.length

/-- The real circuit has at most the target's gate count times a linear number of gates
in the chosen precision. -/
theorem compiledTargetWord_length (lam : ℕ) (C : TargetCircuit) :
    (compiledTargetWord lam C).length ≤
      C.circ.flatten.length * (9000 * (targetTicketBits lam C + 1) + 5000) := by
  let bits := targetTicketBits lam C
  refine (compileRealCircuit_length bits (amplifiedTWord bits) C.circ.flatten).trans ?_
  exact Nat.mul_le_mul_left _ (max_le (by omega) (amplifiedTWord_length bits))

theorem compiledTargetWord_distinct (lam : ℕ) (C : TargetCircuit) :
    ∀ k ∈ compiledTargetWord lam C, k.DistinctWires := by
  let bits := targetTicketBits lam C
  exact compileRealCircuit_distinct bits _ (amplifiedTWord_distinct bits) C.circ.flatten

theorem compiledTargetLaw_none (lam : ℕ) (C : TargetCircuit) : compiledTargetLaw lam C none = 0 := by
  simp [compiledTargetLaw, compiledReadoutLaw, realBornReadout, ambientReadout]

theorem compiledTargetLaw_nonneg (lam : ℕ) (C : TargetCircuit) (z : Option Str) :
    0 ≤ compiledTargetLaw lam C z := by
  unfold compiledTargetLaw compiledReadoutLaw realBornReadout
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

/-- The compiled circuit supplies a normalized accepted-string law to the native protocol. -/
theorem compiledTargetLaw_hasSum_some (lam : ℕ) (C : TargetCircuit) :
    HasSum (fun s => compiledTargetLaw lam C (some s)) 1 := by
  let bits := targetTicketBits lam C
  let y := RealInstr.wordCLM (compiledTargetWord lam C) (cvqcPrivate1_workspaceVec bits (zeroState C.n))
  have hy : ‖y‖ = 1 := (RealInstr.norm_wordCLM_apply _ _).trans (norm_ambientRebit_zeroState C.n bits)
  have hWeights : ∑ x, (y.ofLp x) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow]
  have h := hasSum_read_history (ambientReadout bits C) (fun x => (y.ofLp x) ^ 2)
  rw [hWeights] at h
  have hLaw : HasSum (compiledTargetLaw lam C) 1 := by
    unfold compiledTargetLaw
    rw [cvqcPrivate1_compiledReadoutLaw_eq]
    exact h
  have hSome := hLaw.summable.comp_injective (Option.some_injective Str)
  have hAll := hasSum_option_real (compiledTargetLaw lam C) hSome.hasSum
  have hTotal := hAll.tsum_eq.symm.trans hLaw.tsum_eq
  rw [compiledTargetLaw_none, add_zero] at hTotal
  rw [← hTotal]
  exact hSome.hasSum

end QSampVerif.RealCompilerLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCompilerNativeEncoding


set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity

/-- A description of the compiled H/CCZ circuit in the published prover instruction model. -/
def compiledTargetCircuit (lam : ℕ) (C : TargetCircuit) : TargetCircuit where
  n := ambientWidth C.n (targetTicketBits lam C)
  circ := nativeLayeredWord (compiledTargetWord lam C)
  outW := C.outW.map (ambientData C.n (targetTicketBits lam C))

theorem compiledTargetCircuit_valid (lam : ℕ) (C : TargetCircuit) (hC : C.Valid) :
    (compiledTargetCircuit lam C).Valid := by
  refine ⟨?_, nativeLayeredWord_valid _⟩
  exact hC.1.map (ambientData C.n (targetTicketBits lam C)).injective

theorem compiledTargetCircuit_gate_bound (lam : ℕ) (C : TargetCircuit) :
    numInstr (compiledTargetCircuit lam C).circ ≤
      35 * C.circ.flatten.length * (9000 * (targetTicketBits lam C + 1) + 5000) := by
  change numInstr (nativeLayeredWord (compiledTargetWord lam C)) ≤ _
  refine (nativeLayeredWord_numInstr _).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (compiledTargetWord_length lam C)

private theorem cvqcPrivate2_list_readout_map {α β : Type*} (ls : List α) (f : α → β) :
    (List.ofFn fun j : Fin ls.length => f (ls.get j)) = ls.map f := by
  change List.ofFn (f ∘ ls.get) = _
  rw [← List.map_ofFn]
  simp

private theorem cvqcPrivate2_pushSome_eq_sum_map (C : TargetCircuit) (z : Option Str) :
    C.pushSome z = ∑ x : Qubits C.n, if some (C.outW.map x) = z then
      ‖runLayered C.circ (zeroState C.n) x‖ ^ 2 else 0 := by
  cases z with
  | none => simp [TargetCircuit.pushSome]
  | some s =>
    simp only [TargetCircuit.pushSome, Option.some.injEq]
    by_cases hs : ∃ y : Qubits C.outW.length, List.ofFn y = s
    · obtain ⟨y, rfl⟩ := hs
      simp only [List.ofFn_inj, Fintype.sum_ite_eq', TargetCircuit.outputDist]
      congr 1
      funext x
      rw [← cvqcPrivate2_list_readout_map]
      simp only [List.ofFn_inj, funext_iff]
    · push Not at hs
      simp only [if_neg (hs _), Finset.sum_const_zero]
      symm
      exact Finset.sum_eq_zero fun x _ => by rw [← cvqcPrivate2_list_readout_map, if_neg (hs _)]

/-- The Clifford+T serialization preserves the real circuit's Born distribution exactly. -/
theorem compiledTargetCircuit_pushSome (lam : ℕ) (C : TargetCircuit) :
    (compiledTargetCircuit lam C).pushSome = compiledTargetLaw lam C := by
  let bits := targetTicketBits lam C
  let word := compiledTargetWord lam C
  let ψ : Qubits (ambientWidth C.n bits) → ℝ := fun x => if x = (fun _ => false) then 1 else 0
  have hInit : zeroState (ambientWidth C.n bits) = fun x => (ψ x : ℂ) := by
    funext x
    by_cases h : x = fun _ => false <;> simp [zeroState, ψ, h]
  have hState : runLayered (nativeLayeredWord word) (zeroState (ambientWidth C.n bits)) =
      fun x => (RealInstr.run word (fun _ => false) x : ℂ) := by
    rw [hInit]
    exact runLayered_nativeLayeredWord word (compiledTargetWord_distinct lam C) ψ
  have hRead (x : Qubits (ambientWidth C.n bits)) :
      some ((C.outW.map (ambientData C.n bits)).map x) = ambientReadout bits C x := by
    rw [List.map_map]
    unfold ambientReadout
    exact congrArg some (cvqcPrivate2_list_readout_map C.outW (x ∘ ambientData C.n bits)).symm
  funext z
  rw [cvqcPrivate2_pushSome_eq_sum_map]
  change (∑ x : Qubits (ambientWidth C.n bits),
    if some ((C.outW.map (ambientData C.n bits)).map x) = z then
      ‖runLayered (nativeLayeredWord word) (zeroState (ambientWidth C.n bits)) x‖ ^ 2 else 0) = _
  rw [hState]
  simp only [hRead, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

/-- Restatement of the compiler's error in the same target distribution interface
that is used by the resampling compiler. -/
theorem compiledTargetCircuit_tv_le (lam : ℕ) (C : TargetCircuit) :
    tvDist (compiledTargetCircuit lam C).pushSome C.pushSome ≤
      Real.exp (-(protocolScale lam C.encode.length : ℝ)) := by
  rw [compiledTargetCircuit_pushSome]
  exact compiledTargetLaw_tv_le lam C

end QSampVerif.RealCompilerLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackNativeIndices


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 UnaryTupleArithmetic

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

def fieldHeader (Λ σ : Type) [Fintype Λ] [Fintype σ] : ℕ := Fintype.card Λ + Fintype.card σ

def cellStride (Γ : K → Type) [∀ k, Fintype (Γ k)] : ℕ := Fintype.card (Σ k : K, Γ k)

omit [DecidableEq K] in
theorem fieldCount_affine (cap : ℕ) :
    fieldCount Γ Λ σ cap = fieldHeader Λ σ + cap * cellStride Γ := by
  rw [fieldCount_eq]
  simp [fieldHeader, cellStride, Fintype.card_sigma]

/-- Cell position and fixed symbol kind from an arbitrarily large wire number. -/
def positionNumber (Γ : K → Type) (Λ σ : Type) [∀ k, Fintype (Γ k)] [Fintype Λ] [Fintype σ] (i : ℕ) : ℕ :=
  (i - fieldHeader Λ σ) / cellStride Γ

def kindNumber (Γ : K → Type) (Λ σ : Type) [∀ k, Fintype (Γ k)] [Fintype Λ] [Fintype σ] (i : ℕ) : ℕ :=
  if i < fieldHeader Λ σ then i else fieldHeader Λ σ + (i - fieldHeader Λ σ) % cellStride Γ

omit [DecidableEq K] in
def kindField : FieldKind Γ Λ σ ≃ Field Γ Λ σ 1 where
  toFun
    | .inl l => .inl l
    | .inr (.inl v) => .inr (.inl v)
    | .inr (.inr ⟨k, a⟩) => .inr (.inr ⟨k, 0, a⟩)
  invFun := fieldKind
  left_inv x := by rcases x with l | (v | ⟨k, a⟩) <;> rfl
  right_inv x := by
    rcases x with l | (v | ⟨k, i, a⟩)
    · rfl
    · rfl
    · have hi : i = 0 := Subsingleton.elim ..
      subst i
      rfl

def kindIndex : FieldKind Γ Λ σ ≃ Fin (fieldCount Γ Λ σ 1) :=
  kindField.trans (fieldIndex 1)

omit [DecidableEq K] in
private theorem cvqcPrivate3_fieldNumber_components {cap : ℕ} (o : Field Γ Λ σ cap) :
    positionNumber Γ Λ σ (fieldIndex cap o).val = fieldPosition o ∧
      kindNumber Γ Λ σ (fieldIndex cap o).val = (kindIndex (fieldKind o)).val := by
  rcases o with l | (v | ⟨k, p, a⟩)
  · rw [fieldIndex_label]
    have h := (Fintype.equivFin Λ l).isLt
    have hn : (Fintype.equivFin Λ l).val < fieldHeader Λ σ := by unfold fieldHeader; omega
    simp [positionNumber, kindNumber, fieldPosition, Nat.sub_eq_zero_of_le hn.le, hn,
      kindIndex, kindField, fieldKind, fieldIndex_label]
  · rw [fieldIndex_state]
    have h := (Fintype.equivFin σ v).isLt
    have hn : Fintype.card Λ + (Fintype.equivFin σ v).val < fieldHeader Λ σ := by unfold fieldHeader; omega
    simp [positionNumber, kindNumber, fieldPosition, Nat.sub_eq_zero_of_le hn.le, hn,
      kindIndex, kindField, fieldKind, fieldIndex_state]
  · rw [fieldIndex_cell]
    let aIdx := (Fintype.equivFin (Σ k : K, Γ k) ⟨k, a⟩).val
    have hIdx : aIdx < cellStride Γ := (Fintype.equivFin (Σ k : K, Γ k) ⟨k, a⟩).isLt
    have hPos : 0 < cellStride Γ := by omega
    change positionNumber Γ Λ σ (Fintype.card Λ + (Fintype.card σ + (aIdx + cellStride Γ * p.val))) = p.val ∧
      kindNumber Γ Λ σ (Fintype.card Λ + (Fintype.card σ + (aIdx + cellStride Γ * p.val))) =
        (kindIndex (.inr (.inr ⟨k, a⟩))).val
    rw [show Fintype.card Λ + (Fintype.card σ + (aIdx + cellStride Γ * p.val)) =
        fieldHeader Λ σ + (aIdx + cellStride Γ * p.val) from by simp [fieldHeader, Nat.add_assoc]]
    have hge : ¬fieldHeader Λ σ + (aIdx + cellStride Γ * p.val) < fieldHeader Λ σ := by omega
    refine ⟨?_, ?_⟩
    · simp only [positionNumber, Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ hPos,
        Nat.div_eq_of_lt hIdx, zero_add]
    · rw [kindNumber, if_neg hge, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hIdx]
      change fieldHeader Λ σ + aIdx = (fieldIndex 1 (.inr (.inr ⟨k, 0, a⟩))).val
      rw [fieldIndex_cell]
      simp [fieldHeader, aIdx, Nat.add_assoc]

omit [DecidableEq K] in
theorem fieldPosition_eq_number (cap : ℕ) (i : Fin (fieldCount Γ Λ σ cap)) :
    fieldPosition ((fieldIndex cap).symm i) = positionNumber Γ Λ σ i := by
  rw [← (cvqcPrivate3_fieldNumber_components ((fieldIndex cap).symm i)).1, Equiv.apply_symm_apply]

omit [DecidableEq K] in
theorem fieldKind_eq_number (cap : ℕ) (i : Fin (fieldCount Γ Λ σ cap)) :
    (kindIndex (fieldKind ((fieldIndex cap).symm i))).val = kindNumber Γ Λ σ i := by
  rw [← (cvqcPrivate3_fieldNumber_components ((fieldIndex cap).symm i)).2, Equiv.apply_symm_apply]

abbrev tableClassCount (M : Λ → Stmt Γ Λ σ) : ℕ :=
  (4 * maxReadDepth M + 3) * (2 * maxReadDepth M + 2) * fieldCount Γ Λ σ 1

def tableClassIndex (M : Λ → Stmt Γ Λ σ) :
    WindowClass (maxReadDepth M) × FieldKind Γ Λ σ ≃ Fin (tableClassCount M) :=
  ((finProdFinEquiv.prodCongr kindIndex).trans finProdFinEquiv)

def tableClassNumber (M : Λ → Stmt Γ Λ σ) (cap i : ℕ) : ℕ :=
  let pos := positionNumber Γ Λ σ i
  let c := windowClass (maxReadDepth M) cap pos
  kindNumber Γ Λ σ i + fieldCount Γ Λ σ 1 *
    (c.2.val + (2 * maxReadDepth M + 2) * c.1.val)

omit [DecidableEq K] in
theorem tableClassNumber_eq_index (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (i : Fin (fieldCount Γ Λ σ cap)) :
    tableClassNumber M cap i =
      (tableClassIndex M (windowClass (maxReadDepth M) cap (fieldPosition ((fieldIndex cap).symm i)),
        fieldKind ((fieldIndex cap).symm i))).val := by
  rw [fieldPosition_eq_number, tableClassNumber, ← fieldKind_eq_number cap i]
  rfl

omit [DecidableEq K] in
theorem tableClassNumber_bound (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (i : Fin (fieldCount Γ Λ σ cap)) :
    tableClassNumber M cap i < tableClassCount M := by
  rw [tableClassNumber_eq_index]
  exact Fin.isLt _

theorem bitTable_eq_classNumber (M : Λ → Stmt Γ Λ σ) (cap : ℕ) (i : Fin (fieldCount Γ Λ σ cap)) :
    let c := (tableClassIndex M).symm ⟨tableClassNumber M cap i, tableClassNumber_bound M cap i⟩
    bitTable M cap i = classBitTable M c.1 c.2 := by
  funext r
  have hIndex : (⟨tableClassNumber M cap i, tableClassNumber_bound M cap i⟩ : Fin (tableClassCount M)) =
      tableClassIndex M (windowClass (maxReadDepth M) cap (fieldPosition ((fieldIndex cap).symm i)),
        fieldKind ((fieldIndex cap).symm i)) := Fin.ext (tableClassNumber_eq_index M cap i)
  rw [hIndex, Equiv.symm_apply_apply]
  exact bitTable_eq_class M cap i r

omit [DecidableEq K] in
theorem fieldCount_hasProgram {k : ℕ} {cap : (Fin k → ℕ) → ℕ} (hCap : HasProgram cap) :
    HasProgram (fun a => fieldCount Γ Λ σ (cap a)) := by
  have he : (fun a => fieldCount Γ Λ σ (cap a)) =
      fun a => fieldHeader Λ σ + cap a * cellStride Γ := funext (fun _ => fieldCount_affine _)
  rw [he]
  exact add (constant _) (mul hCap (constant _))

omit [DecidableEq K] in
theorem positionNumber_hasProgram {k : ℕ} {i : (Fin k → ℕ) → ℕ} (hi : HasProgram i) :
    HasProgram (fun a => positionNumber Γ Λ σ (i a)) :=
  UnaryFixedDivision.div (sub hi (constant _)) _

omit [DecidableEq K] in
theorem kindNumber_hasProgram {k : ℕ} {i : (Fin k → ℕ) → ℕ} (hi : HasProgram i) :
    HasProgram (fun a => kindNumber Γ Λ σ (i a)) :=
  ifLt hi (constant _) hi (add (constant _) (UnaryFixedDivision.mod (sub hi (constant _)) _))

omit [DecidableEq K] in
theorem tableClassNumber_hasProgram {k : ℕ} (M : Λ → Stmt Γ Λ σ)
    {cap i : (Fin k → ℕ) → ℕ} (hCap : HasProgram cap) (hi : HasProgram i) :
    HasProgram (fun a => tableClassNumber M (cap a) (i a)) := by
  let D := maxReadDepth M
  let pos := fun a => positionNumber Γ Λ σ (i a)
  have hPos : HasProgram pos := positionNumber_hasProgram hi
  let repCap := fun a => ((windowClass D (cap a) (pos a)).1).val
  let repPos := fun a => ((windowClass D (cap a) (pos a)).2).val
  have hRepCap : HasProgram repCap := by
    have he : repCap = fun a => if pos a < 2 * D + 1 then Min.min (cap a) (4 * D + 2)
        else 2 * D + 1 + Min.min (cap a - pos a) (D + 1) := by
      funext a
      by_cases h : pos a < 2 * D + 1
      · simp only [repCap, windowClass, dif_pos h, if_pos h]
      · simp only [repCap, windowClass, dif_neg h, if_neg h]
    rw [he]
    exact ifLt hPos (constant _) (min hCap (constant _))
      (add (constant _) (min (sub hCap hPos) (constant _)))
  have hRepPos : HasProgram repPos := by
    have he : repPos = fun a => if pos a < 2 * D + 1 then pos a else 2 * D + 1 := by
      funext a
      by_cases h : pos a < 2 * D + 1
      · simp only [repPos, windowClass, dif_pos h, if_pos h]
      · simp only [repPos, windowClass, dif_neg h, if_neg h]
    rw [he]
    exact ifLt hPos (constant _) hPos (constant _)
  exact add (kindNumber_hasProgram hi) (mul (constant _) (add hRepPos (mul (constant _) hRepCap)))

/-- Address calculation for the configurable cells of a local stack window. -/
def relevantNumber (radius pos j : ℕ) : ℕ :=
  if j < radius then j else pos - radius + (j - radius)

private theorem cvqcPrivate3_relevantNumber_eq_get (radius pos : ℕ) (j : Fin (3 * radius + 1)) :
    relevantNumber radius pos j =
      (relevantCells radius pos).get (Fin.cast (relevantCells_length radius pos).symm j) := by
  rw [List.get_eq_getElem]
  have hj : j.val < (relevantCells radius pos).length := by
    rw [relevantCells_length]
    exact j.isLt
  change relevantNumber radius pos j = (relevantCells radius pos)[j.val]
  simp only [relevantNumber, relevantCells]
  by_cases h : j.val < radius
  · rw [if_pos h, List.getElem_append_left (by simpa using h), List.getElem_range]
  · rw [if_neg h, List.getElem_append_right (by simpa using Nat.le_of_not_gt h),
      List.getElem_map, List.getElem_range, List.length_range]

/-- The cell address of an input to a local transition slot. -/
def routePosition (M : Λ → Stmt Γ Λ σ) (i j : ℕ) : ℕ :=
  relevantNumber (maxReadDepth M) (positionNumber Γ Λ σ i) (positionNumber Γ Λ σ j)

/-- Numerical routing function used by the transition circuit serializer. -/
def routeNumber (M : Λ → Stmt Γ Λ σ) (cap i j : ℕ) : Option ℕ :=
  if j < fieldHeader Λ σ then some j
  else
    let pos := routePosition M i j
    if pos < cap then some (kindNumber Γ Λ σ j + cellStride Γ * pos) else none

omit [DecidableEq K] in
theorem bitRoute_eq_number (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (i : Fin (fieldCount Γ Λ σ cap)) (j : Fin (lookupArity M)) :
    (bitRoute M cap i j).map Fin.val = routeNumber M cap i j := by
  obtain ⟨v, rfl⟩ := (fieldIndex (Γ := Γ) (Λ := Λ) (σ := σ) (3 * maxReadDepth M + 1)).surjective j
  simp only [bitRoute, Equiv.symm_apply_apply, Option.map_map]
  rcases v with l | (v | ⟨k, p, a⟩)
  · have hl : (Fintype.equivFin Λ l).val < fieldHeader Λ σ := by
      have h := (Fintype.equivFin Λ l).isLt
      unfold fieldHeader
      omega
    simp [routeNumber, fieldRoute, fieldIndex_label, hl]
  · have hv : Fintype.card Λ + (Fintype.equivFin σ v).val < fieldHeader Λ σ := by
      have h := (Fintype.equivFin σ v).isLt
      unfold fieldHeader
      omega
    simp [routeNumber, fieldRoute, fieldIndex_state, hv]
  · let u : Field Γ Λ σ (3 * maxReadDepth M + 1) := .inr (.inr ⟨k, p, a⟩)
    have hu := cvqcPrivate3_fieldNumber_components u
    have hj : ¬(fieldIndex _ u).val < fieldHeader Λ σ := by
      simp only [u, fieldIndex_cell, fieldHeader]
      omega
    simp only [routeNumber, if_neg hj, routePosition, hu.1, hu.2, u, fieldPosition, fieldKind]
    rw [← fieldPosition_eq_number cap i, cvqcPrivate3_relevantNumber_eq_get]
    split
    next h =>
      rw [fieldRoute, dif_pos h]
      simp [fieldIndex_cell, kindIndex, kindField, cellStride, Nat.add_assoc]
    next h =>
      rw [fieldRoute, dif_neg h]
      rfl

omit [DecidableEq K] in
theorem routePosition_hasProgram {k : ℕ} (M : Λ → Stmt Γ Λ σ)
    {i j : (Fin k → ℕ) → ℕ} (hi : HasProgram i) (hj : HasProgram j) :
    HasProgram (fun a => routePosition M (i a) (j a)) := by
  have hp := positionNumber_hasProgram (Γ := Γ) (Λ := Λ) (σ := σ) hi
  have hq := positionNumber_hasProgram (Γ := Γ) (Λ := Λ) (σ := σ) hj
  exact ifLt hq (constant _) hq (add (sub hp (constant _)) (sub hq (constant _)))


end

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FinalCompilerReduction


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity RealCompilerLayout

private theorem cvqcPrivate4_compiledTarget_sampleLaw (lam : ℕ) (C : TargetCircuit) :
    sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) 0 =
      (compiledTargetCircuit lam C).pushSome := by
  funext z
  cases z <;> simp [sampleOrRejectLaw, TargetCircuit.pushSome]

/-- A signed preparation analysis gives the native comparison needed by Theorem 14.5
by testing both its accepted law and its acceptance mass. -/
theorem compiledNativeTrial_advantage_le (D : QDistinguisher) (lam : ℕ) (C : TargetCircuit)
    (μ : Option Str → ℝ) (hμ : HasSum μ 1) (Y : Str → ℝ) (hY : Summable Y) (εsrc εnat : ℝ)
    (hDirect : |acceptedExpectation D (fun s => μ (some s) - Y s)| ≤ εsrc)
    (hFlag : |acceptedExpectation acceptedFlagDistinguisher (fun s => μ (some s) - Y s)| ≤ εsrc)
    (hNative : ∑' s, |Y s - (∑' t, Y t) * (compiledTargetCircuit lam C).pushSome (some s)| ≤ εnat) :
    advantage D μ (sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) (μ none)) ≤
      2 * εsrc + εnat := by
  exact advantage_le_compiled_of_signed_output D μ hμ _ Y (compiledTargetCircuit lam C).pushSome_hasSum_some
    (fun s => (compiledTargetCircuit lam C).pushSome_nonneg (some s)) hY εsrc εnat hDirect hFlag hNative

/-- Theorem 14.5 follows from completeness and soundness of the implemented native
protocol and its exact-coin comparison experiment, with no exact compilation assumption.
The explicit compiled circuit supplies its own normalized target law and error bound. -/
theorem finalProtocol_of_nativeTrials
    (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover)
    (hV : V.IsPPT) (hP : IsQPTProver Pstar)
    (ν : Prover → ℕ → TargetCircuit → Option Str → ℝ)
    (hHonest : ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := Real.exp (-(protocolScale lam C.encode.length : ℝ))
      let experiment := ν (Pstar lam C) lam C
      HasSum experiment 1 ∧ experiment none ≤ ε ∧
        tvDist experiment (compiledTargetCircuit lam C).pushSome ≤ ε ∧
        tvDist (outDist V (Pstar lam C) lam C) experiment ≤ ε)
    (hSound : ∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
      ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
        let ε := Real.exp (-(protocolScale lam C.encode.length : ℝ))
        let experiment := ν P lam C
        HasSum experiment 1 ∧
          advantage D experiment
            (sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) (experiment none)) ≤ ε ∧
          tvDist (outDist V P lam C) experiment ≤ ε) :
    ∃ (V' : ClassicalVerifier) (P' : ℕ → TargetCircuit → Prover) (c : ℝ),
      V'.IsPPT ∧ IsQPTProver P' ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V' (P' lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V' (P' lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V' P lam C) (idealDist V' P lam C) ≤ Real.exp (-(c * lam))) := by
  refine finalProtocol_of_compiled_bounds V Pstar hV hP
    (fun lam C s => (compiledTargetCircuit lam C).pushSome (some s)) ν ?_ ?_ ?_
  · intro lam C _
    exact ⟨(compiledTargetCircuit lam C).pushSome_hasSum_some, fun s =>
      (compiledTargetCircuit lam C).pushSome_nonneg (some s)⟩
  · obtain ⟨lam₀, h⟩ := hHonest
    refine ⟨lam₀, fun lam C hLam hC => ?_⟩
    have ⟨hNorm, hReject, hNative, hImpl⟩ := h lam C hLam hC
    simpa only [cvqcPrivate4_compiledTarget_sampleLaw] using
      And.intro hNorm ⟨hReject, hNative, hImpl, compiledTargetCircuit_tv_le lam C⟩
  · intro q
    obtain ⟨lam₀, h⟩ := hSound q
    refine ⟨lam₀, fun lam C hLam hC P hPSize D hDSize => ?_⟩
    have ⟨hNorm, hNative, hImpl⟩ := h lam C hLam hC P hPSize D hDSize
    simpa only [cvqcPrivate4_compiledTarget_sampleLaw] using
      And.intro hNorm ⟨hNative, hImpl, compiledTargetCircuit_tv_le lam C⟩

/-- A fixed constant multiplying the native bounds is absorbed into the
security threshold. The same verifier, prover and exponent apply to
every admissible adversary polynomial. -/
theorem finalProtocol_of_nativeOutputBounds
    (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover) (hV : V.IsPPT) (hP : IsQPTProver Pstar)
    (K : ℝ)
    (hHonest : ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := K * Real.exp (-(protocolScale lam C.encode.length : ℝ))
      outDist V (Pstar lam C) lam C none ≤ ε ∧
      tvDist (outDist V (Pstar lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε)
    (hSound : ∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
      ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
        let ε := K * Real.exp (-(protocolScale lam C.encode.length : ℝ))
        let actual := outDist V P lam C
        advantage D actual (sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) (actual none)) ≤ ε) :
    V.IsPPT ∧ IsQPTProver Pstar ∧ ∃ (c : ℝ), 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V (Pstar lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V (Pstar lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V P lam C) (idealDist V P lam C) ≤ Real.exp (-(c * lam))) := by
  let b : ℕ := ⌈2*(K+1)⌉₊
  have hRate (lam g : ℕ) (hl : b ≤ lam) :
      (K+1)*Real.exp (-(protocolScale lam g : ℝ)) ≤ Real.exp (-((1/2 : ℝ)*lam)) := by
    have hb : 2*(K+1) ≤ (lam : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hl)
    have hm : (lam : ℝ) ≤ (protocolScale lam g : ℝ) := by
      exact_mod_cast (by unfold protocolScale; omega : lam ≤ protocolScale lam g)
    calc
      _ ≤ Real.exp ((lam : ℝ)/2) * Real.exp (-(lam : ℝ)) :=
        mul_le_mul (by linarith [Real.add_one_le_exp ((lam : ℝ)/2)]) (Real.exp_le_exp.mpr (by linarith))
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hV,hP,1/2,by norm_num,?_,?_⟩
  · obtain ⟨threshold,h⟩ := hHonest
    refine ⟨max b threshold,?_⟩
    intro lam hLam C hC
    obtain ⟨hR,hN⟩ := h lam C ((le_max_right _ _).trans hLam) hC
    let compiled (s : Str) := (compiledTargetCircuit lam C).pushSome (some s)
    let actual := outDist V (Pstar lam C) lam C
    have hTransfer := compiledOutput_correctness_le V (Pstar lam C) lam C compiled
      (compiledTargetCircuit lam C).pushSome_hasSum_some actual (outDist_hasSum V (Pstar lam C) lam C)
    have hComp := compiledTargetCircuit_tv_le lam C
    rw [show sampleOrRejectLaw compiled 0 = (compiledTargetCircuit lam C).pushSome from cvqcPrivate4_compiledTarget_sampleLaw lam C] at hTransfer
    have hRate' := hRate lam C.encode.length ((le_max_left _ _).trans hLam)
    have hExp := Real.exp_pos (-(protocolScale lam C.encode.length : ℝ))
    have hSelf : tvDist actual actual = 0 := by simp [tvDist]
    have hClose := hTransfer.2
    change tvDist actual C.pushSome ≤ tvDist actual actual +
      tvDist actual (compiledTargetCircuit lam C).pushSome + tvDist (compiledTargetCircuit lam C).pushSome C.pushSome at hClose
    rw [hSelf,zero_add] at hClose
    exact ⟨by linarith, hClose.trans (by linarith)⟩
  · intro q
    obtain ⟨threshold,h⟩ := hSound q
    refine ⟨max b threshold,?_⟩
    intro lam hLam C hC P hPSize D hDSize
    have hNative := h lam C ((le_max_right _ _).trans hLam) hC P hPSize D hDSize
    let compiled (s : Str) := (compiledTargetCircuit lam C).pushSome (some s)
    let actual := outDist V P lam C
    have hTransfer := compiledOutput_soundness_le D V P lam C compiled
      (compiledTargetCircuit lam C).pushSome_hasSum_some (fun s => (compiledTargetCircuit lam C).pushSome_nonneg (some s))
      actual (outDist_hasSum V P lam C)
    rw [show sampleOrRejectLaw compiled 0 = (compiledTargetCircuit lam C).pushSome from cvqcPrivate4_compiledTarget_sampleLaw lam C] at hTransfer
    have hComp := compiledTargetCircuit_tv_le lam C
    have hRate' := hRate lam C.encode.length ((le_max_left _ _).trans hLam)
    apply hTransfer.trans
    change advantage D actual (sampleOrRejectLaw compiled (actual none)) + 2*tvDist actual actual + _ ≤ _
    have hSelf : tvDist actual actual = 0 := by simp [tvDist]
    rw [hSelf]
    linarith

end QSampVerif

end


