-- Prove2me | solution 1 for section5_classical_controlled_subtractor
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T19:53:35.946737+00:00
-- url     : https://prove2.me/submissions/d5f42993-65ed-41f1-8492-dc4e04a4bb84

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_2b.hex_b1.Def_Section5Verified_Section5ClassicalArithmeticRealization
import Definitions.hex_a3.hex_ce.Def_Section5Verified_Section5ClassicalGateFoundation
import Definitions.hex_8f.hex_45.Def_Section5Verified_Section5LcgArithmeticFoundation
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Mathlib
import Theorems.hex_b4.hex_dc.Thm_Aux_w54_arith_ctrlAddInPlaceCircuit_implements
import Theorems.hex_41.hex_27.Thm_Aux_w54_arith_ctrlAddInPlaceFn_ctrlSubInPlaceFn
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership

/-! Concrete reversible Boolean gates and their computational-basis semantics. -/









theorem section5_not_matrix_action (y z : Qubits 1) :
    (Gate.ofMatrix1 pauliX).mat y z=if y=section5_bit_flip z then 1 else 0 := by
  have heq : y=section5_bit_flip z ↔ y 0=!(z 0) := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; fin_cases i; exact h
  change (if y 0=z 0 then (0:ℂ) else 1)=_
  simp only [heq]
  cases hy : y 0 <;> cases hz : z 0 <;> simp [hy,hz]

theorem section5_cnot_matrix_action (y z : Qubits 2) :
    (Gate.ofMatrix2 cnot).mat y z=if y=section5_cnot_perm z then 1 else 0 := by
  have heq : y=section5_cnot_perm z ↔ y 0=z 0 ∧ y 1=xor (z 1) (z 0) := by
    constructor
    · intro h; exact ⟨congrFun h 0,congrFun h 1⟩
    · intro h; funext i; fin_cases i
      · exact h.1
      · exact h.2
  change (if y 0=z 0 ∧ y 1=xor (z 1) (z 0) then (1:ℂ) else 0)=_
  simp only [heq]



theorem section5_toffoli_matrix_action (y z : Qubits 3) :
    section5_toffoli_gate.mat y z=if y=section5_toffoli_perm z then 1 else 0 := by
  have heq : y=section5_toffoli_perm z ↔ y 0=z 0 ∧ y 1=z 1 ∧ y 2=xor (z 2) (z 0 && z 1) := by
    constructor
    · intro h; exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · intro h; funext i; fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  change (if y 0=z 0 ∧ y 1=z 1 ∧ y 2=xor (z 2) (z 0 && z 1) then (1:ℂ) else 0)=_
  simp only [heq]

























































end
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership Thm49Primitives

/-! Reusing the accepted arithmetic circuits in the actual classical postprocessing gate set. -/





theorem section5_rev_map_wires_size {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gatesRev m) :
    (section5_rev_map_wires e c).size=c.size := by simp [section5_rev_map_wires,Circuit.size]

theorem section5_rev_map_wires_unitary {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gatesRev m) :
    (section5_rev_map_wires e c).unitary=embedOp c.unitary e := by
  induction c with
  | nil => simp [section5_rev_map_wires,Circuit.unitary,embedOp_one]
  | cons g c ih =>
    simp only [section5_rev_map_wires,List.map_cons,circuit_unitary_cons] at ih ⊢
    rw [ih,embedOp_mul,embedOp_embedOp]

theorem section5_rev_realizable_id (m : ℕ) : section5_RevRealizable (LayeredCircuit.id m) := by
  refine ⟨[],by simp [Circuit.size],?_⟩
  simp [Circuit.unitary]

theorem section5_rev_realizable_seq {m : ℕ} {a b : LayeredCircuit m}
    (ha : section5_RevRealizable a) (hb : section5_RevRealizable b) :
    section5_RevRealizable (a.seq b) := by
  obtain ⟨c,hc,hcu⟩ := ha
  obtain ⟨d,hd,hdu⟩ := hb
  refine ⟨c++d,?_,?_⟩
  · simpa only [Circuit.size,List.length_append,LayeredCircuit.seq_size] using add_le_add hc hd
  · rw [circuit_unitary_append,hcu,hdu,LayeredCircuit.seq_unitary]

theorem section5_rev_realizable_map_wires {m n : ℕ} (e : Fin m ↪ Fin n) {lc : LayeredCircuit m}
    (h : section5_RevRealizable lc) : section5_RevRealizable (lc.mapWires e) := by
  obtain ⟨c,hc,hcu⟩ := h
  refine ⟨section5_rev_map_wires e c,?_,?_⟩
  · simpa only [section5_rev_map_wires_size,LayeredCircuit.mapWires_size] using hc
  · rw [section5_rev_map_wires_unitary,hcu,LayeredCircuit.mapWires_unitary]



theorem section5_rev_realizable_cnot {m : ℕ} (a t : Fin m) (hat : a ≠ t) :
    section5_RevRealizable (cnotGate a t hat) := by
  refine ⟨[section5_rev_cnot (wire2Emb a t hat)],by norm_num [Circuit.size,cnotGate],?_⟩
  simp only [cnotGate,LayeredCircuit.single_unitary,cnotApp,gate2App]
  simp [Circuit.unitary,section5_rev_cnot]

theorem section5_rev_realizable_toffoli3 : section5_RevRealizable toffoli3 := by
  refine ⟨[section5_rev_toffoli (Function.Embedding.refl _)],by norm_num [Circuit.size],?_⟩
  rw [toffoli3_unitary]
  have hmat : section5_toffoli_gate.mat=toffoliMat := by
    ext y z
    exact section5_toffoli_matrix_action y z
  have hfull {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) :
      embedOp M (Function.Embedding.refl _)=M := by
    ext y z
    simp [embedOp,Function.comp_def]
  simp only [Circuit.unitary,section5_rev_toffoli,List.map_cons,List.map_nil,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.prod_cons,List.prod_nil,mul_one]
  exact (hfull (k := 3) section5_toffoli_gate.mat).trans hmat

theorem section5_rev_realizable_toffoli {m : ℕ} (a b t : Fin m)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    section5_RevRealizable (toffoliOn a b t hab hat hbt) :=
  section5_rev_realizable_map_wires _ section5_rev_realizable_toffoli3

theorem section5_classical_involution_star {k : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (f : Qubits k → Qubits k)
    (hM : ∀ y z, M y z=if y=f z then 1 else 0) (hf : ∀ x, f (f x)=x) : star M=M := by
  classical
  ext y z
  rw [Matrix.star_apply,hM,hM]
  have heq : z=f y ↔ y=f z := by
    constructor <;> intro h
    · rw [h,hf]
    · rw [h,hf]
  simp only [heq]
  split_ifs <;> simp

theorem section5_gatesRev_star_self (g : Gate) (hg : g ∈ gatesRev) : star g.mat=g.mat := by
  simp only [gatesRev,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · exact section5_classical_involution_star _ _ section5_not_matrix_action (by intro x; ext i; fin_cases i; simp [section5_bit_flip])
  · exact section5_classical_involution_star _ _ section5_cnot_matrix_action (by intro x; ext i; fin_cases i <;> simp [section5_cnot_perm])
  · exact section5_classical_involution_star _ _ section5_toffoli_matrix_action (by intro x; ext i; fin_cases i <;> simp [section5_toffoli_perm])

theorem section5_rev_reverse_unitary {m : ℕ} (c : Circuit gatesRev m) :
    Circuit.unitary c.reverse=star c.unitary := by
  induction c with
  | nil => simp [Circuit.unitary]
  | cons g c ih =>
    rw [List.reverse_cons,circuit_unitary_append,circuit_unitary_cons]
    simp only [circuit_unitary_cons,circuit_unitary_nil,one_mul]
    rw [ih,star_mul,← embedOp_star,section5_gatesRev_star_self g.gate g.mem]

theorem section5_rev_realizable_adj {m : ℕ} {lc : LayeredCircuit m}
    (h : section5_RevRealizable lc) : section5_RevRealizable lc.adj := by
  obtain ⟨c,hc,hcu⟩ := h
  refine ⟨c.reverse,?_,?_⟩
  · simpa only [Circuit.size,List.length_reverse,LayeredCircuit.adj_size] using hc
  · rw [section5_rev_reverse_unitary,hcu,LayeredCircuit.adj_unitary]

end
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router

/-! Actual NOT/CNOT/Toffoli implementations of the accepted linear-size adders. -/

theorem section5_rev_cuccaro_maj {m : ℕ} (c b a : Fin m)
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) :
    section5_RevRealizable (Aux_w54_arith.cuccaroMAJ c b a hcb hca hba) := by
  exact section5_rev_realizable_seq (section5_rev_realizable_cnot _ _ _)
    (section5_rev_realizable_seq (section5_rev_realizable_cnot _ _ _)
      (section5_rev_realizable_toffoli _ _ _ _ _ _))

theorem section5_rev_cuccaro_uma {m : ℕ} (c b a : Fin m)
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) :
    section5_RevRealizable (Aux_w54_arith.cuccaroUMA c b a hcb hca hba) := by
  exact section5_rev_realizable_seq (section5_rev_realizable_toffoli _ _ _ _ _ _)
    (section5_rev_realizable_seq (section5_rev_realizable_cnot _ _ _)
      (section5_rev_realizable_cnot _ _ _))

theorem section5_rev_cuccaro_core (w : ℕ) : section5_RevRealizable (Aux_w54_arith.cuccaroCore w) := by
  induction w with
  | zero => exact section5_rev_realizable_id 1
  | succ w ih =>
    dsimp only [Aux_w54_arith.cuccaroCore]
    exact section5_rev_realizable_seq (section5_rev_cuccaro_maj _ _ _ _ _ _)
      (section5_rev_realizable_seq (section5_rev_realizable_map_wires _ ih)
        (section5_rev_cuccaro_uma _ _ _ _ _ _))

theorem section5_rev_adder (w : ℕ) : section5_RevRealizable (Aux_w54_arith.addInPlaceCircuit w) :=
  section5_rev_realizable_map_wires _ (section5_rev_cuccaro_core w)

















end
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router

/-! Clean variable-register arithmetic for the final, sign-dependent fixed-point output. -/

theorem section5_rev_controlled_copy_prefix (w k : ℕ) (hk : k ≤ w) :
    section5_RevRealizable (Aux_w54_arith.ctrlCopyPrefixCircuit w k hk) := by
  induction k with
  | zero => exact section5_rev_realizable_id _
  | succ k ih =>
    dsimp only [Aux_w54_arith.ctrlCopyPrefixCircuit]
    exact section5_rev_realizable_seq (ih _) (section5_rev_realizable_toffoli _ _ _ _ _ _)

theorem section5_rev_controlled_copy (w : ℕ) :
    section5_RevRealizable (Aux_w54_arith.ctrlCopyRegCircuit w) :=
  section5_rev_controlled_copy_prefix w w le_rfl

theorem section5_rev_controlled_adder (w : ℕ) :
    section5_RevRealizable (Aux_w54_arith.ctrlAddInPlaceCircuit w) := by
  exact section5_rev_realizable_seq
    (section5_rev_realizable_map_wires _ (section5_rev_controlled_copy w))
    (section5_rev_realizable_seq (section5_rev_realizable_map_wires _ (section5_rev_adder w))
      (section5_rev_realizable_map_wires _ (section5_rev_controlled_copy w)))

theorem section5_rev_controlled_subtractor (w : ℕ) :
    section5_RevRealizable (Aux_w54_arith.ctrlSubInPlaceCircuit w) :=
  section5_rev_realizable_adj (section5_rev_controlled_adder w)







end
section
set_option autoImplicit false

/-! Reused accepted arithmetic proof by Robin Kothari, submission 0ac99132-8635-4775-91de-dd0ad0e55353.
Apache-2.0. This local dependency is not a new contribution.
Helper definitions are exposed to verify their realization over gatesRev. -/

namespace Aux_w54_arith

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement
open QuantumLTF.Membership.Supplement.LcgSym54 Thm49Primitives Thm410Router









lemma adj_implementsOnClean_perm {main anc : ℕ} (lc : LayeredCircuit (main + anc))
    {f g : Qubits main → Qubits main}
    (_hleft : ∀ x, g (f x) = x) (hright : ∀ x, f (g x) = x)
    (hlc : lc.ImplementsOnClean (permMat f)) :
    lc.adj.ImplementsOnClean (permMat g) := by
  apply implementsOnClean_of_act_perm
  intro x
  have hfg := act_ket_of_implementsOnClean_perm hlc (g x)
  rw [hright x] at hfg
  have hadj := congrArg (act lc.adj.unitary) hfg.symm
  conv_rhs at hadj =>
    rw [← act_mul, LayeredCircuit.adj_unitary,
      Matrix.mem_unitaryGroup_iff'.mp lc.unitary_mem_unitaryGroup, act_one]
  exact hadj


















/-! ### Part 2: Zero-Ancilla Register Primitives -/












































































/-! ### Part 3: Equality, Constant Comparison & Particle Encoding -/
































/-! ### Part 4: Recursive Cuccaro In-Place Adder & Unsigned Comparator -/





@[simp] private lemma cuccaroMAJ_size {m : ℕ} (c b a : Fin m)
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) : (cuccaroMAJ c b a hcb hca hba).size = 7 := by
  simp [cuccaroMAJ]

@[simp] private lemma cuccaroUMA_size {m : ℕ} (c b a : Fin m)
    (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a) : (cuccaroUMA c b a hcb hca hba).size = 7 := by
  simp [cuccaroUMA]















lemma cuccaroCore_size (w : ℕ) : (cuccaroCore w).size = 14 * w := by
  induction w with
  | zero => simp [cuccaroCore]
  | succ w ih =>
    simp only [cuccaroCore, LayeredCircuit.seq_size, LayeredCircuit.mapWires_size,
      cuccaroMAJ_size, cuccaroUMA_size, ih]
    omega









lemma addInPlaceCircuit_size (w : ℕ) : (addInPlaceCircuit w).size = 14 * w := by
  simp [addInPlaceCircuit, cuccaroCore_size]















































/-! ### Part 5: Sub-register Combinators, Controlled Arithmetic & Bit-Reversal -/




private lemma ctrlCopyPrefixCircuit_size (w k : ℕ) (hk : k ≤ w) :
    (ctrlCopyPrefixCircuit w k hk).size = 5 * k := by
  induction k with
  | zero => simp [ctrlCopyPrefixCircuit]
  | succ k ih =>
    dsimp only [ctrlCopyPrefixCircuit]
    rw [LayeredCircuit.seq_size, ih (by omega), toffoliOn_size]
    omega





lemma ctrlCopyRegCircuit_size (w : ℕ) : (ctrlCopyRegCircuit w).size = 5 * w :=
  ctrlCopyPrefixCircuit_size w w le_rfl






















lemma ctrlAddInPlaceCircuit_size (w : ℕ) : (ctrlAddInPlaceCircuit w).size = 24 * w := by
  dsimp only [ctrlAddInPlaceCircuit]
  simp only [LayeredCircuit.seq_size, LayeredCircuit.mapWires_size, ctrlCopyRegCircuit_size,
    addInPlaceCircuit_size]
  omega











lemma ctrlSubInPlaceCircuit_size (w : ℕ) : (ctrlSubInPlaceCircuit w).size = 24 * w := by
  simp [ctrlSubInPlaceCircuit, ctrlAddInPlaceCircuit_size]

theorem ctrlSubInPlaceCircuit_implements (w : ℕ) :
    (ctrlSubInPlaceCircuit w).ImplementsOnClean (permMat (ctrlSubInPlaceFn w)) :=
  adj_implementsOnClean_perm (ctrlAddInPlaceCircuit w)
    (fun x => (ctrlAddInPlaceFn_ctrlSubInPlaceFn w x).2)
    (fun x => (ctrlAddInPlaceFn_ctrlSubInPlaceFn w x).1)
    (ctrlAddInPlaceCircuit_implements w)



































/-! ### MSB-First Circuit Wrappers via Zero-Gate `Fin.revPerm` Conjugation -/













-- 1. setConstMSBCircuit






-- 2. ctrlConstXorMSBCircuit






-- 3. eqConstMSBCircuit






-- 4. ltConstMSBCircuit






-- 5. ltRegMSBCircuit






-- 6 & 7. addInPlaceMSBCircuit & subInPlaceMSBCircuit
















-- 8 & 9. ctrlAddInPlaceMSBCircuit & ctrlSubInPlaceMSBCircuit
















-- 10 & 11. ctrlAddConstInPlaceMSBCircuit & ctrlSubConstInPlaceMSBCircuit












end Aux_w54_arith

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement
open QuantumLTF.Membership.Supplement.LcgSym54 Aux_w54_arith




end
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router
theorem solution (w : ℕ) :
    ∃ c : Circuit gatesRev ((1+w+w)+(w+1)), c.size ≤ 24*w ∧
      ∀ x : Qubits (1+w+w),
        act c.unitary (ket (padZero (1+w+w) (w+1) x))=
          ket (padZero (1+w+w) (w+1) (Aux_w54_arith.ctrlSubInPlaceFn w x)) := by
  obtain ⟨c,hc,hcu⟩ := section5_rev_controlled_subtractor w
  refine ⟨c,hc.trans (Aux_w54_arith.ctrlSubInPlaceCircuit_size w).le,?_⟩
  intro x
  rw [hcu]
  exact act_ket_of_implementsOnClean_perm (Aux_w54_arith.ctrlSubInPlaceCircuit_implements w) x
