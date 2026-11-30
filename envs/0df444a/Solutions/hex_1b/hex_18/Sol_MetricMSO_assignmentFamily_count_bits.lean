-- Prove2me | solution 1 for MetricMSO.assignmentFamily_count_bits
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:09:26.919662+00:00
-- url     : https://prove2.me/submissions/daf731d5-af33-46a7-ad09-4c5284dc71e7

import Mathlib
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_58.hex_2e.Def_MetricMSO_IsFormulaIn

namespace MetricMSO

private def setLevels : Formula → List (Bool × ℕ)
  | .memV _ i | .cardV _ _ i | .sp i _ _ | .eqgc i _ _ _ _ => [(false, i)]
  | .memE _ i | .cardE _ _ i => [(true, i)]
  | .neg φ | .exV φ | .exE φ | .exVS φ | .exES φ => setLevels φ
  | .and φ ψ => setLevels φ ++ setLevels ψ
  | _ => []

private lemma mem_setLevels (φ : Formula) (i : ℕ) :
    ((false,i) ∈ setLevels φ ↔ φ.usesVS i = true) ∧
    ((true,i) ∈ setLevels φ ↔ φ.usesES i = true) := by
  induction φ <;> simp_all [setLevels, Formula.usesVS, Formula.usesES] <;> grind

private lemma length_setLevels (φ : Formula) : (setLevels φ).length ≤ φ.length := by
  induction φ <;> simp_all [setLevels, Formula.length, Formula.encode, Formula.tag] <;> omega

/-- Each free set variable consumes a distinct occurrence in the input formula. -/
theorem freeSetArity_le_length {φ : Formula} {rV rE : ℕ} (h : IsFormulaIn φ rV rE) :
    rV + rE ≤ φ.length := by
  classical
  let levels := (setLevels φ).toFinset
  let embed : Fin rV ⊕ Fin rE → ↥levels := fun x => match x with
    | .inl i => ⟨(false, i.val), List.mem_toFinset.mpr ((mem_setLevels φ i.val).1.mpr (h.2.1 _ i.isLt))⟩
    | .inr i => ⟨(true, i.val), List.mem_toFinset.mpr ((mem_setLevels φ i.val).2.mpr (h.2.2 _ i.isLt))⟩
  have inj : Function.Injective embed := by
    rintro (i | i) (j | j) he <;> simp_all [embed, Subtype.ext_iff] <;> exact Fin.ext he
  have card := Fintype.card_le_of_injective embed inj
  have hcard : rV + rE ≤ levels.card := by simpa using card
  exact hcard.trans ((List.toFinset_card_le _).trans (length_setLevels φ))

private theorem card_pairs_le (n : ℕ) : Fintype.card (Sym2 (Fin n)) ≤ n*n := by
  have h : Function.Surjective (fun p : Fin n × Fin n => s(p.1, p.2)) := by
    intro z
    induction z using Sym2.inductionOn with
    | _ a b => exact ⟨(a,b),rfl⟩
  simpa using Fintype.card_le_of_surjective _ h

/-- Any family of assignments, including either optimal subfamily, fits the same count bound. -/
theorem assignmentFamily_card_le {I : Instance} {rV rE : ℕ}
    (S : Set (Assignment I rV rE)) :
    S.ncard ≤ 2 ^ (I.n * rV + (I.n * I.n) * rE) := by
  classical
  have h : S.ncard ≤ Fintype.card (Assignment I rV rE) := by
    simpa only [Nat.card_eq_fintype_card] using S.ncard_le_card
  have hp := card_pairs_le I.n
  simp only [Assignment, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_fin, ← pow_mul, ← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by gcongr))

private lemma flat_rows_length {α : Type*} {n m : ℕ} (rows : Fin n → List α)
    (h : ∀ i, (rows i).length = m) : (List.ofFn rows).flatten.length = n*m := by
  rw [List.length_flatten, ← List.ofFn_comp']
  simp [Function.comp_def, h]

/-- The public input contains both the formula and the entire adjacency matrix. -/
theorem input_geometry (task : Task) (I : Instance) (φ : Formula) (rV rE : ℕ)
    (w : Weights I rV rE) :
    I.n * I.n + φ.length ≤ (encodeInput task I φ rV rE w).length := by
  classical
  simp only [encodeInput, encodeInstance, encodeGraph, List.length_append, Formula.length]
  have rows := flat_rows_length (fun a : Fin I.n => List.ofFn fun b : Fin I.n => decide (I.G.Adj a b))
    (m := I.n) (fun _ => List.length_ofFn)
  omega

/-- Binary counts on the three counting tasks have quadratically many input bits at most. -/
private theorem certified_assignmentFamily_count_bits {I : Instance} {φ : Formula} {rV rE : ℕ}
    (h : IsFormulaIn φ rV rE) (task : Task) (w : Weights I rV rE)
    (S : Set (Assignment I rV rE)) :
    (ExponomialAssortment.FPTAS.encodeNat S.ncard).length ≤
      2 * (encodeInput task I φ rV rE w).length ^ 2 + 3 := by
  let N := (encodeInput task I φ rV rE w).length
  have dims : I.n * I.n + φ.length ≤ N := input_geometry .. 
  have hn : I.n ≤ I.n * I.n := Nat.le_mul_self _
  have ar := freeSetArity_le_length h
  have exp_le : I.n * rV + (I.n * I.n) * rE ≤ N^2 := calc
    _ ≤ (I.n * I.n) * (rV + rE) := by rw [Nat.mul_add]; gcongr
    _ ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := (sq _).symm
  have bits := Nat.size_le_size (assignmentFamily_card_le S)
  rw [Nat.size_pow] at bits
  simp only [ExponomialAssortment.FPTAS.encodeNat, List.length_append, List.length_replicate,
    List.length_singleton]
  change S.ncard.bits.length + 1 + S.ncard.bits.length ≤ 2 * N ^ 2 + 3
  rw [Nat.size_eq_bits_len]
  omega

end MetricMSO

open MetricMSO


theorem solution {I : Instance} {φ : Formula} {rV rE : ℕ}
    (h : IsFormulaIn φ rV rE) (task : Task) (w : Weights I rV rE)
    (S : Set (Assignment I rV rE)) :
    (ExponomialAssortment.FPTAS.encodeNat S.ncard).length ≤
      2 * (encodeInput task I φ rV rE w).length ^ 2 + 3 := by
  apply MetricMSO.certified_assignmentFamily_count_bits <;> assumption
