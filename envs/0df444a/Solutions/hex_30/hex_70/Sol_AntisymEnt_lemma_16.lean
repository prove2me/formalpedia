-- Prove2me | solution 1 for AntisymEnt.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:08:32.614354+00:00
-- url     : https://prove2.me/submissions/f10053a4-f174-4c08-bf92-685a3cbed5b2

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory

open Matrix
open scoped ENNReal ComplexOrder
open AntisymEnt

lemma permOp_mulVec {k d : ℕ} (π : Equiv.Perm (Fin k)) (v : (Fin k → Fin d) → ℂ)
    (x : Fin k → Fin d) : ((permOp π : Matrix _ _ ℂ) *ᵥ v) x = v (x ∘ π) := by
  simp [permOp, Matrix.mulVec, dotProduct]

lemma c01 {d : ℕ} (a b c e : Fin d) :
    (![a, b, c, e] : Fin 4 → Fin d) ∘ ⇑(Equiv.swap (0 : Fin 4) 1) = ![b, a, c, e] := by
  funext i; fin_cases i <;> rfl
lemma c23 {d : ℕ} (a b c e : Fin d) :
    (![a, b, c, e] : Fin 4 → Fin d) ∘ ⇑(Equiv.swap (2 : Fin 4) 3) = ![a, b, e, c] := by
  funext i; fin_cases i <;> rfl
lemma c02 {d : ℕ} (a b c e : Fin d) :
    (![a, b, c, e] : Fin 4 → Fin d) ∘ ⇑(Equiv.swap (0 : Fin 4) 2) = ![c, b, a, e] := by
  funext i; fin_cases i <;> rfl
lemma c13 {d : ℕ} (a b c e : Fin d) :
    (![a, b, c, e] : Fin 4 → Fin d) ∘ ⇑(Equiv.swap (1 : Fin 4) 3) = ![a, e, c, b] := by
  funext i; fin_cases i <;> rfl

lemma t01 {d : ℕ} (v : (Fin 4 → Fin d) → ℂ) (a b c e : Fin d) :
    ((tp 0 1 : Matrix (Fin 4 → Fin d) _ ℂ) *ᵥ v) ![a, b, c, e] = v ![b, a, c, e] := by
  rw [tp, permOp_mulVec, c01]
lemma t23 {d : ℕ} (v : (Fin 4 → Fin d) → ℂ) (a b c e : Fin d) :
    ((tp 2 3 : Matrix (Fin 4 → Fin d) _ ℂ) *ᵥ v) ![a, b, c, e] = v ![a, b, e, c] := by
  rw [tp, permOp_mulVec, c23]
lemma t02 {d : ℕ} (v : (Fin 4 → Fin d) → ℂ) (a b c e : Fin d) :
    ((tp 0 2 : Matrix (Fin 4 → Fin d) _ ℂ) *ᵥ v) ![a, b, c, e] = v ![c, b, a, e] := by
  rw [tp, permOp_mulVec, c02]
lemma t13 {d : ℕ} (v : (Fin 4 → Fin d) → ℂ) (a b c e : Fin d) :
    ((tp 1 3 : Matrix (Fin 4 → Fin d) _ ℂ) *ᵥ v) ![a, b, c, e] = v ![a, e, c, b] := by
  rw [tp, permOp_mulVec, c13]

lemma tr_eq {d : ℕ} (X : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) (p1 p2 q1 q2 : Fin d) :
    traceBBp X (p1, p2) (q1, q2) =
      ∑ b, ∑ b', (X *ᵥ Pi.single ![q1, b, q2, b'] 1) ![p1, b, p2, b'] := by
  unfold traceBBp
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
  rw [Matrix.mulVec_single_one]; rfl

lemma smul_mv {ι : Type} [Fintype ι] (c : ℂ) (M : Matrix ι ι ℂ) (v : ι → ℂ) (x : ι) :
    ((c • M) *ᵥ v) x = c * (M *ᵥ v) x := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma vec4_eq {d : ℕ} (a b c e a' b' c' e' : Fin d) :
    ((![a, b, c, e] : Fin 4 → Fin d) = ![a', b', c', e']) ↔ a = a' ∧ b = b' ∧ c = c' ∧ e = e' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma sum_ite_const {ι : Type} [Fintype ι] (P : Prop) [Decidable P] (f : ι → ℂ) :
    ∑ j, (if P then f j else 0) = if P then ∑ j, f j else 0 := by
  split_ifs <;> simp


lemma c03 {d : ℕ} (a b c e : Fin d) :
    (![a, b, c, e] : Fin 4 → Fin d) ∘ ⇑(Equiv.swap (0 : Fin 4) 3) = ![e, b, c, a] := by
  funext i; fin_cases i <;> rfl
lemma c12 {d : ℕ} (a b c e : Fin d) :
    (![a, b, c, e] : Fin 4 → Fin d) ∘ ⇑(Equiv.swap (1 : Fin 4) 2) = ![a, c, b, e] := by
  funext i; fin_cases i <;> rfl

def permL : List (Equiv.Perm (Fin 4)) :=
  [1,
    Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (1 : Fin 4) 2,
    Equiv.swap (1 : Fin 4) 3 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (1 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 1,
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2,
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 3 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2,
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 2,
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * Equiv.swap (2 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2]

lemma permL_nodup : permL.Nodup := by decide

lemma perm_sum (g : Equiv.Perm (Fin 4) → ℂ) : ∑ π, g π = (permL.map g).sum := by
  have h : permL.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup permL_nodup, Fintype.card_perm]
    rfl
  rw [← h, List.sum_toFinset g permL_nodup]

lemma p1111_mv {d : ℕ} (v : (Fin 4 → Fin d) → ℂ) (x : Fin 4 → Fin d) :
    (proj1111 d *ᵥ v) x = (1 / 24) * ∑ π : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign π : ℤ) : ℂ) * v (x ∘ π) := by
  unfold proj1111
  rw [smul_mv, Matrix.sum_mulVec, Finset.sum_apply]
  simp only [smul_mv, permOp_mulVec]

def dI {d : ℕ} (p1 p2 q1 q2 : Fin d) : ℂ := if p1 = q1 ∧ p2 = q2 then 1 else 0
def dS {d : ℕ} (p1 p2 q1 q2 : Fin d) : ℂ := if p1 = q2 ∧ p2 = q1 then 1 else 0

lemma tr22 {d : ℕ} (p1 p2 q1 q2 : Fin d) : traceBBp (proj22 d) (p1, p2) (q1, q2) =
    ((d : ℂ) * (2 * d - 1) / 24) * dI p1 p2 q1 q2 + ((d : ℂ) * (d - 2) / 24) * dS p1 p2 q1 q2 := by
  rw [tr_eq]
  simp only [proj22, smul_mv, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, t01, t23, t02, t13, Pi.single_apply, vec4_eq]
  simp only [ite_and, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_const, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : (p2 = q2 ∧ p1 = q1) = (p1 = q1 ∧ p2 = q2) := propext and_comm
  have e2 : (p2 = q1 ∧ p1 = q2) = (p1 = q2 ∧ p2 = q1) := propext and_comm
  simp only [dI, dS]
  simp only [← ite_and, e1, e2]
  split_ifs <;> ring

lemma trWW {d : ℕ} (p1 p2 q1 q2 : Fin d) : traceBBp (projWW d) (p1, p2) (q1, q2) =
    (((d : ℂ) - 1) ^ 2 / 4) * dI p1 p2 q1 q2 := by
  rw [tr_eq]
  simp only [projWW, smul_mv, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, t01, t23, t02, t13, Pi.single_apply, vec4_eq]
  simp only [ite_and, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_const, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : (p2 = q2 ∧ p1 = q1) = (p1 = q1 ∧ p2 = q2) := propext and_comm
  have e2 : (p2 = q1 ∧ p1 = q2) = (p1 = q2 ∧ p2 = q1) := propext and_comm
  simp only [dI, dS]
  simp only [← ite_and, e1, e2]
  split_ifs <;> ring

lemma s01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 := Equiv.Perm.sign_swap (by decide)
lemma s02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2) = -1 := Equiv.Perm.sign_swap (by decide)
lemma s03 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 3) = -1 := Equiv.Perm.sign_swap (by decide)
lemma s12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2) = -1 := Equiv.Perm.sign_swap (by decide)
lemma s13 : Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 3) = -1 := Equiv.Perm.sign_swap (by decide)
lemma s23 : Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 := Equiv.Perm.sign_swap (by decide)

set_option maxHeartbeats 2000000 in
lemma tr1111 {d : ℕ} (p1 p2 q1 q2 : Fin d) : traceBBp (proj1111 d) (p1, p2) (q1, q2) =
    ((((d : ℂ) - 2) * (d - 3)) / 24) * (dI p1 p2 q1 q2 - dS p1 p2 q1 q2) := by
  rw [tr_eq]
  simp only [p1111_mv, perm_sum, permL, List.map, List.sum_cons, List.sum_nil, Equiv.Perm.coe_mul,
    Equiv.Perm.coe_one, Function.comp_id, ← Function.comp_assoc, c01, c02, c03, c12, c13, c23,
    Pi.single_apply, vec4_eq]
  simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_one, s01, s02, s03, s12, s13, s23, Units.val_mul, Units.val_neg, Units.val_one,
    Int.cast_mul, Int.cast_neg, Int.cast_one]
  simp only [ite_and, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
    sum_ite_const, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : (p2 = q2 ∧ p1 = q1) = (p1 = q1 ∧ p2 = q2) := propext and_comm
  have e2 : (p2 = q1 ∧ p1 = q2) = (p1 = q2 ∧ p2 = q1) := propext and_comm
  simp only [dI, dS]
  simp only [← ite_and, e1, e2]
  split_ifs <;> ring

lemma tr_smul {d : ℕ} (c : ℂ) (X : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) :
    traceBBp (c • X) = c • traceBBp X := by
  ext p q; simp [traceBBp, Finset.mul_sum]

lemma tr_sub {d : ℕ} (X Y : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) :
    traceBBp (X - Y) = traceBBp X - traceBBp Y := by
  ext p q; simp [traceBBp, Finset.sum_sub_distrib]

lemma al_entry {d : ℕ} (p1 p2 q1 q2 : Fin d) : alphaState d (p1, p2) (q1, q2) =
    (2 / ((d : ℂ) * ((d : ℂ) - 1))) * ((1 / 2) * (dI p1 p2 q1 q2 - dS p1 p2 q1 q2)) := by
  simp [alphaState, antisymProj, swapOp, Matrix.one_apply, dI, dS]

lemma sg_entry {d : ℕ} (p1 p2 q1 q2 : Fin d) : sigmaState d (p1, p2) (q1, q2) =
    (2 / ((d : ℂ) * ((d : ℂ) + 1))) * ((1 / 2) * (dI p1 p2 q1 q2 + dS p1 p2 q1 q2)) := by
  simp [sigmaState, symProj, swapOp, Matrix.one_apply, dI, dS]
  left
  split_ifs <;> norm_num

lemma swap_mul_swap (d : ℕ) : swapOp d * swapOp d = 1 := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single x.swap]
  · rcases x with ⟨a, b⟩; rcases z with ⟨c, e⟩
    simp [swapOp, Matrix.one_apply, and_comm]
  · intro y _ hy
    have : ¬ x = y.swap := fun h => hy (by rw [h]; simp)
    simp [swapOp, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma trace_swap (d : ℕ) : (swapOp d).trace = d := by
  have h : ∀ a b : Fin d, (if a = b ∧ b = a then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
    intro a b; split_ifs <;> simp_all
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag, swapOp, Prod.swap_prod_mk, Prod.mk.injEq, h, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

lemma trAF (d : ℕ) (hd : 2 ≤ d) : (alphaState d * swapOp d).trace = -1 := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1))
  simp only [alphaState, antisymProj, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
    swap_mul_swap, Matrix.trace_smul, Matrix.trace_sub, trace_swap, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  push_cast
  field_simp
  ring

lemma trSF (d : ℕ) (hd : 2 ≤ d) : (sigmaState d * swapOp d).trace = 1 := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  simp only [sigmaState, symProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    swap_mul_swap, Matrix.trace_smul, Matrix.trace_add, trace_swap, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  push_cast
  field_simp
  ring

theorem solution :
    (∀ d : ℕ, 4 ≤ d →
      traceBBp (rhoY d .d1111) = alphaState d ∧
        (traceBBp (rhoY d .d1111) * swapOp d).trace = -1) ∧
    (∀ d : ℕ, 3 ≤ d →
      traceBBp (rhoY d .d22) = (1 / 4 : ℂ) • alphaState d + (3 / 4 : ℂ) • sigmaState d ∧
        (traceBBp (rhoY d .d22) * swapOp d).trace = 1 / 2) ∧
    (∀ d : ℕ, 3 ≤ d →
      traceBBp (rhoY d .d211) = (1 / 2 : ℂ) • alphaState d + (1 / 2 : ℂ) • sigmaState d ∧
        (traceBBp (rhoY d .d211) * swapOp d).trace = 0) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1))
    have h2 : (d : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 2))
    have h3 : (d : ℂ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 3))
    have key : traceBBp (rhoY d .d1111) = alphaState d := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [rhoY, tr_smul, Matrix.smul_apply, smul_eq_mul, tr1111, al_entry]
      field_simp
    exact ⟨key, by rw [key]; exact trAF d (by omega)⟩
  · have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1))
    have h1' : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
    have key : traceBBp (rhoY d .d22) =
        (1 / 4 : ℂ) • alphaState d + (3 / 4 : ℂ) • sigmaState d := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [rhoY, tr_smul, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, tr22, al_entry,
        sg_entry]
      field_simp
      ring
    refine ⟨key, ?_⟩
    rw [key, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, trAF d (by omega), trSF d (by omega)]
    norm_num
  · have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1))
    have h2 : (d : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 2))
    have h1' : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
    have key : traceBBp (rhoY d .d211) =
        (1 / 2 : ℂ) • alphaState d + (1 / 2 : ℂ) • sigmaState d := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [rhoY, proj211, tr_smul, tr_sub, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, smul_eq_mul, tr22, trWW, tr1111, al_entry, sg_entry]
      field_simp
      ring
    refine ⟨key, ?_⟩
    rw [key, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, trAF d (by omega), trSF d (by omega)]
    norm_num
