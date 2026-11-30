-- Prove2me | solution 1 for SYK.MajoranaSystem.interactionOperator_star
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:14.683133+00:00
-- url     : https://prove2.me/submissions/b36fa2ab-ebc1-43de-8608-7a91377fb7e1

module
public import Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Theorems.hex_d1.hex_04.Thm_SYK_MajoranaSystem_anticommute
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
attribute [local simp] SYK.length_orderedIndices


section
public section
open scoped BigOperators ComplexConjugate
namespace SYK
namespace MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
private theorem listProduct_mul (i : Fin N) (l : List (Fin N))
    (h : ∀ j ∈ l, M.ψ j * M.ψ i = -(M.ψ i * M.ψ j)) :
    (l.map M.ψ).prod * M.ψ i =
      ((-1 : ℂ) ^ l.length) • (M.ψ i * (l.map M.ψ).prod) := by
  induction l with
  | nil => simp
  | cons j l ih =>
      have hj : M.ψ j * M.ψ i = -(M.ψ i * M.ψ j) := h j (by simp)
      have hl : ∀ k ∈ l, M.ψ k * M.ψ i = -(M.ψ i * M.ψ k) := by
        intro k hk
        exact h k (by simp [hk])
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      calc
        (M.ψ j * (l.map M.ψ).prod) * M.ψ i =
            M.ψ j * ((l.map M.ψ).prod * M.ψ i) := by rw [mul_assoc]
        _ = M.ψ j * (((-1 : ℂ) ^ l.length) •
            (M.ψ i * (l.map M.ψ).prod)) := by rw [ih hl]
        _ = ((-1 : ℂ) ^ l.length) •
            (M.ψ j * (M.ψ i * (l.map M.ψ).prod)) := by
              rw [Algebra.mul_smul_comm]
        _ = ((-1 : ℂ) ^ l.length) •
            ((M.ψ j * M.ψ i) * (l.map M.ψ).prod) := by rw [mul_assoc]
        _ = ((-1 : ℂ) ^ l.length) •
            (-(M.ψ i * (M.ψ j * (l.map M.ψ).prod))) := by rw [hj, neg_mul, mul_assoc]
        _ = (((-1 : ℂ) ^ l.length) * (-1 : ℂ)) •
            (M.ψ i * (M.ψ j * (l.map M.ψ).prod)) := by
              rw [mul_smul]
              simp
        _ = ((-1 : ℂ) ^ (l.length + 1)) •
            (M.ψ i * (M.ψ j * (l.map M.ψ).prod)) := by rw [pow_succ]
private theorem reverse_listProduct (l : List (Fin N)) (hl : l.Nodup) :
    (l.reverse.map M.ψ).prod =
      ((-1 : ℂ) ^ l.length.choose 2) • (l.map M.ψ).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      rw [List.nodup_cons] at hl
      have hanti : ∀ j ∈ l, M.ψ j * M.ψ i = -(M.ψ i * M.ψ j) := by
        intro j hj
        exact M.anticommute (fun hji ↦ hl.1 (hji ▸ hj))
      simp only [List.reverse_cons, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, List.length_cons,
        List.map_nil, List.prod_nil, mul_one]
      rw [ih hl.2, Algebra.smul_mul_assoc, M.listProduct_mul i l hanti, smul_smul]
      have hexponent : (l.length + 1).choose 2 = l.length.choose 2 + l.length := by
        simpa [add_comm] using Nat.choose_succ_succ' l.length 1
      rw [hexponent, pow_add]
private theorem star_listProduct (l : List (Fin N)) :
    star ((l.map M.ψ).prod) = (l.reverse.map M.ψ).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [star_mul, M.self_adjoint, ih]
      simp [List.reverse_cons]
private theorem star_psiProduct (s : InteractionIndex N q) :
    star (M.psiProduct s) =
      ((-1 : ℂ) ^ (q * (q - 1) / 2)) • M.psiProduct s := by
  rw [psiProduct, M.star_listProduct, M.reverse_listProduct]
  · simp [Nat.choose_two_right]
  · simp [orderedIndices]
private theorem star_psiProduct_of_even (s : InteractionIndex N q) (hq : Even q) :
    star (M.psiProduct s) = ((-1 : ℂ) ^ (q / 2)) • M.psiProduct s := by
  rw [M.star_psiProduct s]
  congr 1
  rcases hq with ⟨m, rfl⟩
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  by_cases hm0 : m = 0
  · simp [hm0]
  have hexponent :
      (m + m) * (m + m - 1) / 2 = m * (m + m - 1) := by
    calc
      (m + m) * (m + m - 1) / 2 =
          2 * (m * (m + m - 1)) / 2 := by ring_nf
      _ = m * (m + m - 1) := Nat.mul_div_right _ (by norm_num)
  rw [hexponent, pow_mul]
  have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm.neg_one_pow]
  · simp [hm.neg_one_pow, hodd.neg_one_pow]
end MajoranaSystem
private theorem phase_sq (q : ℕ) :
    phase q * phase q = (-1 : ℂ) ^ (q / 2) := by
  rw [phase, ← mul_pow]
  norm_num
private theorem star_phase_mul_self (q : ℕ) :
    star (phase q) * phase q = 1 := by
  change star (Complex.I ^ (q / 2)) * Complex.I ^ (q / 2) = 1
  rw [star_pow, ← mul_pow]
  norm_num
namespace MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
private theorem star_phase_mul_sign (q : ℕ) :
    star (phase q) * ((-1 : ℂ) ^ (q / 2)) = phase q := by
  calc
    star (phase q) * ((-1 : ℂ) ^ (q / 2)) =
        star (phase q) * (phase q * phase q) := by rw [phase_sq]
    _ = (star (phase q) * phase q) * phase q := by rw [mul_assoc]
    _ = phase q := by rw [star_phase_mul_self, one_mul]
end MajoranaSystem
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexConjugate
open SYK
open SYK.MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
namespace SYK.MajoranaSystem
theorem _root_.solution
    (hq : Even q) (s : InteractionIndex N q) :
    star (M.interactionOperator s) = M.interactionOperator s := by
  rw [interactionOperator, star_smul, M.star_psiProduct_of_even s hq,
    smul_smul, star_phase_mul_sign]
end SYK.MajoranaSystem
