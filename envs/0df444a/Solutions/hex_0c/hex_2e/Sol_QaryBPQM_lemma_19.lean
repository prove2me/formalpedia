-- Prove2me | solution 1 for QaryBPQM.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T10:51:59.364921+00:00
-- url     : https://prove2.me/submissions/4981834c-b64c-408c-ab49-98b4b2c47587

import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

/- Solution for QaryBPQM.lemma_19 (Mandal, Pfister, arXiv:2601.21330v1). No reused code. -/
namespace QaryBPQM
open Finset

lemma qb_rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma qb_prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma qb_rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [qb_rou_eq, qb_rou_eq, qb_rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (qb_prim q).pow_eq_one).symm

lemma qb_rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [qb_rou_eq, ZMod.val_zero, pow_zero]

lemma qb_rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [qb_rou_eq]
  intro h
  have hdvd := (qb_prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [qb_rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, qb_rou_add]

lemma qb_sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [qb_rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact qb_rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this


end QaryBPQM

open QaryBPQM Finset
open scoped Kronecker Matrix InnerProductSpace

theorem solution {q : ℕ} [NeZero q] (_hq : 2 ≤ q) (G : Matrix (ZMod q) (ZMod q) ℂ) (i : ZMod q) :
    G 0 i = (1 / (q : ℂ)) * ∑ j : ZMod q, eigenList G j * rou q (-(i * j)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have key : ∑ j : ZMod q, eigenList G j * rou q (-(i * j))
      = ∑ k : ZMod q, G 0 k * ∑ j : ZMod q, rou q ((k - i) * j) := by
    simp only [eigenList, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_assoc, ← qb_rou_add]
    congr 2
    ring
  rw [key]
  simp only [qb_sum_rou, mul_ite, mul_zero, sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp
