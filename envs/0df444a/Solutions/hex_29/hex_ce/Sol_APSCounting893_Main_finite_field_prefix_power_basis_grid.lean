-- Prove2me | solution 1 for APSCounting893.Main.finite_field_prefix_power_basis_grid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:05:07.385156+00:00
-- url     : https://prove2.me/submissions/875f9ec8-b2b2-4719-9b86-ceb89cad2b30

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Module
lemma bounded_base_digits_injective (p b : ℕ) (hp : 2 ≤ p)
    {m q : ℕ} (hm : m < p^b) (hq : q < p^b)
    (hDigits : ∀ i : Fin b, m/p^i.val%p = q/p^i.val%p) : m = q := by
  induction b generalizing m q with
  | zero =>
    simp only [pow_zero] at hm hq
    omega
  | succ b ih =>
    have hp0 : 0 < p := by omega
    have hm' : m/p < p^b := (Nat.div_lt_iff_lt_mul hp0).mpr (by
      simpa only [pow_succ] using hm)
    have hq' : q/p < p^b := (Nat.div_lt_iff_lt_mul hp0).mpr (by
      simpa only [pow_succ] using hq)
    have hHigher (i : Fin b) : (m/p)/p^i.val%p = (q/p)/p^i.val%p := by
      have h := hDigits i.succ
      simpa only [Fin.val_succ,Nat.div_div_eq_div_mul,pow_succ,
        Nat.mul_comm p (p^i.val)] using h
    have hDiv := ih hm' hq' hHigher
    have hMod : m%p = q%p := by
      simpa only [Fin.val_zero,pow_zero,Nat.div_one] using hDigits 0
    have hmEq := Nat.mod_add_div m p
    have hqEq := Nat.mod_add_div q p
    rw [hMod,hDiv] at hmEq
    exact hmEq.symm.trans hqEq

lemma finite_field_prefix_power_basis_grid_proof
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : f.Monic)
    (M : ℕ) (hM : M ≤ p^f.natDegree) :
    Function.Injective (fun a : Fin M =>
      ∑ i : Fin f.natDegree,
        ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val) ∧
    (Finset.univ.image (fun a : Fin M =>
      ∑ i : Fin f.natDegree,
        ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val)).card = M := by
  classical
  let pb := AdjoinRoot.powerBasis' hf
  have hRep (a : ℕ) :
      pb.basis.equivFun.symm (fun i : Fin f.natDegree => (a/p^i.val%p : ZMod p)) =
        ∑ i : Fin f.natDegree,
          ((a/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val := by
    rw [Basis.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pb.basis_eq_pow]
    change (a/p^i.val%p : ZMod p) • AdjoinRoot.root f ^ i.val = _
    rw [Algebra.smul_def]
    simp only [map_natCast]
  have hInjective : Function.Injective (fun a : Fin M =>
      ∑ i : Fin f.natDegree,
        ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val) := by
    intro a b h
    apply Fin.ext
    have hVector : (fun i : Fin f.natDegree => (a.val/p^i.val%p : ZMod p)) =
        (fun i : Fin f.natDegree => (b.val/p^i.val%p : ZMod p)) := by
      apply pb.basis.equivFun.symm.injective
      rw [hRep,hRep]
      exact h
    apply bounded_base_digits_injective p f.natDegree hp.two_le (a.isLt.trans_le hM)
      (b.isLt.trans_le hM)
    intro i
    have h := congrArg ZMod.val (congrFun hVector i)
    simpa only [ZMod.val_natCast,Nat.mod_mod] using h
  refine ⟨hInjective,?_⟩
  rw [Finset.card_image_of_injective _ hInjective,Finset.card_univ,Fintype.card_fin]
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : f.Monic)
    (M : ℕ) (hM : M ≤ p^f.natDegree) :
    Function.Injective (fun a : Fin M =>
      ∑ i : Fin f.natDegree,
        ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val) ∧
    (Finset.univ.image (fun a : Fin M =>
      ∑ i : Fin f.natDegree,
        ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val)).card = M := by
  exact finite_field_prefix_power_basis_grid_proof p hp f hf M hM

