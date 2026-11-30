-- Prove2me | Definitions.hex_68.hex_7b.Def_ALMC_040
-- name    : ALMC_040
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:37:46.338175+00:00
-- url     : https://prove2.me/theorems/687b3498-6c77-5b75-8bb4-c07852e57e5e
-- title:
--   Almost-linear modular composition library, part 040
-- statement:
--   Part `ALMC_040` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.M.AL3Pad` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_025`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_da.hex_a7.Def_ALMC_025

section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC AlmostLinear DivisionFree DivisionFree.PolynomialArithmetic
def mPaddedModulusCircuit (n N : ℕ) : List Instr :=
  mPartialWire n ((List.range N).map fun i =>
    if N - n ≤ i ∧ i - (N - n) < n then i - (N - n) else n)
theorem mPaddedModulusCircuit_rep (n N : ℕ) :
    PRep (mPaddedModulusCircuit n N) (paddedModulusCircuit n N) (en (Fin n)) (en (Fin N)) := by
  unfold mPaddedModulusCircuit paddedModulusCircuit
  refine mPartialWire_rep (I := Fin n) (O := Fin N) _ _ ?_ (fun o => ?_)
  · simp
  rw [show (en (Fin N) o).val = o.val from rfl, List.getElem?_map, List.getElem?_range o.isLt,
    Option.map_some]
  beta_reduce
  by_cases hc : N - n ≤ o.val ∧ o.val - (N - n) < n
  · rw [if_pos hc, dif_pos hc]; rfl
  · rw [if_neg hc, dif_neg hc]; rfl
def mPaddedCompositionInput (n N : ℕ) : List Instr :=
  ppair (pcomp [.wire (List.range n)] (mPaddedModulusCircuit n N))
    (ppair (pcomp [.wire ((List.range n).map (n + ·))] (mResize n N))
      (pcomp [.wire ((List.range n).map fun i => n + (n + i))] (mResize n N)))
theorem mPaddedCompositionInput_rep (n N : ℕ) :
    PRep (mPaddedCompositionInput n N) (paddedCompositionInput n N)
      (en (CompositionInput n)) (en (CompositionInput N)) := by
  unfold mPaddedCompositionInput paddedCompositionInput
  exact rep_pair (rep_comp (rep_rangeN _ _ (en (Fin n)) _ rfl (fun o => rfl))
      (mPaddedModulusCircuit_rep n N))
    (rep_pair (rep_comp (rep_mapN _ _ (en (Fin n)) _ _ rfl (fun o => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega)))))) (mResize_rep n N))
      (rep_comp (rep_mapN _ _ (en (Fin n)) _ _ rfl (fun o => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega)))))) (mResize_rep n N)))
def mPaddedCompositionCircuit (n N : ℕ) (C : List Instr) : List Instr :=
  pcomp (ppair [.wire (List.range n)]
      (pcomp (pcomp (mPaddedCompositionInput n N) C) (mResize N (2 * n))))
    (mMonicReductionCircuit n)
theorem mPaddedCompositionCircuit_rep (n N : ℕ) {p : List Instr}
    {C : DivisionFree.Circuit (CompositionInput N) (Fin N)}
    (hC : PRep p C (en (CompositionInput N)) (en (Fin N))) :
    PRep (mPaddedCompositionCircuit n N p) (paddedCompositionCircuit.{0} n N C)
      (en (CompositionInput n)) (en (Fin n)) := by
  unfold mPaddedCompositionCircuit paddedCompositionCircuit
  exact rep_comp (eJ := en (Fin n ⊕ Fin (2 * n)))
    (rep_pair (rep_rangeN _ _ (en (Fin n)) _ rfl (fun o => rfl))
      (rep_comp (rep_comp (mPaddedCompositionInput_rep n N) hC) (mResize_rep N (2 * n))))
    (mMonicReductionCircuit_rep n)
def mPowerOfTwoCompositionCircuit (n : ℕ) (C : List Instr) : List Instr :=
  if n = 0 then [.const 0 n] else mPaddedCompositionCircuit n (paddingSize n) C
theorem mPowerOfTwoCompositionCircuit_rep (n : ℕ) {p : List Instr}
    {C : DivisionFree.Circuit (CompositionInput (paddingSize n)) (Fin (paddingSize n))}
    (hC : PRep p C (en (CompositionInput (paddingSize n))) (en (Fin (paddingSize n)))) :
    PRep (mPowerOfTwoCompositionCircuit n p) (powerOfTwoCompositionCircuit.{0} n C)
      (en (CompositionInput n)) (en (Fin n)) := by
  unfold mPowerOfTwoCompositionCircuit powerOfTwoCompositionCircuit
  split_ifs
  · exact PRep.zero _ _
  · exact mPaddedCompositionCircuit_rep n _ hC
end AlmostLinearModComp.Composition.M
end


