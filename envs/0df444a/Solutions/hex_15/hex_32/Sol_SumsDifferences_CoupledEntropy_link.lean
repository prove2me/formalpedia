-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.link
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:05.621518+00:00
-- url     : https://prove2.me/submissions/5640fddb-5704-4362-b626-feb6aebe702d

module
public import Mathlib
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Theorems.hex_78.hex_22.Thm_SumsDifferences_CoupledEntropy_isLaw_P
public import Theorems.hex_94.hex_7e.Thm_SumsDifferences_CoupledEntropy_coupled_link
public import Theorems.hex_41.hex_eb.Thm_SumsDifferences_CoupledEntropy_isLaw_margFst
public import Theorems.hex_2b.hex_a4.Thm_SumsDifferences_CoupledEntropy_isLaw_margSnd


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty)
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q') (i j : ℕ) :
    Real.log #Γ + ent (P (margFst Γ) (margSnd Γ) i j)
      ≤ ent (P (margFst Γ) (margSnd Γ) (i + 1) j)
        + ent (P (margFst Γ) (margSnd Γ) i (j + 1)) := by
  have h := coupled_link hΓ hinj (isLaw_P (isLaw_margFst hΓ) (isLaw_margSnd hΓ) i j)
  have e1 : margFst Γ * P (margFst Γ) (margSnd Γ) i j = P (margFst Γ) (margSnd Γ) (i + 1) j := by
    simp only [P, pow_succ]; ring
  have e2 : margSnd Γ * P (margFst Γ) (margSnd Γ) i j = P (margFst Γ) (margSnd Γ) i (j + 1) := by
    simp only [P, pow_succ]; ring
  rwa [e1, e2] at h
end SumsDifferences.CoupledEntropy
