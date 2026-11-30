-- Prove2me | solution 1 for Erdos274.GeometricShadow.mem_upSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:12.985129+00:00
-- url     : https://prove2.me/submissions/19f22f30-24a6-49c7-982b-c4b5aeadefee

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.NumberTheory.Divisors
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.GeometricShadow
open Finset
namespace Erdos274.GeometricShadow
theorem _root_.solution {r d : ℕ} {S : Finset ℕ} :
    d ∈ upSet r S ↔ d ∈ r.divisors ∧ ∃ s ∈ S, d ∣ s := by
  classical
  simp only [upSet, Finset.mem_filter]
end Erdos274.GeometricShadow
