-- Prove2me | Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
-- name    : Formalism_LocalToGlobal_Columns_BrpStarLatLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:23:01.572153+00:00
-- url     : https://prove2.me/theorems/92936af6-d2f5-5f5c-880e-51d645ee5d03
-- title:
--   Brp Star Lat Lattice
-- statement:
--   Definitions and structural lemmas for Brp Star Lat Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpStarLatLattice.lean

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_5d.hex_83.Def_Formalism_MonomialMeanResidues_ZerosPerVariable
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
section Std
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
@[reducible] def stdHL (N : Submodule (𝓞 K) (Fin n → K)) : HLat K where
  V := Fin n → K
  ι := Fin n
  b := Pi.basisFun K (Fin n)
  X := fun _ => 1
  L := N
end Std
section Dual
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
def brpDot : (Fin n → K) →ₗ[K] Module.Dual K (Fin n → K) :=
  LinearMap.mk₂ K (fun (φ x : Fin n → K) => φ ⬝ᵥ x) add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul
end Dual
section Star
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
def brpCO : 𝓞 K →+* 𝓞 K := RingOfIntegers.mapRingHom (starRingEnd K)
theorem brp_star_smul (c : 𝓞 K) (x : Fin n → K) : star (c • x) = brpCO K c • star x := by
  funext i
  show star (c • x i) = brpCO K c • star (x i)
  rw [Algebra.smul_def, Algebra.smul_def, star_mul']
  congr 1
def starLat (N : Submodule (𝓞 K) (Fin n → K)) : Submodule (𝓞 K) (Fin n → K) where
  carrier := {x | star x ∈ N}
  add_mem' := by
    intro x y hx hy
    show star (x + y) ∈ N
    rw [star_add]
    exact N.add_mem hx hy
  zero_mem' := by
    show star (0 : Fin n → K) ∈ N
    rw [star_zero]
    exact N.zero_mem
  smul_mem' := by
    intro c x hx
    show star (c • x) ∈ N
    rw [brp_star_smul]
    exact N.smul_mem _ hx
end Star
section StarMu
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
variable [IsTotallyComplex K]
end StarMu
section ESide
variable (E : Type) [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable [IsTotallyComplex E]
end ESide
section Tau
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [IsTotallyComplex E] [Field K] [NumberField K] [StarRing K]
  [IsTotallyComplex K] {n : ℕ}
end Tau
section EE
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end EE
end Formalism.L2.Col


