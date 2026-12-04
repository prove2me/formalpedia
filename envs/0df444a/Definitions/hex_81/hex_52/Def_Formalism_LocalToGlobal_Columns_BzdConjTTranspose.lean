-- Prove2me | Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
-- name    : Formalism_LocalToGlobal_Columns_BzdConjTTranspose
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:13:33.002147+00:00
-- url     : https://prove2.me/theorems/8152bce4-00ba-5687-aaa4-52788c20b433
-- title:
--   Bzd Conj TTranspose
-- statement:
--   Definitions and structural lemmas for Bzd Conj TTranspose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BzdConjTTranspose.lean

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds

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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
section SlopeTestRemainingChoices
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end SlopeTestRemainingChoices
section Std
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ} (lam : DomWeight n)
def stdPairB : StdV K lam →ₗ[K] StdV K lam →ₗ[K] K := pairBK (oneW lam)
instance bzd_finite : Module.Finite K (StdV K lam) := Module.Finite.of_basis (bVV K (oneW lam))
theorem stdPairB_injective : Function.Injective (stdPairB K lam) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact (pairingBNondegenerate_holds K Unit n (oneW lam)).1 x fun y => by
    have := congrArg (fun f : Module.Dual K (StdV K lam) => f y) hx
    exact this
def stdDualEquiv : StdV K lam ≃ₗ[K] Module.Dual K (StdV K lam) :=
  LinearMap.linearEquivOfInjective (stdPairB K lam) (stdPairB_injective K lam) (Subspace.dual_finrank_eq).symm
def stdGramAt (v : InfinitePlace K) : Matrix (VVIdx (oneW lam)) (VVIdx (oneW lam)) ℂ :=
  Matrix.of fun i j => v.embedding (stdPairB K lam (bVV K (oneW lam) i) (bVV K (oneW lam) j))
end Std
end Formalism.L2.Col


