-- Prove2me | Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
-- name    : Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:51:33.990289+00:00
-- url     : https://prove2.me/theorems/1aa0c42e-e05f-48c0-bec1-4bc733dbc583
-- title:
--   Std Dual
-- statement:
--   Definitions and structural lemmas for Std Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section One
variable {n : ℕ} (ν : Fin n → ℕ)
instance sdFintype : Fintype (Formalism.GradedWeylDivisibility.ssIdx n n ν) := @Fintype.ofFinite _ (Formalism.GradedWeylDivisibility.sSIdxFinite n n ν).to_subtype
def sdBeta : Formalism.GradedWeylDivisibility.ssIdx n n ν → MvPolynomial (Fin n × Fin n) ℤ := (Formalism.GradedWeylDivisibility.sSBasis ℤ n n ν).choose
def sdBetaQ (i : Formalism.GradedWeylDivisibility.ssIdx n n ν) : MvPolynomial (Fin n × Fin n) ℚ := map (Int.castRingHom ℚ) (sdBeta ν i)
def sdC : ℚ := Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν) (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν)
def sdGram : Matrix (Formalism.GradedWeylDivisibility.ssIdx n n ν) (Formalism.GradedWeylDivisibility.ssIdx n n ν) ℚ :=
  Matrix.of fun i j => Formalism.GradedWeylDivisibility.fockQ (sdBetaQ ν i) (sdBetaQ ν j)
def sdDelta (i : Formalism.GradedWeylDivisibility.ssIdx n n ν) : MvPolynomial (Fin n × Fin n) ℚ :=
  sdC ν • ∑ j, (sdGram ν)⁻¹ i j • sdBetaQ ν j
end One
section Abstract
variable {K : Type} [Field K] [NumberField K]
end Abstract
section BaseChange
variable (K : Type) [Field K] [NumberField K] {n : ℕ}
def sdQK (σ : Type) : MvPolynomial σ ℚ →ₗ[ℤ] MvPolynomial σ K :=
  (MvPolynomial.map (algebraMap ℚ K)).toAddMonoidHom.toIntLinearMap
def sdBetaK (ν : Fin n → ℕ) (i : Formalism.GradedWeylDivisibility.ssIdx n n ν) : MvPolynomial (Fin n × Fin n) K :=
  MvPolynomial.map (algebraMap ℚ K) (sdBetaQ ν i)
def sdDeltaK (ν : Fin n → ℕ) (i : Formalism.GradedWeylDivisibility.ssIdx n n ν) : MvPolynomial (Fin n × Fin n) K :=
  MvPolynomial.map (algebraMap ℚ K) (sdDelta ν i)
end BaseChange
section Tensor
variable (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
def sdU (lam : ι → DomWeight n) (i : VVIdx lam) : Pol K ι n := ten fun τ => sdDeltaK K (lam τ).natW (i τ)
def sdV (lam : ι → DomWeight n) (i : VVIdx lam) : Pol K ι n := ten fun τ => sdBetaK K (lam τ).natW (i τ)
end Tensor
end Formalism.L2.DIV


