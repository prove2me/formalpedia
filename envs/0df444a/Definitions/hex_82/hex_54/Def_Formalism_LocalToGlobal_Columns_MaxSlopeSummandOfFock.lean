-- Prove2me | Definitions.hex_82.hex_54.Def_Formalism_LocalToGlobal_Columns_MaxSlopeSummandOfFock
-- name    : Formalism_LocalToGlobal_Columns_MaxSlopeSummandOfFock
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:35:04.310364+00:00
-- url     : https://prove2.me/theorems/825446bc-283a-5f84-90ea-cb2f62a14dfb
-- title:
--   Max Slope Summand Of Fock
-- statement:
--   Definitions and structural lemmas for Max Slope Summand Of Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MaxSlopeSummandOfFock.lean

import Mathlib
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_e2.hex_1b.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuB
import Definitions.hex_e1.hex_12.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ColumnParametrizationOffDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.HermitianLattices.TraceIntegrality
def TwistDeg (K : Type) [Field K] [NumberField K] [StarRing K] : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)),
    0 < n → (∀ τ, Submodule.IsLattice K (M τ)) →
    ∃ I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K, I ≠ 0 ∧ (I : Submodule (𝓞 K) K) = twId lam M ∧
      -(2 * Real.log (FractionalIdeal.absNorm I : ℝ) / (Module.finrank ℚ K : ℝ)) =
        ∑ τ, ((lam τ).detShift : ℝ) * ((n : ℝ) * (latK K (M τ)).mu)
def ShortBasis (E : Type) [Field E] [NumberField E] (n : ℕ) (Y : Submodule (𝓞 E) (Fin n → E)) (c : ℝ) : Prop :=
  ∃ y : Fin n → Fin n → E, (∀ i, y i ∈ Y) ∧ LinearIndependent E y ∧
    ∀ i, (∑ w : InfinitePlace E, ∑ a, (w (y i a)) ^ 2) / (nPl E : ℝ) ≤ c
section Places
variable (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [IsTotallyComplex E] [IsTotallyComplex K]
end Places
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
def ShortC (u : Pr.Word) : Prop :=
  ∀ d : (colGSD W Ch u 0).D, ShortBasis X.E (R.N 0) (d : DecoSet X.E (R.N 0) (Pr.vT u) Pr.vGs).1.Lsh ((R.k : ℝ) ^ 2 * (2 * vC X) ^ 2)
end Cols
end Formalism.L2.Col


