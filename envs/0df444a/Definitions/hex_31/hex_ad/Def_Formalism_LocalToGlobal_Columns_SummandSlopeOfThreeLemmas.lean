-- Prove2me | Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
-- name    : Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:13:11.337405+00:00
-- url     : https://prove2.me/theorems/31adddd7-bd87-5997-bdee-c10187e7f6c0
-- title:
--   Summand Slope Of Three Lemmas
-- statement:
--   Definitions and structural lemmas for Summand Slope Of Three Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeOfThreeLemmas.lean

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
section Defs
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
@[reducible] def latK (M : Submodule (𝓞 K) (Fin n → K)) : HLat K :=
  ofFormB (Pi.basisFun K (Fin n)) M (formAt (Pi.basisFun K (Fin n)) (hStd K n))
@[reducible] def weylH (lam : DomWeight n) (M : Submodule (𝓞 K) (Fin n → K)) : HLat K :=
  ofFormB (bVV K (oneW lam)) (delK (oneW lam) fun _ => M) (formAt (bVV K (oneW lam)) (stdPair K lam))
@[reducible] def tenH {ι : Type} [Fintype ι] (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) : HLat K :=
  ofFormB (bVV K lam) (delK lam M) (formAt (bVV K lam) (pairK lam fun _ => 1))
def WeylFunct : Prop :=
  ∀ (n : ℕ) (lam : DomWeight n) (M : Submodule (𝓞 K) (Fin n → K)), Submodule.IsLattice K M →
    (weylH K lam M).mu = ((∑ i, lam.w i : ℤ) : ℝ) * (latK K M).mu + (stdDelH K lam).mu
def TensorSlope : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)),
    (∀ τ, Submodule.IsLattice K (M τ)) → (tenH K lam M).mu = ∑ τ, (weylH K (lam τ) (M τ)).mu
end Defs
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
def EEC (u : Pr.Word) (d : (colGSD W Ch u 0).D) (τ : X.Tau) : Submodule (𝓞 X.K) (Fin (R.N 0) → X.K) :=
  dualFr (tauLat X.emb τ (d : DecoSet X.E (R.N 0) (Pr.vT u) Pr.vGs).1.Lsh)
def EESlope (u : Pr.Word) : Prop :=
  ∀ (d : (colGSD W Ch u 0).D) (τ : X.Tau), (latK X.K (EEC W Ch u d τ)).mu = -(logTC Pr u) / (R.k : ℝ)
end Cols
end Formalism.L2.Col


