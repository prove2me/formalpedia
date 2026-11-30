-- Prove2me | Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:48.136592+00:00
-- url     : https://prove2.me/theorems/b680831f-45a5-4117-a54c-5081cbb00fd7
-- title:
--   Norm Map Integral Property
-- statement:
--   Definitions and structural lemmas for Norm Map Integral Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
section Eval
variable {O O' E : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Field E] [Algebra O E]
  {n : ℕ}
def evalRight (P : O[X]) (M : Matrix (Fin n) (Fin n) E) (hM : aeval M P = 0) :
    AdjoinRoot P →ₐ[O] Matrix (Fin n) (Fin n) E :=
  Ideal.Quotient.liftₐ (Ideal.span {P}) (aeval M) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [hM])
def evalLeft (j : O' →ₐ[O] E) : O' →ₐ[O] Matrix (Fin n) (Fin n) E :=
  ((Algebra.ofId E (Matrix (Fin n) (Fin n) E)).restrictScalars O).comp j
theorem evalLeft_commute (j : O' →ₐ[O] E) (P : O[X]) (M : Matrix (Fin n) (Fin n) E)
    (hM : aeval M P = 0) (x : O') (y : AdjoinRoot P) :
    Commute (evalLeft j x : Matrix (Fin n) (Fin n) E) (evalRight P M hM y) :=
  Algebra.commutes (j x) (evalRight P M hM y)
def evalT (j : O' →ₐ[O] E) (P : O[X]) (M : Matrix (Fin n) (Fin n) E) (hM : aeval M P = 0) :
    O' ⊗[O] AdjoinRoot P →ₐ[O] Matrix (Fin n) (Fin n) E :=
  Algebra.TensorProduct.lift (evalLeft j) (evalRight P M hM)
    (evalLeft_commute j P M hM)
end Eval
section Norm
variable {k E O O' : Type} [Field k] [Field E] [Algebra k E] [CommRing O] [CommRing O']
  [Algebra O O'] [Algebra O k] [Algebra O E] [IsScalarTower O k E]
end Norm
section Unit
variable {O : Type} [CommRing O]
end Unit
section Final
end Final
end
end GlobalTheory.CompanionTheory.UnitNorm


