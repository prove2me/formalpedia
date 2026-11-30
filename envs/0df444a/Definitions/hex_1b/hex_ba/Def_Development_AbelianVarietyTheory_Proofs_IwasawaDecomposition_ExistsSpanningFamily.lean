-- Prove2me | Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpanningFamily
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpanningFamily
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:28.218905+00:00
-- url     : https://prove2.me/theorems/1bba912d-904e-43bd-bf59-e2e2cd5fedb4
-- title:
--   Exists Spanning Family
-- statement:
--   Definitions and structural lemmas for Exists Spanning Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSpanningFamily.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfForallMemFilV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.PhtSpan
open GlobalTheory.DRFil
section Ev
variable {Q F LL : Type} [Field Q] [CharZero Q] [Field F] [Algebra Q F] [FiniteDimensional Q F]
  [Field LL] [Algebra Q LL]
def ev (τ : F →ₐ[Q] LL) : LL ⊗[Q] F →ₗ[LL] LL :=
  (Algebra.TensorProduct.lift (AlgHom.id LL LL) τ (fun _ _ => Commute.all _ _)).toLinearMap
def e (τ : F →ₐ[Q] LL) : LL ⊗[Q] F := (exists_idem τ).choose
end Ev
end GlobalTheory.PhtSpan
namespace GlobalTheory.PhtSpan
open GlobalTheory.DRFil
section Mod
variable {Q F LL : Type} [Field Q] [CharZero Q] [Field F] [Algebra Q F] [FiniteDimensional Q F]
  [Field LL] [Algebra Q LL] {B : Type} [CommRing B] [Algebra Q B] [Algebra F B] [IsScalarTower Q F B]
  {V : Type} [AddCommGroup V] [Module LL V] [Module Q V] [IsScalarTower Q LL V]
end Mod
end GlobalTheory.PhtSpan
namespace GlobalTheory.PhtSpan
open GlobalTheory.DRFil
end GlobalTheory.PhtSpan


