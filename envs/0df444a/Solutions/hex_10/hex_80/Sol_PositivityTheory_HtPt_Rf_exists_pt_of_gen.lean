-- Prove2me | solution 1 for PositivityTheory.HtPt.Rf.exists_pt_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:56:43.267138+00:00
-- url     : https://prove2.me/submissions/c4e5f09a-c23d-4876-9046-8fe079899053

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsCounitEqOneMulEqZeroOfIsNilpotent
import Definitions.hex_c2.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RfHopf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open scoped TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rf
namespace PositivityTheory.HtPt.Rf
theorem _root_.solution {C R A : Type} [Field C] [CommRing R] [IsDomain R] [Algebra R C]
    [IsFractionRing R C] [IsIntegrallyClosed R] [CommRing A] [Algebra R A] [Module.Finite R A]
    (φ : A →ₐ[R] C) : ∃ ψ : A →ₐ[R] R, ∀ a, algebraMap R C (ψ a) = φ a := by
  have h : ∀ a : A, ∃ r : R, algebraMap R C r = φ a := fun a =>
    IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := R) a).map φ)
  choose f hf using h
  have inj := IsFractionRing.injective R C
  let ψ : A →ₐ[R] R :=
    { toFun := f,
      map_one' := inj (by rw [hf, map_one, map_one]),
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, hf, hf]),
      map_zero' := inj (by rw [hf, map_zero, map_zero]),
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, hf, hf]),
      commutes' := fun r => inj (by rw [hf, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]) }
  exact ⟨ψ, fun a => hf a⟩
end PositivityTheory.HtPt.Rf
