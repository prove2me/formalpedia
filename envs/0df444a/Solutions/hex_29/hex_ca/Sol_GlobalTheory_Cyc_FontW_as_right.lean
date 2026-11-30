-- Prove2me | solution 1 for GlobalTheory.Cyc.FontW.as_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:22:27.809125+00:00
-- url     : https://prove2.me/submissions/598862e9-ecb6-44ed-846f-d8b5ce2ad138

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW
namespace GlobalTheory.Cyc.FontW
theorem _root_.solution {R X N P : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [Module.Flat R P] (i : X →ₗ[R] N) (f : N →ₗ[R] N)
    (h1 : ∀ y, ∃ b, f b - b = y) (hi : ∀ x, f (i x) = i x) (h2 : ∀ b, f b = b → ∃ x, b = i x) :
    (∀ y, ∃ b, f.rTensor P b - b = y) ∧ ∀ b, f.rTensor P b = b → ∃ x, b = i.rTensor P x := by
  have e : (f - LinearMap.id).rTensor P = f.rTensor P - LinearMap.id := by
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_id]
  refine ⟨fun y => ?_, fun b hb => ?_⟩
  · obtain ⟨b, hb⟩ := LinearMap.rTensor_surjective P (g := f - LinearMap.id) (fun y => h1 y) y
    exact ⟨b, by rw [e] at hb; exact hb⟩
  · have hex : Function.Exact i (f - LinearMap.id : N →ₗ[R] N) := fun y =>
      ⟨fun hy => (h2 y (sub_eq_zero.1 hy)).imp fun _ h => h.symm, by
        rintro ⟨x, rfl⟩; exact sub_eq_zero.2 (hi x)⟩
    obtain ⟨x, hx⟩ := (Module.Flat.rTensor_exact P hex b).1 (by rw [e]; exact sub_eq_zero.2 hb)
    exact ⟨x, hx.symm⟩
end GlobalTheory.Cyc.FontW
