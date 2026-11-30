-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:52.78882+00:00
-- url     : https://prove2.me/submissions/3dfa0680-aec6-4854-a04a-569c94622f76

import Definitions.hex_57.hex_79.Def_Formalism_TruncatedSeriesCounting_LemmaDetPoly
import Definitions.hex_8d.hex_c8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthQuotSmulRangeFree
import Definitions.hex_a1.hex_31.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_PropEta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.NG Formalism.NG.QuotientPowerLengths Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Module IsDiscreteValuationRing
noncomputable section
universe u v w
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type*} [Finite X]
  {T : Subalgebra O (X → O)} {V : Type*} [AddCommGroup V] [Module (FractionRing O) V]
  [Module O V] [IsScalarTower O (FractionRing O) V] [FiniteDimensional (FractionRing O) V]
  {act : T →+* Module.End (FractionRing O) V}
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
theorem _root_.solution (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, f x ≠ f y) (S : Set X) :
    ∃ u ∈ T, (∀ x ∈ S, u x = 0) ∧ ∀ y ∉ S, u y ≠ 0 := by
  classical
  have := Fintype.ofFinite X
  choose f hfT hf using hs
  let F : X → X → (X → O) := fun y x =>
    if h : y = x then 1 else f y x h - algebraMap O (X → O) (f y x h x)
  have hFT : ∀ y x, F y x ∈ T := by
    intro y x
    simp only [F]
    split_ifs with h
    · exact one_mem _
    · exact sub_mem (hfT y x h) (T.algebraMap_mem _)
  let e : X → (X → O) := fun y => ∏ x, F y x
  have heT : ∀ y, e y ∈ T := fun y => prod_mem fun x _ => hFT y x
  have he_self : ∀ y, e y y ≠ 0 := by
    intro y
    simp only [e, Finset.prod_apply]
    rw [Finset.prod_ne_zero_iff]
    intro x _
    simp only [F]
    split_ifs with h
    · simp
    · simp only [Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      exact sub_ne_zero.mpr (fun h' => hf y x h h')
  have he_other : ∀ y z, y ≠ z → e y z = 0 := by
    intro y z hyz
    simp only [e, Finset.prod_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    simp only [F, dif_neg hyz, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  refine ⟨∑ y ∈ Finset.univ.filter (· ∉ S), e y, sum_mem fun y _ => heT y, ?_, ?_⟩
  · intro x hx
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun y hy => he_other y x ?_
    rintro rfl
    exact (Finset.mem_filter.mp hy).2 hx
  · intro y hy
    rw [Finset.sum_apply, Finset.sum_eq_single y]
    · exact he_self y
    · intro b _ hb
      exact he_other b y hb
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩) h
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
