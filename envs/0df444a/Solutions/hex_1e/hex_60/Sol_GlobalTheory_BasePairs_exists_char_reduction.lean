-- Prove2me | solution 1 for GlobalTheory.BasePairs.exists_char_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:26:22.813117+00:00
-- url     : https://prove2.me/submissions/bee86786-00dc-455e-a66e-fc76b44fa89c

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Theorems.hex_05.hex_3f.Thm_GlobalTheory_BasePairs_IsTrace_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing O] [Algebra O LL] [TopologicalSpace LL]
variable {k : Type} [Field k] [Algebra O k]
namespace GlobalTheory.BasePairs
theorem _root_.solution {lam : O} (hs : Function.Surjective (algebraMap O k))
    (hk : ∀ x, algebraMap O k x = 0 ↔ lam ∣ x) (T : LocLat G Qp LL O) (u : O ≃ₗ[O] ↥T.L.T) (χ : G →* Oˣ)
    (hu : ∀ g a, latRep T.L g (u a) = (χ g : O) • u a) (ψ : G →* kˣ) (hψ : ∀ g, (ψ g : k) = algebraMap O k (χ g)) :
    ∃ q : ↥T.L.T →ₗ[O] (Fin 1 → k), Onto T (chr ψ) q ∧ KerIs lam q := by
  let q : ↥T.L.T →ₗ[O] (Fin 1 → k) := (LinearMap.pi fun _ => Algebra.linearMap O k) ∘ₗ u.symm.toLinearMap
  have hq : ∀ a j, q (u a) j = algebraMap O k a := fun a j => congrArg (algebraMap O k) (u.symm_apply_apply a)
  refine ⟨q, ⟨fun y => ?_, fun g x => ?_⟩, fun x => ?_⟩
  · obtain ⟨a, ha⟩ := hs (y 0)
    exact ⟨u a, funext fun j => by rw [hq, ha, Subsingleton.elim j 0]⟩
  · obtain ⟨a, rfl⟩ := u.surjective x
    rw [hu, map_smul, ← algebraMap_smul k, ← hψ]
    rfl
  · obtain ⟨a, rfl⟩ := u.surjective x
    constructor
    · intro h
      obtain ⟨b, rfl⟩ := (hk a).1 ((hq a 0).symm.trans (congrFun h 0))
      exact ⟨u b, map_smul u lam b⟩
    · rintro ⟨y, hy⟩
      rw [hy, map_smul, ← algebraMap_smul k, (hk lam).2 dvd_rfl, zero_smul]
end GlobalTheory.BasePairs
