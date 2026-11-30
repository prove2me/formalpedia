-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.diffLat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:48.603829+00:00
-- url     : https://prove2.me/submissions/668eff78-8b3c-4b9a-8521-513de2351313

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
import Theorems.hex_bd.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_sum_dual_mul
import Theorems.hex_b1.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_HT_exists_different_mul_dualInt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigLat
open NumberField GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [NumberField K] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.EigLat
theorem _root_.solution [Fintype (E →+* K)] (I : Submodule (𝓞 E) (Fin N → E)) (s : E →+* K) :
    diffLat s I ≤ eigenLat I s := by
  classical
  rw [diffLat, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  choose z hz using HT.exists_different_mul_dualInt E x hx
  change (Pi.single s _ : (E →+* K) → Fin N → K) ∈ baseChangeLat K I
  have e : (Pi.single s (fun i => s (((x : E) • y) i)) : (E →+* K) → Fin N → K) =
      ∑ k, RingOfIntegers.mapRingHom s (z k) •
        (fun (σ : E →+* K) a => σ (((RingOfIntegers.basis E k : 𝓞 E) • y) a)) := by
    funext σ a
    have h1 : ∀ k, ((RingOfIntegers.mapRingHom s (z k) : 𝓞 K) : K) =
        s (x : E) * s (HT.dualInt E k) := fun k => by
      rw [← map_mul, ← hz k]; rfl
    have h2 := sum_dual_mul s σ
    have h3 : ∑ k, (RingOfIntegers.mapRingHom s (z k)) •
        (σ ((RingOfIntegers.basis E k : 𝓞 E) • y a)) =
        s (x : E) * σ (y a) *
          ∑ k, s (HT.dualInt E k) * σ ((RingOfIntegers.basis E k : 𝓞 E) : E) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def]
      change ((RingOfIntegers.mapRingHom s (z k) : 𝓞 K) : K) * _ = _
      rw [h1, Algebra.smul_def, map_mul]
      change _ * (σ ((RingOfIntegers.basis E k : 𝓞 E) : E) * _) = _
      ring
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [h3, h2]
    by_cases h : σ = s
    · subst h
      simp
    · simp [Pi.single_apply, h]
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, I.smul_mem _ hy, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.EigLat
