-- Prove2me | solution 1 for GlobalTheory.H1fGeneratorBoundAlt.exists_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:58.871267+00:00
-- url     : https://prove2.me/submissions/c576ccd8-4846-4638-83e3-0b073539bbb1

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_25.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlochKatoGeneratorBound
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_H1fGeneratorsBis
import Definitions.hex_8c.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTer
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_H1fGeneratorBoundAlt_finrank_quot_smul_top
import Theorems.hex_49.hex_ca.Thm_GlobalTheory_H1fGeneratorBoundAlt_redMap_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorBoundAlt
open Module
variable {O : Type} [CommRing O]
namespace GlobalTheory.H1fGeneratorBoundAlt
theorem _root_.solution [IsLocalRing O] (I : Ideal O) [hI : I.IsMaximal] {N Z : Type}
    [AddCommGroup N] [Module O N] [Module.Free O N] [Module.Finite O N]
    [AddCommGroup Z] [Module O Z] [Module.Free O Z] [Module.Finite O Z] (f : N →ₗ[O] Z) :
    ∃ (m : ℕ) (z : Fin m → Z), Submodule.span O (Set.range z) ⊔ LinearMap.range f = ⊤ ∧
      m + finrank O N = finrank O Z + finrank (O ⧸ I) ↥(LinearMap.ker (redMap I f)) := by
  letI : Field (O ⧸ I) := Ideal.Quotient.field I
  haveI : Module.Finite (O ⧸ I) (N ⧸ (I • (⊤ : Submodule O N))) :=
    Module.Finite.of_restrictScalars_finite O _ _
  haveI : Module.Finite (O ⧸ I) (Z ⧸ (I • (⊤ : Submodule O Z))) :=
    Module.Finite.of_restrictScalars_finite O _ _
  set R := LinearMap.range (redMap I f) with hR
  let Q := (Z ⧸ (I • (⊤ : Submodule O Z))) ⧸ R
  let b := Module.finBasis (O ⧸ I) Q
  let π : Z →ₗ[O] Q := (R.mkQ.restrictScalars O).comp (Submodule.mkQ _)
  have hπ : Function.Surjective π :=
    (Submodule.mkQ_surjective R).comp (Submodule.mkQ_surjective _)
  choose z hz using fun i => hπ (b i)
  refine ⟨_, z, ?_, ?_⟩
  · have hJ : I ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, IsLocalRing.eq_maximalIdeal hI]
    refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hJ ?_)
    intro x _
    choose c hc using fun i => Ideal.Quotient.mk_surjective (b.repr (π x) i)
    have h0 : π (x - ∑ i, c i • z i) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero, ← b.sum_repr (π x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hz, ← hc]
      rfl
    obtain ⟨y, hy⟩ : Submodule.Quotient.mk (x - ∑ i, c i • z i) ∈ R :=
      (Submodule.Quotient.mk_eq_zero R).1 h0
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [redMap_mk, eq_comm, Submodule.Quotient.eq] at hy
    have : x = (∑ i, c i • z i + f y) + (x - ∑ i, c i • z i - f y) := by abel
    rw [this]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup ?_ ⟨y, rfl⟩) hy
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have h1 := R.finrank_quotient_add_finrank
    have h2 := (redMap I f).finrank_range_add_finrank_ker
    rw [finrank_quot_smul_top] at h1 h2
    change finrank (O ⧸ I) Q + _ = _ at h1
    rw [← hR] at h2
    omega
end GlobalTheory.H1fGeneratorBoundAlt
