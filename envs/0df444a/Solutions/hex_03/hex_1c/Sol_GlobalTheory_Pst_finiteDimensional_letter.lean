-- Prove2me | solution 1 for GlobalTheory.Pst.finiteDimensional_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:38.459005+00:00
-- url     : https://prove2.me/submissions/99a410b6-f08e-4ecf-b03b-ab0a6a18e764

import Mathlib
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_00.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrobeniusSemisimplification
import Definitions.hex_10.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNilpotentZpowSubOne
import Definitions.hex_23.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanMkQOneTmul
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Theorems.hex_73.hex_a7.Thm_GlobalTheory_Pst_letterMk_mul
import Theorems.hex_d7.hex_a0.Thm_GlobalTheory_Pst_span_letterMk
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {LL U D : Type} [Field LL] [Field U] [AddCommGroup D] [Module LL D] (m : U →+* End LL D)
  (F : Type) [Field F] [Algebra LL F] (τ : U →+* F)
namespace GlobalTheory.Pst
theorem _root_.solution {ι : Type} [Fintype ι] (b : ι → D)
    (hb : ∀ x, ∃ c : ι → U, x = ∑ i, m (c i) (b i)) : FiniteDimensional F (Letter m F τ) := by
  refine ⟨⟨(Set.finite_range fun i => letterMk m F τ (b i)).toFinset, eq_top_iff.mpr ?_⟩⟩
  rw [← span_letterMk, Submodule.span_le, Set.Finite.coe_toFinset]
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, rfl⟩ := hb x
  rw [letterMk, tmul_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := letterMk_mul m F τ (c i) (b i)
  rw [letterMk] at this
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.Pst
