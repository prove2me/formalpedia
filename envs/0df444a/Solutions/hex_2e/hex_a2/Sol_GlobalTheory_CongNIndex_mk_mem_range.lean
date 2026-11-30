-- Prove2me | solution 1 for GlobalTheory.CongNIndex.mk_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:56.415918+00:00
-- url     : https://prove2.me/submissions/94386a00-bb49-429f-91af-079b1758ff63

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_83.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosets
import Theorems.hex_e6.hex_22.Thm_GlobalTheory_CongNIndex_one_tmul_mem
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongNIndex
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CongNIndex
theorem _root_.solution (N : ℕ) (hN : 0 < N) (z : RInt F E) :
    Ideal.Quotient.mk (Ideal.span {(N : RInt F E)}) z ∈ (redO F E N).range := by
  let T : Subring (RInt F E) := (redO F E N).range.comap (Ideal.Quotient.mk _)
  have hN0 : Ideal.Quotient.mk (Ideal.span {(N : RInt F E)}) (N : RInt F E) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have key : RInt F E ≤ T.map (RInt F E).subtype := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨⟨x, o, rfl⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩)
    · exact ⟨embO F E o, ⟨o, rfl⟩, rfl⟩
    · obtain ⟨x, a, ha, e⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat F N hN).2 y hy
      refine ⟨embO F E (algebraMap (𝓞 F) (𝓞 E) x) + (N : RInt F E) * ⟨_, one_tmul_mem F E (a := a) ha⟩,
        ⟨algebraMap (𝓞 F) (𝓞 E) x, ?_⟩, ?_⟩
      · show redO F E N _ = Ideal.Quotient.mk _ _
        rw [map_add, map_mul, hN0, zero_mul, add_zero]
        rfl
      · show ((algebraMap F E (x : F)) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) + (N : AfE F E) * ((1 : E) ⊗ₜ[F] a) = (1 : E) ⊗ₜ[F] y
        rw [e, TensorProduct.tmul_add, Algebra.algebraMap_eq_smul_one (A := FiniteAdeleRing (𝓞 F) F),
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, nsmul_eq_mul]
  obtain ⟨w, hw, e⟩ := key z.2
  have : w = z := Subtype.ext e
  subst this
  exact hw
end GlobalTheory.CongNIndex
