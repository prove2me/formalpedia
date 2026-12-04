-- Prove2me | solution 1 for GlobalTheory.LatAlmostAll.exists_int_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:56.234055+00:00
-- url     : https://prove2.me/submissions/4f2bb14a-e91d-4155-9108-a688698cb946

import Mathlib
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_2b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNonzeroIntSmulMemOfIsLattice
import Definitions.hex_91.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetAdelicUnitaryPreservesLatticeAlmostA
import Theorems.hex_9d.hex_bc.Thm_GlobalTheory_LatAlmostAll_exists_int_smul_mem
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_63.hex_85.Thm_Formalism_HN_DualPolygon_exists_int_smul_mem
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_cb.hex_b5.Thm_GlobalTheory_FiniteQuotientComap_exists_int_smul_mem
import Theorems.hex_51.hex_fa.Thm_GlobalTheory_IntSmulMemLatticeTwistedOperators_exists_int_smul_mem
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_IntegerScalarIntegral_exists_int_smul_mem
import Theorems.hex_bd.hex_53.Thm_GlobalTheory_IntegralMultiples_exists_int_smul_mem
import Theorems.hex_4d.hex_34.Thm_GlobalTheory_LatFin_exists_int_smul_mem
import Theorems.hex_5c.hex_5b.Thm_GlobalTheory_NearerNeighbour_exists_int_smul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.InertSph Matrix Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LatAlmostAll
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.LatAlmostAll
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.IsLattice E) (N : Matrix (Fin n) (Fin n) E) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ y ∈ L, c • (N *ᵥ y) ∈ L := by
  have key : ∀ L' : Submodule (𝓞 E) (Fin n → E), L'.FG → ∃ c : ℤ, c ≠ 0 ∧ ∀ y ∈ L', c • (N *ᵥ y) ∈ L := by
    intro L' hL'
    induction L', hL' using Submodule.fg_induction with
    | singleton x =>
      obtain ⟨c, hc, hx⟩ := exists_int_smul_mem L hL (N *ᵥ x)
      refine ⟨c, hc, fun y hy => ?_⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [Matrix.mulVec_smul, smul_comm]
      exact L.smul_mem r hx
    | sup A B _ _ hA hB =>
      obtain ⟨c, hc, hA⟩ := hA
      obtain ⟨d, hd, hB⟩ := hB
      refine ⟨c * d, mul_ne_zero hc hd, fun y hy => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      rw [Matrix.mulVec_add, smul_add]
      refine add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact zsmul_mem (hA a ha) d
      · rw [mul_smul]; exact zsmul_mem (hB b hb) c
  exact key L hL.fg
end GlobalTheory.LatAlmostAll
