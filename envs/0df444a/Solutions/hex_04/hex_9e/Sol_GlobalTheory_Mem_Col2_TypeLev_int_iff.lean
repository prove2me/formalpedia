-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:20:37.430052+00:00
-- url     : https://prove2.me/submissions/fdcbf25a-a419-4ee4-a0ac-fc4874faca76

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_91.hex_f9.Thm_GlobalTheory_Mem_ColAd_Sm_mulVec
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E] [NeZero n]
namespace GlobalTheory.Mem.Col2.TypeLev
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (d : GL (Fin n) (v.adicCompletionIntegers F)) (x : Fin n → v.adicCompletion F) :
    (∀ b, x b ∈ v.adicCompletionIntegers F) ↔
      ∀ b, (((bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) d)⁻¹ : GL (Fin n) (v.adicCompletion F)) :
        Matrix (Fin n) (Fin n) (v.adicCompletion F)).mulVec x b ∈ v.adicCompletionIntegers F := by
  have key : ∀ (d : GL (Fin n) (v.adicCompletionIntegers F)) (x : Fin n → v.adicCompletion F), (∀ b, x b ∈ v.adicCompletionIntegers F) →
      ∀ b, (bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) d).1.mulVec x b ∈ v.adicCompletionIntegers F :=
    fun d x hx b => sum_mem fun c _ => mul_mem (d.1 b c).2 (hx c)
  refine ⟨fun h => by rw [← map_inv]; exact key _ _ h, fun h b => ?_⟩
  have := key d _ h b
  rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
end GlobalTheory.Mem.Col2.TypeLev
