-- Prove2me | solution 1 for GlobalTheory.IdeleTate.evFin_norm_mem_of_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:02:38.742544+00:00
-- url     : https://prove2.me/submissions/837b3b8b-ed2c-4846-9fec-5d2fd2719b6e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOne
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IdeleTate
open GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IdeleTate
theorem _root_.solution {u : (AE F E)ˣ} (hu : u ∈ stab F E) (v : HeightOneSpectrum (𝓞 F)) :
    evFin F v (Algebra.norm (AF F) (u : AE F E)) ∈ v.adicCompletionIntegers F := by
  classical
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let b := Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)
  have hcoord : ∀ x i, GlobalTheory.IdeleDecay.coord F E x i = b.repr x i := fun x i => rfl
  have hlat : ∀ j, b j ∈ lat F E := by
    intro j i w
    rw [hcoord, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · rw [map_one]; exact one_mem _
    · rw [map_zero]; exact zero_mem _
  have hent : ∀ i j, evFin F v (Algebra.leftMulMatrix b (u : AE F E) i j) ∈ v.adicCompletionIntegers F := by
    intro i j
    have := ((hu (b j)).1 (hlat j)) i v
    rwa [hcoord, ← Algebra.leftMulMatrix_eq_repr_mul] at this
  rw [Algebra.norm_eq_matrix_det b, AlgHom.map_det, Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (prod_mem fun i _ => ?_) _
  exact hent _ _
end GlobalTheory.IdeleTate
