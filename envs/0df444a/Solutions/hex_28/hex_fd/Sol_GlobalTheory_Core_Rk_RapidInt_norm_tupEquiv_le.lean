-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RapidInt.norm_tupEquiv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T19:05:20.115832+00:00
-- url     : https://prove2.me/submissions/88d62366-4738-4751-a390-0dda3f73b23a

import Mathlib
import Definitions.hex_c0.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsResRing
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Theorems.hex_c7.hex_24.Thm_GlobalTheory_Core_Rk_RapidInt_norm_toMixed_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.RapidInt
open scoped TensorProduct ENNReal NNReal ComplexConjugate Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Cont GlobalTheory.GaugeEx GlobalTheory.Core.Rk.NSing
open NumberField.mixedEmbedding
open scoped Classical
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (M n : ℕ)
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
namespace GlobalTheory.Core.Rk.RapidInt
theorem _root_.solution (X : Fin n → Fin M → Ainf F ⊗[F] E) : ‖tupEquiv F E b M n X‖ ≤ sizeTup b X := by
  have h0 : ∀ a i k v, 0 ≤ ‖(Algebra.TensorProduct.basis (Ainf F) b).repr (X a i) k v‖ := fun _ _ _ _ => norm_nonneg _
  have hS : 0 ≤ sizeTup b X := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun v _ => h0 a i k v
  refine (pi_norm_le_iff_of_nonneg hS).2 fun a => (pi_norm_le_iff_of_nonneg hS).2 fun i =>
    (pi_norm_le_iff_of_nonneg hS).2 fun k => ?_
  change ‖InfiniteAdeleRing.ringEquiv_mixedSpace F ((Algebra.TensorProduct.basis (Ainf F) b).repr (X a i) k)‖ ≤ _
  refine (norm_toMixed_le F _).trans ?_
  calc ∑ v, ‖(Algebra.TensorProduct.basis (Ainf F) b).repr (X a i) k v‖ ≤ sizeInf b (X a i) :=
        Finset.single_le_sum (f := fun k => ∑ v, ‖(Algebra.TensorProduct.basis (Ainf F) b).repr (X a i) k v‖)
          (fun k _ => Finset.sum_nonneg fun v _ => h0 a i k v) (Finset.mem_univ k)
    _ ≤ ∑ i, sizeInf b (X a i) :=
        Finset.single_le_sum (f := fun i => sizeInf b (X a i))
          (fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun v _ => h0 a i k v) (Finset.mem_univ i)
    _ ≤ sizeTup b X :=
        Finset.single_le_sum (f := fun a => ∑ i, sizeInf b (X a i))
          (fun a _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun v _ => h0 a i k v)
          (Finset.mem_univ a)
end GlobalTheory.Core.Rk.RapidInt
