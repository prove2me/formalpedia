-- Prove2me | solution 1 for GlobalTheory.SkewDblIwasawa.hasIwasawa_stabArch_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:20:30.214504+00:00
-- url     : https://prove2.me/submissions/19f4f289-6b56-4965-b23b-745615e82a19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_14.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIwasawaOfSmul
import Definitions.hex_26.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanBasisDoubledGram
import Theorems.hex_0e.hex_f8.Thm_GlobalTheory_SkewDblIwasawa_stabArch_eq_comap
import Theorems.hex_15.hex_8e.Thm_GlobalTheory_SkewDblIwasawa_hasIwasawa_of_smul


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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.SkewDblIwasawa
noncomputable section
open GlobalTheory GlobalTheory.SkewDblIwasawa
namespace GlobalTheory.SkewDblIwasawa
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    (c : E) (hc : c ≠ 0) (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (w : InfinitePlace F)
    (b : GL (Fin (n + n)) (w.Completion ⊗[F] E)) (h : HasIwasawa σ (c • Q) (stabArch σ (c • Q) w b)) :
    HasIwasawa σ Q (stabArch σ Q w b) := by
  rw [stabArch_eq_comap] at h ⊢
  exact hasIwasawa_of_smul σ c hc Q _ h
end GlobalTheory.SkewDblIwasawa
