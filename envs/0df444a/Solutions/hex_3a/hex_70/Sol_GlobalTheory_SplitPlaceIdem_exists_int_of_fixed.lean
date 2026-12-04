-- Prove2me | solution 1 for GlobalTheory.SplitPlaceIdem.exists_int_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:38:22.510486+00:00
-- url     : https://prove2.me/submissions/beafe46d-1511-4d1d-bd66-6964feed9288

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_46.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceIdempotentLattice
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_SplitPlaceIdem_exists_of_fixed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_23.hex_82.Thm_GlobalTheory_WeilM_IsQuad_exists_of_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitPlaceIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SplitPlaceIdem
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) {x : 𝓞 E} (hx : σ x = x) :
    ∃ a : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) a = x := by
  obtain ⟨a, ha⟩ := exists_of_fixed h hx
  have hi : IsIntegral ℤ a := by
    have : IsIntegral ℤ (x : E) := x.isIntegral_coe
    rw [← ha] at this
    exact (isIntegral_algebraMap_iff (algebraMap F E).injective).1 this
  exact ⟨⟨a, hi⟩, Subtype.ext ha⟩
end GlobalTheory.SplitPlaceIdem
