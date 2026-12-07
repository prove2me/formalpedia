-- Prove2me | solution 1 for GlobalTheory.ConeSmallSer.tsum_eq_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:22.610552+00:00
-- url     : https://prove2.me/submissions/bbf59460-775e-4881-bb13-cd88a1ca5099

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Theorems.hex_eb.hex_b8.Thm_GlobalTheory_ConeSmallSer_union_eq
import Theorems.hex_f5.hex_c2.Thm_GlobalTheory_ConeSmallSer_disjoint_line_mid
import Theorems.hex_69.hex_df.Thm_GlobalTheory_ConeSmallSer_disjoint_lm_big
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ConeSmallSer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ConeSmallSer
theorem _root_.solution (x : Fin n → E) (T : Set (UA σ J)) (f : UA σ J → ℂ) (h : UA σ J)
    (hs : Summable fun t : T => f (t.1 * h)) :
    ∑' t : T, f (t.1 * h) = partSum f (lineSet x T) h + partSum f (midSet x T) h + partSum f (bigSet x T) h := by
  set g : UA σ J → ℂ := fun t => f (t * h) with hg
  have hsub : ∀ S ⊆ T, Summable (g ∘ ((↑) : S → UA σ J)) := by
    intro S hST
    have hind : Summable (T.indicator g) := summable_subtype_iff_indicator.1 hs
    exact (hind.subtype S).congr fun t => Set.indicator_of_mem (hST t.2) g
  have hLT : lineSet x T ⊆ T := fun t ht => ht.1
  have hMT : midSet x T ⊆ T := fun t ht => ht.1
  have hBT : bigSet x T ⊆ T := fun t ht => ht.1
  change ∑' t : T, g t = _
  rw [tsum_congr_set_coe g (union_eq x T), Summable.tsum_union_disjoint (disjoint_lm_big x T)
      (hsub _ (Set.union_subset hLT hMT)) (hsub _ hBT),
    Summable.tsum_union_disjoint (disjoint_line_mid x T) (hsub _ hLT) (hsub _ hMT)]
  rfl
end GlobalTheory.ConeSmallSer
