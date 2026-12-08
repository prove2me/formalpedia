-- Prove2me | solution 1 for GlobalTheory.UnitaryRestr.mem_iff_proj_mem_stabLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:42:20.87409+00:00
-- url     : https://prove2.me/submissions/c21a404a-5396-4532-b8b3-853e2ee1e1bd

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComponents
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCommutesMajorant
import Definitions.hex_b7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalStabilizerMem
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_39.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedProductUnitaryGroup
import Theorems.hex_77.hex_f8.Thm_GlobalTheory_KBridgeConv_local_of_ofGAd_mem_stabK
import Theorems.hex_3f.hex_2b.Thm_GlobalTheory_KBridge_ofGAd_mem_stabK
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_66.hex_8c.Thm_GlobalTheory_ThK_LemF_QuotInv_IwasawaAt_proj_eq_one_of_at
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.UnitaryRestr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnitaryRestr
theorem _root_.solution {B : Base F E} {n : ℕ} {X : Spc F E n} (hL : X.L.IsLattice E)
    {K : Subgroup (UA σ X.J)} (hK : IsStab B K) {v : Pl F} {u : UA σ X.J} (hu : u ∈ UAt σ X (evFin F v)) :
    u ∈ K ↔ proj σ X.Jᵀ v (toG X.J u) ∈ stabLoc σ X.Jᵀ X.L v := by
  have e : GlobalTheory.IwLine.ofGAd σ X.J (toG X.J u) = u := MulEquiv.apply_symm_apply _ u
  constructor
  · intro h
    have h' : GlobalTheory.IwLine.ofGAd σ X.J (toG X.J u) ∈ GlobalTheory.StabHaar.stabK (σ := σ) B X := by
      rw [e]; exact (hK u).1 h
    exact (GlobalTheory.KBridgeConv.local_of_ofGAd_mem_stabK F E σ B n X hL _ h').2 v
  · intro h
    obtain ⟨h1, h2⟩ := LemF.QuotInv.IwasawaAt.proj_eq_one_of_at hu
    have h' := GlobalTheory.KBridge.ofGAd_mem_stabK F E σ B n X hL (toG X.J u) (fun w => by
        rw [h2 w, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
        exact Commute.one_left _) (fun u' => by
        by_cases hu' : u' = v
        · subst hu'; exact h
        · rw [h1 u' hu']; exact one_mem _)
    rw [e] at h'
    exact (hK u).2 h'
end GlobalTheory.UnitaryRestr
