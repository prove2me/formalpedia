-- Prove2me | solution 1 for GlobalTheory.IndLine.frobInf_offEig_of_beta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:24:58.158653+00:00
-- url     : https://prove2.me/submissions/60a2350e-9e0a-4ea6-8d32-03b674912fd7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_08.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftCompatibleStatement
import Definitions.hex_64.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftVanishingStatement
import Definitions.hex_9b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftRecursionStatement
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLiftStatement
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBRealPlaceH1Branch
import Theorems.hex_24.hex_8e.Thm_GlobalTheory_IndLine_one_mem_KInf_of_real
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_00.hex_cb.Thm_GlobalTheory_T_exists_archOperator_compact_unitaryW
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine
namespace GlobalTheory.IndLine
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {B : Base F E} {a b : ℕ} {G : Geo σ a (b + 2)} {G₁ : Geo σ a b} {H' : Plane E (a + (b + 2)) (a + b)}
    {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {R : RealMaps F a (b + 2)} {Rf : FinMaps F a (b + 2)}
    {om₁ : Rep σ G₁.V G₁.W} {om₁' : Rep σ G₁.V' G₁.W} {R₁ : RealMaps F a b} {Rf₁ : FinMaps F a b}
    (hM : IsMatched B G X om om' R Rf) (hM₁ : IsMatched B G₁ X om₁ om₁' R₁ Rf₁) {φ : R.Pi →ₗ[ℂ] R₁.Pi}
    (hφ : IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) φ) {x : R.Pi}
    (hx : IsOffEig B G.M om R.p G₁.W H' X.β ((a : ℝ) / 2) x) : φ x = 0 := by
  obtain ⟨k, hk, t, hL, c, hc, hx⟩ := hx
  have hx0 : x ∈ (G.M.Pol B.ψ B.emb).map R.p := by rw [hM.real.quot.onto]; exact Submodule.mem_top
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hx0
  obtain ⟨A, hA⟩ := GlobalTheory.T.exists_archOperator_compact_unitaryW F E σ B _ _ G.V G.W G.M om X.β (X.β / X.α) hM.triple.base hM.triple.geo.hM
    hM.triple.weil k hk
  have h1 := hx f hf (A f) (hA f) rfl
  have hy0 : φ (R.p f) ∈ (G₁.M.Pol B.ψ B.emb).map R₁.p := by rw [hM₁.real.quot.onto]; exact Submodule.mem_top
  obtain ⟨g, hg, hgx⟩ := Submodule.mem_map.1 hy0
  have hacts : Acts (evI F) (om₁ (1, 1)) g g := by
    intro r _
    rw [show ((1 : UA σ G₁.V.J), (1 : UA σ G₁.W.J)) = 1 from rfl, map_one]
    rfl
  have h2 := hφ.cpt k hk t 1 hL (one_mem_KInf_of_real G₁.W B.emb) f hf (A f) (hA f) g hg g hacts hgx.symm
  rw [h1, map_smul, hgx] at h2
  have h3 : (c - (X.β t : ℂ) * (((absE F E t : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ)) • φ (R.p f) = 0 := by
    rw [sub_smul, h2, sub_self]
  exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hc)
end GlobalTheory.IndLine
