-- Prove2me | solution 1 for GlobalTheory.AdelicIwasawa.iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:26.111488+00:00
-- url     : https://prove2.me/submissions/8234370c-6157-49a1-887e-d15d1a09ec66

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalIwasawaDecompositionStatement
import Definitions.hex_a6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanIwasawaDecompositionStatement
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_2d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelic
import Theorems.hex_8c.hex_1b.Thm_GlobalTheory_AdelicIwasawaGlue_exists_arch_part
import Theorems.hex_df.hex_34.Thm_GlobalTheory_AdelicIwasawaGlue_exists_fin_part
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e9.hex_c3.Thm_GlobalTheory_AdelicU_eventually_proj_mem_stabLoc
import Theorems.hex_9a.hex_a6.Thm_GlobalTheory_AdelicU_mem_levelAll
import Theorems.hex_95.hex_2f.Thm_GlobalTheory_Cusp_IsoFlag_mem_par_adelic
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_T_archimedean_iwasawa_decomposition
import Theorems.hex_bf.hex_f1.Thm_GlobalTheory_T_local_iwasawa_decomposition
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory GlobalTheory.AdelicIwasawa
open GlobalTheory.AdelicU GlobalTheory.AdelicIwasawaGlue
namespace GlobalTheory.AdelicIwasawa
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (L : _) (a : _), Φ.IsGood D.sp.cm L a → ∀ g : GA D V, ∃ p : PA Φ.flag0, ∃ k ∈ (levelAll D.sp.cm.sig V.gram L a), g = p * k := by
  classical
  intro D V Φ L a hG g
  haveI : Submodule.IsLattice _ L := hG.1
  choose pf hpf kf hkf hf using fun v => GlobalTheory.T.local_iwasawa_decomposition D V Φ L a hG v (proj _ _ v g)
  choose pa hpa ka hka ha using fun w => GlobalTheory.T.archimedean_iwasawa_decomposition D V Φ L a hG w (projArch _ _ w g)
  have hS := (eventually_proj_mem_stabLoc D.sp.cm.sig V.gram L g)
  set S := (Filter.eventually_cofinite.1 hS).toFinset with hSdef
  obtain ⟨qa, qa1, qa2⟩ := exists_arch_part D.sp.cm.sig V.gram pa Finset.univ
  obtain ⟨qf, qf1, qf2⟩ := exists_fin_part D.sp.cm.sig V.gram pf S
  have hp : qa * qf ∈ PA Φ.flag0 := by
    refine GlobalTheory.Cusp.IsoFlag.mem_par_adelic.2 ⟨fun w => ?_, fun v => ?_⟩
    · rw [map_mul, qa2 w, qf1 w, mul_one, if_pos (Finset.mem_univ w)]; exact hpa w
    · rw [map_mul, qa1 v, qf2 v, one_mul]
      split_ifs
      · exact hpf v
      · exact one_mem _
  refine ⟨⟨qa * qf, hp⟩, (qa * qf)⁻¹ * g, mem_levelAll.2 ⟨fun v => ?_, fun w => ?_⟩, (mul_inv_cancel_left (qa * qf) g).symm⟩
  · rw [map_mul, map_inv, map_mul, qa1 v, qf2 v, one_mul]
    split_ifs with h
    · rw [hf v, inv_mul_cancel_left]; exact hkf v
    · rw [inv_one, one_mul]
      by_contra hc
      exact h ((Set.Finite.mem_toFinset _).2 hc)
  · rw [map_mul, map_inv, map_mul, qa2 w, qf1 w, mul_one, if_pos (Finset.mem_univ w), ha w, inv_mul_cancel_left]
    exact hka w
end GlobalTheory.AdelicIwasawa
