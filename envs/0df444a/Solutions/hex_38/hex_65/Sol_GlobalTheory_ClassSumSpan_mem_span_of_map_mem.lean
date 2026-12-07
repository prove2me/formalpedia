-- Prove2me | solution 1 for GlobalTheory.ClassSumSpan.mem_span_of_map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:14:25.478175+00:00
-- url     : https://prove2.me/submissions/8f890620-c33b-42e1-bf5f-9eb00871ba0a

import Mathlib
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RawSeriesMoveDatum
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_4e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFirstStatement
import Definitions.hex_04.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionSecondStatement
import Definitions.hex_c8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixthStatement
import Definitions.hex_bf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelUnitValues
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalUnitaryMoveSelfDualToSplitStatement
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelTensorValues
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpan
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_96.hex_2f.Thm_GlobalTheory_SemilocalBasis_exists_linearIndependent
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassSumSpan
namespace GlobalTheory.ClassSumSpan
theorem _root_.solution {K M X : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup X] [Module ℂ X]
    {σ : K →+* ℂ} (L : M →ₛₗ[σ] X) (C : Submodule K M)
    (hL : ∀ (m : ℕ) (b : Fin m → M), (∀ j, b j ∈ C) → LinearIndependent K b → LinearIndependent ℂ fun j => L (b j))
    {S : Set M} (hS : S ⊆ C) {f : M} (hf : f ∈ C) (h : L f ∈ Submodule.span ℂ (L '' S)) : f ∈ Submodule.span K S := by
  by_contra hn
  obtain ⟨T, hT, hfT⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨T', hT', rfl⟩ := Finset.subset_set_image_iff.1 hT
  obtain ⟨B, hB, hsp, hli⟩ := exists_linearIndependent K (T' : Set M)
  have hfin : B.Finite := T'.finite_toSet.subset hB
  obtain ⟨m, e, hi, rfl⟩ := hfin.fin_param
  have h1 : LinearIndependent K e := (linearIndepOn_id_range_iff hi).1 hli
  have h2 : LinearIndependent K (Fin.cons f e : Fin (m + 1) → M) :=
    linearIndependent_finCons.2 ⟨h1, fun hm => hn (Submodule.span_mono (hB.trans hT') hm)⟩
  have h3 := hL _ _ (fun j => Fin.cases hf (fun j => hS (hT' (hB ⟨j, rfl⟩))) j) h2
  have h4 : (fun j => L ((Fin.cons f e : Fin (m + 1) → M) j)) = Fin.cons (L f) fun j => L (e j) :=
    funext fun j => Fin.cases rfl (fun _ => rfl) j
  rw [h4] at h3
  refine (linearIndependent_finCons.1 h3).2 (Submodule.span_le.2 ?_ hfT)
  intro x hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
  have h5 := Submodule.image_span_subset_span L (Set.range e) ⟨s, hsp.ge (Submodule.subset_span hs), rfl⟩
  rwa [← Set.range_comp] at h5
end GlobalTheory.ClassSumSpan
