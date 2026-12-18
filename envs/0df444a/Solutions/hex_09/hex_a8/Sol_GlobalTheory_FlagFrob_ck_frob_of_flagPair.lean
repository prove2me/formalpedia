-- Prove2me | solution 1 for GlobalTheory.FlagFrob.ck_frob_of_flagPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:34:00.23742+00:00
-- url     : https://prove2.me/submissions/431dc998-5c5a-4c32-b1bd-af98efac16eb

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_fd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveExtensionStatement
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExistsStatement
import Definitions.hex_04.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationChernClassAdditiveStatement
import Definitions.hex_32.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusChernClassScalingStatement
import Definitions.hex_3e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFrobeniusScaling
import Theorems.hex_94.hex_a9.Thm_GlobalTheory_FlagFrob_nonempty_iso_of_isFrob
import Theorems.hex_c4.hex_10.Thm_GlobalTheory_FlagFrob_ck_last_eq_sum
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_8c.hex_9c.Thm_GlobalTheory_T_ck_presentation_invariant
import Theorems.hex_90.hex_26.Thm_GlobalTheory_T_filtration_chern_class_additive
import Theorems.hex_1f.hex_09.Thm_GlobalTheory_T_frobenius_chern_class_scaling
import Theorems.hex_43.hex_8f.Thm_GlobalTheory_T_presentation_flag_filtration_exists
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagFrob
namespace GlobalTheory.FlagFrob
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (P P' : Pres B) (g : Γ(B.X, ⊤)), IsRootOfP p g p → Kills g P.mod → IsFrob p P.mod P'.mod → (haveI := P.iso; Nonempty (GlobalTheory.Vert.Model.FlagPair (GlobalTheory.Vert.Model.GenIso.ofHom P.ψ) P.r)) → ∀ k : ℕ, P'.ck p k = ((p : ℚ) ^ k) • P.ck p k := by
  intro O _ _ _ p _ _ _ B hB P P' g hg hK hF hFP k
  obtain ⟨Qs, Rs, h0, ⟨eQ⟩, hr, hKQ, hKR, hE⟩ := GlobalTheory.T.presentation_flag_filtration_exists O p B hB P g hK hFP
  obtain ⟨Ss, Rs', h0', hFS, hFR, hE'⟩ := GlobalTheory.T.filtration_chern_class_additive O p B hB g hg P.r Qs Rs h0 hr hKQ hKR hE
  obtain ⟨eS⟩ := nonempty_iso_of_isFrob (hFS (Fin.last _)) hF ⟨eQ⟩
  rw [GlobalTheory.T.ck_presentation_invariant O p B hB P' (Ss (Fin.last _)) ⟨eS.symm⟩ k,
    GlobalTheory.T.ck_presentation_invariant O p B hB P (Qs (Fin.last _)) ⟨eQ.symm⟩ k,
    ck_last_eq_sum hB _ Ss Rs' h0' hE' k, ck_last_eq_sum hB _ Qs Rs h0 hE k, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => GlobalTheory.T.frobenius_chern_class_scaling O p B hB (Rs i) (Rs' i) g hg (hr i) (hKR i) (hFR i) k
end GlobalTheory.FlagFrob
