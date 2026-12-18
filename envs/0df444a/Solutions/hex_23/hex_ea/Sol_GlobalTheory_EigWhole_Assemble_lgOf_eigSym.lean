-- Prove2me | solution 1 for GlobalTheory.EigWhole.Assemble.lgOf_eigSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T06:59:18.777296+00:00
-- url     : https://prove2.me/submissions/af135cb1-94b9-44a7-8da5-4f00d5a91d32

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedMetricArithmeticFunctionShiftStatement
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFlagWholeSymbolMultiple
import Definitions.hex_e0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelOfHypotheses
import Theorems.hex_8b.hex_ec.Thm_GlobalTheory_EigWhole_Assemble_lgOf_neg_congr
import Theorems.hex_00.hex_c0.Thm_GlobalTheory_EigWhole_Assemble_eigAt_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c3.hex_38.Thm_GlobalTheory_ConstLat_eigSym_inl
import Theorems.hex_f1.hex_94.Thm_GlobalTheory_ConstLat_eigSym_inr
import Theorems.hex_a9.hex_2a.Thm_GlobalTheory_ConstLat_expo_eigSym
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_0e.hex_79.Thm_GlobalTheory_ShFam_Pad_LieGen_letterOf_rootEquiv
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstLat.eigSym_inl
attribute [local simp] GlobalTheory.ConstLat.eigSym_inr



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ConstLat GlobalTheory.ArInt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open GlobalTheory.ShFam.Pad.LieGen
open scoped Classical
open GlobalTheory GlobalTheory.EigWhole GlobalTheory.EigWhole.Assemble
variable {D : D7} (O : Setup D)
namespace GlobalTheory.EigWhole.Assemble
theorem _root_.solution {T : Finset ℕ} {R : ℝ} {c : O.s.Comp} (hA : AwayAgree O T R c)
    (i : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N)) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (ε : GlobalTheory.TrueGeo.Ext v)
    (y : GlobalTheory.TrueGeo.AlgPt (O.var c)) (hv : ¬ resP v ∣ (NumberField.discr D.host.E).natAbs) :
    lgOf (O.Φ.C c) (wholeSym (ArIn.ind T) (some R) i) v ε y =
      lgOf (O.Φ.C c) (eigSym O.S.Dw (ArIn.ind T) (some R) i) v ε y := by
  have key (k : Fin (D.R.f * O.N)) : lgOf (O.Φ.C c) (wholeSym (ArIn.ind T) (some R) (.inl k : _ ⊕ Fin _)) v ε y =
      lgOf (O.Φ.C c) (eigSym O.S.Dw (ArIn.ind T) (some R) (.inl k : _ ⊕ Fin _)) v ε y := by
    rw [eigSym_inl, eigAt_eq]
    exact hA k _ (letterOf_rootEquiv O.S k) v ε y hv
  rcases i with k | k
  · exact key k
  · have h := lgOf_neg_congr (O.Φ.C c) (expo_eigSym O.S.Dw _ _ _).symm v ε y (key k.rev)
    rw [eigSym_inl, eigAt_eq, wholeSym, ← Finsupp.single_neg, ← Finsupp.single_neg] at h
    rw [eigSym_inr, eigAt_eq]
    exact h
end GlobalTheory.EigWhole.Assemble
