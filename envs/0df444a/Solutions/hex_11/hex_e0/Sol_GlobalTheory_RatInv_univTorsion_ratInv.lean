-- Prove2me | solution 1 for GlobalTheory.RatInv.univTorsion_ratInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:48:07.600193+00:00
-- url     : https://prove2.me/submissions/570f440b-c7bc-48af-946a-508222cd177a

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_17.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumUniquenessOnSimplyConnectedStatement
import Definitions.hex_70.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTwistByCharacterStatement
import Definitions.hex_37.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIndexPreservedByActionStatement
import Definitions.hex_50.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTransformUnderSymplecticStatement
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumTransformUnderUnipotentStatement
import Definitions.hex_eb.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneChainDescentFirst
import Theorems.hex_5a.hex_ea.Thm_GlobalTheory_RatInv_riem_int
import Theorems.hex_c4.hex_5f.Thm_GlobalTheory_RatInv_restrict
import Theorems.hex_e7.hex_3f.Thm_GlobalTheory_RatInv_cover_flat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PsiWZeroProd_main
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_c7.hex_3d.Thm_GlobalTheory_RealEmbeddingLemmaFirst_main
import Theorems.hex_a1.hex_57.Thm_GlobalTheory_RealEmbeddingLemmaSecond_main
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_4a.hex_be.Thm_GlobalTheory_SympBase_main
import Theorems.hex_0b.hex_af.Thm_GlobalTheory_T_datum_transform_under_symplectic
import Theorems.hex_9d.hex_18.Thm_GlobalTheory_T_flat_datum_transform_under_unipotent
import Theorems.hex_76.hex_f9.Thm_GlobalTheory_T_flat_datum_uniqueness_on_simply_connected
import Theorems.hex_19.hex_fb.Thm_GlobalTheory_T_isTorsionForm_congr_of_eventuallyEq
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_T_lattice_index_preserved_by_action
import Theorems.hex_42.hex_ee.Thm_GlobalTheory_T_siegel_period_map_simply_connected
import Theorems.hex_39.hex_ef.Thm_GlobalTheory_TorsionForm_FlatSame_main
import Theorems.hex_ad.hex_a8.Thm_GlobalTheory_UnivAction_tauU_symPart_of_isSymm
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatInv
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
namespace GlobalTheory.RatInv
theorem _root_.solution : GlobalTheory.Published.BismutKoehlerTorsion → Naturality → ∀ (g : ℕ) (γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g),
    (∀ i l, ∃ r : ℚ, γ.mat i l = r) → ∀ s ∈ siegel g, actB γ s ∈ siegel g ∧
      ∀ (v : symMat g) (T : Ext (1 + 1)), IsUnivTorsion g (actB γ s) (fderiv ℂ (actB γ) s v) T →
        IsUnivTorsion g s v T := by
  intro hBK hN g γ hγ s hs
  obtain ⟨hU, hSC⟩ := GlobalTheory.T.siegel_period_map_simply_connected g
  have hτ' := GlobalTheory.SympBase.main hU γ
  have hsymm : ∀ s ∈ siegel g, tauU (actB γ s) = moeb γ (tauU s) := fun s hs =>
    GlobalTheory.UnivAction.tauU_symPart_of_isSymm (hτ'.1.2.2 s hs).1
  have hmaps : Set.MapsTo (actB γ) (siegel g) (siegel g) := fun s hs => by
    show IsSiegel (tauU (actB γ s))
    rw [hsymm s hs]
    exact hτ'.1.2.2 s hs
  refine ⟨hmaps hs, ?_⟩
  rintro v T ⟨j, m, hd, hc, hT⟩
  obtain ⟨M, hM, hMle, hL, hLle, hpos, hcard⟩ := GlobalTheory.T.lattice_index_preserved_by_action g γ hγ
  have hdiff : DifferentiableOn ℂ (actB γ) (siegel g) := by
    have h1 : DifferentiableOn ℂ (fun s : symMat g => fun i k => moeb γ (tauU s) i k) (siegel g) :=
      differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun k => hτ'.1.2.1 i k
    exact ((GlobalTheory.UnivAction.symPartL g).differentiable.comp_differentiableOn h1).congr
      fun s _ => rfl

  have h1 := cover_flat hN hSC hd hc hL hLle ![fderiv ℂ (actB γ) s v] (hmaps hs) hT

  have h2 := (hN.1 (symMat g) (symMat g) g 1 (siegel g) tauU (latAct M γ) j m
    (restrict hd hL hLle) (siegel g) (actB γ) hU.1 hdiff hmaps ![v] s hs _).2 (by
      have hβ : (fun i => fderiv ℂ (actB γ) s (![v] i)) = ![fderiv ℂ (actB γ) s v] := by
        funext i; fin_cases i; rfl
      rw [hβ]; exact h1)

  have h3 := GlobalTheory.T.isTorsionForm_congr_of_eventuallyEq (symMat g) g 1 (tauU ∘ actB γ) (fun s => moeb γ (tauU s)) _ _ _ _ s _
    (Filter.eventually_of_mem (hU.1.mem_nhds hs) fun s hs => hsymm s hs) h2

  have h4 := hN.2.2.2.2.1 (symMat g) g 1 (siegel g) tauU M γ _ _ hU (GlobalTheory.T.datum_transform_under_symplectic g γ (latAct M γ) hL hLle j m hd)
    ![v] s hs _ h3
  obtain ⟨hd2, hc2⟩ := GlobalTheory.T.flat_datum_transform_under_unipotent g γ M hM hLle j m hd hc
  have h5 := GlobalTheory.T.flat_datum_uniqueness_on_simply_connected hN.2.2.1 hN.2.2.2.1 (symMat g) g 1 (siegel g) tauU hSC M (riem_int hMle) _ j _ m
    hd2 hc2 (restrict hd hM hMle) hc ![v] s hs _ h4

  obtain ⟨T0, -, hT0⟩ := hBK (symMat g) g 1 (siegel g) tauU (stdLat g) j m hd
    (hN.2.2.2.2.2.2 (symMat g) g (siegel g) tauU (stdLat g) j m hd hc) ![v]
  have h6 := cover_flat hN hSC hd hc hM hMle ![v] hs (((hT0 s hs).1 _).2 rfl)
  obtain ⟨TM, -, hTM⟩ := hBK (symMat g) g 1 (siegel g) tauU M j m (restrict hd hM hMle)
    (hN.2.2.2.2.2.2 (symMat g) g (siegel g) tauU M j m (restrict hd hM hMle) hc) ![v]
  have e1 := ((hTM s hs).1 _).1 h5
  have e2 := ((hTM s hs).1 _).1 h6
  have e : T = T0 s := by
    rw [← hcard] at e1
    exact smul_right_injective _ hpos.ne' (e1.trans e2.symm)
  exact ⟨j, m, hd, hc, e ▸ ((hT0 s hs).1 _).2 rfl⟩
end GlobalTheory.RatInv
