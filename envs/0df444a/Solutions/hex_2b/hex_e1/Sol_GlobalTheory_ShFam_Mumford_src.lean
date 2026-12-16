-- Prove2me | solution 1 for GlobalTheory.ShFam.Mumford.src
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:13:30.853482+00:00
-- url     : https://prove2.me/submissions/d1f50f71-39ca-43d4-adde-107a6bcdea0c

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Theorems.hex_c3.hex_55.Thm_GlobalTheory_ShFam_Mumford_flagDeg_reindex
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Mumford
open Classical
namespace GlobalTheory.ShFam.Mumford
theorem _root_.solution (h : GlobalTheory.Published.MumfordProportionality) {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
    (s : FinalTheorems S κ) (L : CmList A) (Φ : s.Flag) (k : s.Comp) (la : D.what₂.Tau → Fin N → ℤ) :
    (((Φ.C k).Y.inter (fun _ => s.Lw L Φ k la) : ℤ) : ℝ) =
      GlobalTheory.TrueCx.covol ((s.U κ.σ₀).X k) * Formalism.DegreeFormula.flagDeg D.what₂.Tau N (fun τ i => (la τ i : ℝ)) := by
  have hU := s.isUnf
  have hσ := κ.good_σ₀
  show (((Φ.C k).Y.inter (fun _ => (Φ.C k).Lw (S.wt L la)) : ℤ) : ℝ) = _
  obtain ⟨Dw, hp, rfl, h2, Xo, sys⟩ := S
  rw [h _ _ _ _ _ _ _ _ _ s.T _ κ.e κ.σ₀ (s.U κ.σ₀) hσ hU Φ k]
  congr 1
  exact flagDeg_reindex L.ψ _ fun τ i => (la τ i : ℝ)
end GlobalTheory.ShFam.Mumford
