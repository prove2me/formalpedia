-- Prove2me | solution 1 for GlobalTheory.ChernWeilLine.pn_pos_of_isPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:16:36.652512+00:00
-- url     : https://prove2.me/submissions/8eece3af-7c70-4777-a4bc-e09f27c7cce1

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_45.hex_3f.Thm_GlobalTheory_Mean4O_exists_pn_eq
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open scoped Matrix ComplexOrder ContDiff
open GlobalTheory GlobalTheory.ChernWeilLine
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) {Δ : Y.Dv} (a : Fin (M.n + 1))
namespace GlobalTheory.ChernWeilLine
theorem _root_.solution {m : (cxSt F).Met Y (I.ε a) Δ} {Q : LocPot (M.X a)} (hQ : IsPot (I.pt a) m Q)
    {y : Pts Y (I.ε a)} {f : Y.Fn} (hf : Δ.GeneratesAt (under y) f) :
    0 < (cxSt F).pn Y (I.ε a) Δ m ((cxSt F).cx Y (I.ε a) f) y := by
  obtain ⟨g, hg⟩ := hQ ((I.pt a).symm y)
  have hp := (hg _ (Q.mem_U _)).2.1
  rw [Homeomorph.apply_symm_apply] at hp
  obtain ⟨c, hc, e⟩ := exists_pn_eq (C := cxSt F) hf
  rw [e m]
  exact mul_pos hc hp
end GlobalTheory.ChernWeilLine
