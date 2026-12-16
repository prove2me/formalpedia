-- Prove2me | solution 1 for GlobalTheory.ShFam.FinalTheorems.toCpt_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:45:45.859482+00:00
-- url     : https://prove2.me/submissions/a5e421bc-78ab-46cd-8c8a-4f6a61568b6c

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMoebZero
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Theorems.hex_82.hex_83.Thm_GlobalTheory_ShFam_FinalTheorems_p0_eq
import Theorems.hex_e6.hex_08.Thm_GlobalTheory_ShFam_FinalTheorems_zOf_frameOver
import Theorems.hex_ac.hex_e4.Thm_GlobalTheory_ShFam_FinalTheorems_framePt_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a4.hex_c3.Thm_GlobalTheory_HodgeDomain_moeb_mem
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
open GlobalTheory.ShFam.FinalTheorems
variable (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp)
namespace GlobalTheory.ShFam.FinalTheorems
theorem _root_.solution {g : D.what₂.Tau → GL (Fin j ⊕ Fin (N - j)) ℂ}
    (hg : g ∈ gammaU (s.fd k) s.j_le (s.lab L k)) {z : Pt D.what₂.Tau j (N - j)}
    (hz : z ∈ DomI D.what₂.Tau j (N - j)) : s.toCpt L k (moebI g z) = s.toCpt L k z :=
  (s.framePt_eq L k hg (by
    rw [s.zOf_frameOver L k hz, s.zOf_frameOver L k (z := moebI g z)
      fun t => moeb_mem (gammaU_le _ _ _ (s.p0_eq k) hg t trivial) (hz t)])).symm
end GlobalTheory.ShFam.FinalTheorems
