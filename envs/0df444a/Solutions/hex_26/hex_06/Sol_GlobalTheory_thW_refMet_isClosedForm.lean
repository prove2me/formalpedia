-- Prove2me | solution 1 for GlobalTheory.thW_refMet_isClosedForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:56:22.872649+00:00
-- url     : https://prove2.me/submissions/94f1547c-6bad-4a54-9216-692fcfae92c4

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmooth
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
import Definitions.hex_a9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFormIsClosed
import Theorems.hex_2a.hex_52.Thm_GlobalTheory_ClosedRefCurv_mem_nbhd
import Theorems.hex_05.hex_24.Thm_GlobalTheory_ClosedRefCurv_isPotential_neg_sum_curvMet
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6f.hex_6c.Thm_GlobalTheory_AnRead_smoothOn_iff
import Theorems.hex_73.hex_e8.Thm_GlobalTheory_ShFam_CombCurv_mem_nbhd
import Theorems.hex_4c.hex_1f.Thm_GlobalTheory_metsOf_smooth
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry CategoryTheory MeasureTheory Set GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ProjVar Formalism.L2.Pj Formalism.L2.Geo GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.ClosedRefCurv
namespace GlobalTheory
theorem _root_.solution : OnCore fun D O x _ => ∀ c (σ : D.what₂.LL →+* ℂ) (u : D.what₂.Tau → Fin O.N → ℝ), GlobalTheory.Published.IsClosedForm (AnRead.all (O.var c).str σ (O.var c).dim) (thW (refMet x O.Φ) c σ u) := by
  intro D O x P _ _ _ c σ u y
  obtain ⟨ho, hs, he⟩ := isPotential_neg_sum_curvMet (fun r : DV.Rt D.what₂.Tau O.N => refMet x O.Φ c σ (rootExp _ r))
    (fun r => (GlobalTheory.metsOf_smooth _ _ _ _ _ _ _ x O.Φ c σ _).2.1) (fun r => u r.1 r.2) y
  exact ⟨_, _, mem_nbhd _ y, ho, (AnRead.smoothOn_iff _ _ ho).1 hs, he⟩
end GlobalTheory
