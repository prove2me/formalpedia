-- Prove2me | solution 1 for GlobalTheory.FlagTan.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:13:10.530481+00:00
-- url     : https://prove2.me/submissions/9cf49c16-7bf6-4501-8939-40a5239fdabb

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ChartCoverFOfSecBaseChange
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Theorems.hex_e5.hex_7a.Thm_GlobalTheory_FlagTan_frMap_unique
import Theorems.hex_f9.hex_89.Thm_GlobalTheory_FlagTan_frMap_id
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_02.hex_f5.Thm_GlobalTheory_FrameEval_ChartCover_exists_lift
import Theorems.hex_20.hex_82.Thm_GlobalTheory_FrameEval_ChartCover_near
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_d3.hex_a1.Thm_GlobalTheory_T_exists_openChart_framedPoint_testRing
import Theorems.hex_39.hex_26.Thm_GlobalTheory_T_exists_universalFrame_testRing
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
namespace GlobalTheory.FlagTan
theorem _root_.solution [IsLocalRing S] (w w' : FrPt Xo c S) (hw : w'.x = w.x) :
    ∃ (p A : TRing c.F) (j : Sp p.R ⟶ Xo.XF c) (y₀ : FrPt Xo c p.R) (π : p.R →ₐ[c.F] A.R)
      (X : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) A.R) (s : (A.R)ˣ) (u : FrPt Xo c A.R)
      (a a' : A.R →ₐ[c.F] S), OpenChart j y₀ ∧ UnivFrame y₀ π X s u ∧ FrMap a u w ∧ FrMap a' u w' := by
  have hS : Out.SecBaseChangeSt := GlobalTheory.lawsFieldsSeparately.2.1
  obtain ⟨xF, h1, h2⟩ := ChartCover.exists_lift w
  obtain ⟨p, j, y₀, hj, hp⟩ := GlobalTheory.T.exists_openChart_framedPoint_testRing hS E H Dw l Xo c (xF (IsLocalRing.closedPoint S))
  obtain ⟨A, π, X, s, u, hu⟩ := GlobalTheory.T.exists_universalFrame_testRing hS E H Dw l Xo c p y₀
  have key : ∀ z : FrPt Xo c S, z.x = w.x → ∃ a : A.R →ₐ[c.F] S, FrMap a u z := fun z hz => by
    obtain ⟨g, hg, hT⟩ := ChartCover.near hS hj hu z xF (h1.trans hz.symm) h2 _ hp
    obtain ⟨z', a, h, ha⟩ := hT S (AlgHom.id _ _) (IsLocalRing.notMem_maximalIdeal.1 hg)
    exact ⟨a, frMap_unique h (frMap_id z) ▸ ha⟩
  obtain ⟨a, ha⟩ := key w rfl
  obtain ⟨a', ha'⟩ := key w' hw
  exact ⟨p, A, j, y₀, π, X, s, u, a, a', hj, hu, ha, ha'⟩
end GlobalTheory.FlagTan
