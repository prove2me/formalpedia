-- Prove2me | Definitions.hex_ed.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PeriodDatumSignCharactersMemEvalImage
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PeriodDatumSignCharactersMemEvalImage
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T18:51:58.951231+00:00
-- url     : https://prove2.me/theorems/ed692cc1-1985-49c5-b2bf-35b64a55187a
-- title:
--   Period Datum Sign Characters Mem Eval Image
-- statement:
--   Definitions and structural lemmas for Period Datum Sign Characters Mem Eval Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/PeriodDatumSignCharactersMemEvalImage.lean

import Mathlib
import Definitions.hex_51.hex_3c.Def_ReciprocityTheory_DualLattices_HtdOf
import Definitions.hex_9d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvBasicNEvalSubCoeffMem
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChartFirstOrderMemSpan
import Definitions.hex_59.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NsmulFAddSqZeroEq
import Definitions.hex_da.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffDvdOfAevalAddSqZero
import Definitions.hex_5e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PSerFrobOfInvariance
import Definitions.hex_62.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffDecomp
import Definitions.hex_42.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChartPSmulLiftEqBt
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FAddNsmulFEqEvalPolyFrob
import Definitions.hex_32.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LocalFactorModPNilOver
import Definitions.hex_91.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvBtOfTangentOfSeries
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HtDualExists
import Definitions.hex_a5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvImgIsLatSubring
import Definitions.hex_e5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValNatCastSmul
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingNsmulRight
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingTensorProductOfFiniteOfPoints
import Definitions.hex_0a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvHopfOfTensorLocal
import Definitions.hex_8d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PointsEqTangent
import Definitions.hex_bc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalDerivation
import Definitions.hex_84.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvCotOfUnivDer
import Theorems.hex_5e.hex_e3.Thm_GlobalTheory_CotPoints_points_eq_tangent
import Theorems.hex_98.hex_40.Thm_GlobalTheory_CotUniv_universal_derivation
import Theorems.hex_1f.hex_34.Thm_GlobalTheory_EvAct_evImg_act_stable
import Theorems.hex_cb.hex_00.Thm_GlobalTheory_EvHopf_evHopf_of_tensorLocal
import Theorems.hex_13.hex_b7.Thm_GlobalTheory_chart_fAdd_firstOrder
import Theorems.hex_79.hex_fd.Thm_GlobalTheory_chart_p_smul_lift_eq_bt
import Theorems.hex_70.hex_5e.Thm_GlobalTheory_coeff_dvd_of_aeval_add_sq_zero
import Theorems.hex_6c.hex_a0.Thm_GlobalTheory_evBt_of_tangent_of_series
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_evCot_of_univDer
import Theorems.hex_6c.hex_3d.Thm_GlobalTheory_evHt_of_lam
import Theorems.hex_c4.hex_69.Thm_GlobalTheory_evImg_isLat_subring
import Theorems.hex_b6.hex_2b.Thm_GlobalTheory_fAdd_nsmulF_eq_eval_poly_frob
import Theorems.hex_ba.hex_49.Thm_GlobalTheory_isLocalRing_tensorProduct_of_finite_of_points
import Theorems.hex_6f.hex_be.Thm_GlobalTheory_localFactor_mod_p_nilOver
import Theorems.hex_84.hex_12.Thm_GlobalTheory_nEval_basic
import Theorems.hex_e5.hex_3b.Thm_GlobalTheory_nsmulF_add_sqZero_eq
import Theorems.hex_fe.hex_3a.Thm_GlobalTheory_pSerFrob_of_invariance
import Theorems.hex_d0.hex_5d.Thm_GlobalTheory_signChar_mem_evImg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2
noncomputable section
namespace GlobalTheory.EvClose
theorem pSerFrob {R₀ : Type} [CommRing R₀] (p : ℕ) [Fact p.Prime] {g : ℕ} {B : BX R₀}
    (K : LAlg R₀) (ch : FormalChartAtZero B K g) : PSerFrobStatement p K ch :=
  GlobalTheory.pSerFrob_of_invariance @GlobalTheory.nEval_basic
    (GlobalTheory.nsmulF_add_sqZero_eq @GlobalTheory.nEval_basic (GlobalTheory.chart_fAdd_firstOrder @GlobalTheory.nEval_basic))
    @GlobalTheory.coeff_dvd_of_aeval_add_sq_zero p K ch
theorem wFrob {R₀ : Type} [CommRing R₀] {p : ℕ} [Fact p.Prime] {Tw : ATowerL R₀ p}
    {K : LAlg R₀} (wd : WData Tw K) (g : ℕ) : WFrobStatement wd g :=
  GlobalTheory.WFrob.wFrob wd g
section Leaves
variable {R₀ : Type} [CommRing R₀] {p : ℕ} [Fact p.Prime] {g : ℕ} {B : BX R₀} {Tw : ATowerL R₀ p}
  {Dt : DualTower Tw} [Algebra ℤ_[p] (Tw.O : Type)] {Oe : Type} [CommRing Oe] [Algebra ℤ_[p] Oe]
  {σ : Oe ≃ₐ[ℤ_[p]] Oe} {cp : (Tw.O : Type)}
theorem evLat (D : Dat p g B Tw Dt Oe σ cp) : EvLatStatement D :=
  GlobalTheory.evImg_isLat_subring D
theorem evHopf (D : Dat p g B Tw Dt Oe σ cp) : EvHopfStatement D :=
  GlobalTheory.EvHopf.evHopf_of_tensorLocal GlobalTheory.isLocalRing_tensorProduct_of_finite_of_points D
theorem evAct (D : Dat p g B Tw Dt Oe σ cp) : EvActStatement D :=
  GlobalTheory.EvAct.evImg_act_stable D
theorem evHt (D : Dat p g B Tw Dt Oe σ cp) : EvHtStatement D :=
  GlobalTheory.evHt_of_lam @GlobalTheory.localFactor_mod_p_nilOver D
theorem evBt (D : Dat p g B Tw Dt Oe σ cp) : EvBtStatement D :=
  GlobalTheory.evBt_of_tangent_of_series
    (GlobalTheory.chart_p_smul_lift_eq_bt (GlobalTheory.chart_fAdd_firstOrder @GlobalTheory.nEval_basic))
    (GlobalTheory.fAdd_nsmulF_eq_eval_poly_frob @GlobalTheory.nEval_basic @pSerFrob)
    @GlobalTheory.localFactor_mod_p_nilOver @wFrob D
theorem periodDatum_signCharacters_mem_evalImage (D : Dat p g B Tw Dt Oe σ cp) : EvenTwoEvaluationSign D :=
  GlobalTheory.signChar_mem_evImg D
theorem evCot (D : Dat p g B Tw Dt Oe σ cp) : EvCotStatement D :=
  GlobalTheory.evCot_of_univDer (GlobalTheory.CotUniv.universal_derivation @GlobalTheory.CotPoints.points_eq_tangent) D
def htdOfDat (D : Dat p g B Tw Dt Oe σ cp) (C : Type) [Field C] (v : Valuation C NNReal)
    [Algebra (Tw.O : Type) C] (hdom : IsDomain (Tw.O : Type))
    (hinj : Function.Injective (algebraMap (Tw.O : Type) C)) :
    HodgeTateDatum p g v (Tw.O : Type) Oe σ cp :=
  htd_of D C v hdom hinj (evLat D) (evHopf D) (evAct D) (evHt D) (evBt D) (periodDatum_signCharacters_mem_evalImage D) (evCot D)
end Leaves
end GlobalTheory.EvClose


