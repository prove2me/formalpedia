-- Prove2me | solution 1 for GlobalTheory.CoverSec.ruleUp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:44:17.767128+00:00
-- url     : https://prove2.me/submissions/86359f27-6f35-4096-898c-f28a1772dffd

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetIntegralOfDefinite
import Definitions.hex_24.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtRedPf
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Theorems.hex_bc.hex_09.Thm_GlobalTheory_CoverSec_exists_frOver_below
import Theorems.hex_35.hex_ca.Thm_GlobalTheory_CoverSec_frBor_down
import Theorems.hex_cf.hex_64.Thm_GlobalTheory_CoverSec_ruleUp_eq
import Theorems.hex_6f.hex_ba.Thm_GlobalTheory_CoverSec_wtRed
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_FrameLift_frOver_map
import Theorems.hex_ee.hex_8d.Thm_GlobalTheory_TransferCompare_allTest_framed
import Theorems.hex_73.hex_80.Thm_GlobalTheory_TransferCompare_evalWD_framed
import Theorems.hex_8e.hex_04.Thm_GlobalTheory_TransferCompare_frBC_framed
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_b7.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_evNat_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory GlobalTheory.CoverSec
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.CoverSec
theorem _root_.solution (d : DeltaDat Xo c n) (hO : AllOver d) {a : (E →+* ℂ) × ℕ → ℕ} {m : ℕ} {f : Rul Xo c}
    (hf : f ∈ sec Xo c a m) : ruleUp d f ∈ sec d.Xo₂ d.c₂ a m := by
  refine ⟨fun p q φ y₂ z₂ hz₂ => ?_, fun p t y₂ y₂' hb => ?_⟩
  · letI := algBelow d p.R
    letI := algBelow d q.R
    haveI : IsReduced p.R := (Ideal.isRadical_iff_quotient_reduced p.I).1 p.rad
    let φ' : p.R →ₐ[c.F] q.R := { φ.toRingHom with commutes' := fun t => φ.commutes _ }
    obtain ⟨y, hy⟩ := exists_frOver_below d (fun _ => rfl) y₂ (hO p.R (fun _ => rfl) y₂)
    obtain ⟨z, hz⟩ := GlobalTheory.TransferCompare.frBC_framed Xo c _ _ φ' y
    have ho : FrOver d z₂ z := GlobalTheory.FrameLift.frOver_map d (ψ := φ') (ψ₂ := φ) rfl hy hz hz₂
    rw [ruleUp_eq d f p y₂ y hy, ruleUp_eq d f q z₂ z ho]
    exact ReciprocityTheory.ChartRestriction.G.PullbackSections.evNat_of Xo c (GlobalTheory.TransferCompare.evalWD_framed Xo c)
      (GlobalTheory.TransferCompare.allTest_framed Xo c) f hf.1 p.R q.R φ' y z hz
  · letI := algBelow d p.R
    haveI : IsReduced p.R := (Ideal.isRadical_iff_quotient_reduced p.I).1 p.rad
    obtain ⟨y, hy⟩ := exists_frOver_below d (fun _ => rfl) y₂ (hO p.R (fun _ => rfl) y₂)
    obtain ⟨y', hy'⟩ := exists_frOver_below d (fun _ => rfl) y₂' (hO p.R (fun _ => rfl) y₂')
    rw [ruleUp_eq d f p y₂ y hy, ruleUp_eq d f p y₂' y' hy']
    exact wtRed Xo c a m f hf p.R t y y' (frBor_down d GlobalTheory.abelianSchemeLaws_all.1.globalFns hy hy' hb)
end GlobalTheory.CoverSec
