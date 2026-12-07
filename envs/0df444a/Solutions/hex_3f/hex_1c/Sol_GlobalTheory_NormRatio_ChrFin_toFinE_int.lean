-- Prove2me | solution 1 for GlobalTheory.NormRatio.ChrFin.toFinE_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:04:50.461775+00:00
-- url     : https://prove2.me/submissions/7c8556b7-1593-4c46-8bdf-d6a044a3ca02

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_bb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCongLevelIntG
import Definitions.hex_ac.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOfFinitePartPowerInverse
import Theorems.hex_5a.hex_f4.Thm_GlobalTheory_NormRatio_ChrFin_toFinE_inc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_91.hex_f2.Thm_GlobalTheory_LFun_mem_int_iff
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
noncomputable section
open GlobalTheory GlobalTheory.NormRatio GlobalTheory.NormRatio.ChrFin
open Formalism.L2.JoinChr
namespace GlobalTheory.NormRatio.ChrFin
theorem _root_.solution (D : D7) {r : Formalism.MainNotions.StandardLatticesGL3.AE D} (hr : r ∈ Formalism.MainNotions.StandardLatticesGL3.OhE D) (P : HeightOneSpectrum (𝓞 D.host.E)) :
    Valued.v (GlobalTheory.BotFormula.toFinE D r P) ≤ 1 := by
  let S : Subring (Formalism.MainNotions.StandardLatticesGL3.AE D) := (Formalism.UG.intAd D.host.E).comap (GlobalTheory.BotFormula.toFinE D).toRingHom
  have hS : Formalism.MainNotions.StandardLatticesGL3.OhE D ≤ S := by
    refine Subring.closure_le.2 ?_
    rintro z (⟨⟨x, hx⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩)
    · obtain ⟨x', rfl⟩ := hx
      intro Q
      change GlobalTheory.BotFormula.toFinE D (Formalism.MainNotions.StandardLatticesGL3.inc D _) Q ∈ _
      rw [toFinE_inc, HeightOneSpectrum.mem_adicCompletionIntegers]
      change Valued.v ((algebraMap D.host.E (Q.adicCompletion D.host.E)) _) ≤ 1
      exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' Q _).trans_le (Q.valuation_le_one x')
    · intro Q
      have h := (GlobalTheory.LFun.mem_int_iff (F := ℚ) (E := D.host.E) (y ⊗ₜ[ℚ] ((1 : 𝓞 D.host.E) : D.host.E))).1
        (AddSubgroup.subset_closure ⟨y, fun v => hy v, 1, rfl⟩) Q
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      exact h
  exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (hS hr P)
end GlobalTheory.NormRatio.ChrFin
