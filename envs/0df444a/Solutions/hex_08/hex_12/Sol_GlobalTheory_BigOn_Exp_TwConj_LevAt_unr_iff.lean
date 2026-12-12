-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.TwConj.LevAt.unr_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:15:23.834703+00:00
-- url     : https://prove2.me/submissions/64c2cf6f-f46c-4362-b1a4-6e085a1fde92

import Mathlib
import Definitions.hex_e1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTuplesOfLaws
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowWeightStatement
import Definitions.hex_a2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistCharacterOfArtin
import Definitions.hex_68.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharPowPrimeOrderEmbeddingsDifferByCoprimePower
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjIdealEqCP
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_BigOn_Exp_TwConj_LevAt_loc_pow
import Theorems.hex_51.hex_67.Thm_GlobalTheory_BigOn_Exp_TwConj_LevAt_not_unr
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_45.hex_f4.Thm_GlobalTheory_Mem_PsiExist_loc_pow
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc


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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist Formalism.IndefR.Lev
open GlobalTheory.BigOn.Exp.TwConj GlobalTheory.IdemSupport
open Formalism.L2.Host (HChar IsDelta IsPsi)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TwConj GlobalTheory.BigOn.Exp.TwConj.LevAt
variable {D : D7}
variable {q l : ℕ} {δ ψ : HChar D.host.E} {Q : Finset (Pl D.host.E)}
namespace GlobalTheory.BigOn.Exp.TwConj.LevAt
theorem _root_.solution (hδ : IsDelta q δ) (hψ : IsPsi l Q ψ) (hl : l.Prime) {a : ℕ} (ha : a.Coprime l) (v : Pl D.host.E) :
    (δ * ψ ^ a).UnrAt v ↔ (δ * ψ).UnrAt v := by
  by_cases hv : (q : 𝓞 D.host.E) ∈ v.asIdeal
  · have h := not_unr hδ hψ hl 1 hv
    rw [pow_one] at h
    exact iff_of_false (not_unr hδ hψ hl a hv) h
  · obtain ⟨n, hn⟩ := hψ.ord
    refine forall₂_congr fun x hx => ?_
    have h3 : ψ.loc v x ^ (l ^ n) = 1 := by
      rw [← loc_pow, show ψ ^ (l ^ n) = 1 from hn]
      rfl
    rw [Formalism.L2.Host.HChar.loc_mul, Formalism.L2.Host.HChar.loc_mul, hδ.unr v hv x hx, one_mul, one_mul, loc_pow]
    refine ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
    have := pow_gcd_eq_one.2 ⟨h, h3⟩
    rwa [Nat.Coprime.gcd_eq_one (ha.pow_right n), pow_one] at this
end GlobalTheory.BigOn.Exp.TwConj.LevAt
