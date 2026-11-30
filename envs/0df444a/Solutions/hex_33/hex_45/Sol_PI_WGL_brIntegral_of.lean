-- Prove2me | solution 1 for PI.WGL.brIntegral_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:25:28.159132+00:00
-- url     : https://prove2.me/submissions/b69b22bf-66bb-4f14-bc9e-f2ec715bf32f

import Definitions.hex_61.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ZScalarVanish
import Definitions.hex_01.hex_dd.Def_Formalism_PeriodIntegrals_HwIrred
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6c.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionBrInt
import Theorems.hex_94.hex_72.Thm_PI_WGL_BrInt_brFockF_map
import Theorems.hex_53.hex_22.Thm_PI_WGL_BrInt_rat_of_pairings
import Theorems.hex_7c.hex_75.Thm_PI_WGL_BrInt_natW_anti
import Theorems.hex_8d.hex_98.Thm_PI_WGL_BrInt_map_bidet_int
import Theorems.hex_d4.hex_3b.Thm_PI_WGL_BrInt_mapZC
import Theorems.hex_ee.hex_5b.Thm_PI_WGL_BrInt_extremal_map
import Theorems.hex_75.hex_c0.Thm_PI_WGL_BrInt_normFock_map
import Theorems.hex_e0.hex_ad.Thm_PI_WGL_BrInt_normFockQ_symm
import Theorems.hex_0a.hex_85.Thm_PI_WGL_BrInt_normFock_swap
import Theorems.hex_26.hex_d0.Thm_PI_WGL_BrInt_fockF_ext_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.WGL
open Formalism.BasicNotions MvPolynomial
open BrInt Formalism.REAL Formalism.GradedWeylDivisibility
namespace PI.WGL
theorem _root_.solution (h2 : Formalism.BasicNotions.FactDelDualNabla) (h3 : PI.HwIrred) : BrIntegral := by
  intro n N h lam sg hI io br hI1 hI2 hB2 hT f hf
  have hfN : f ∈ nablaSq ℤ N lam := weylLeDual ℤ N N le_rfl lam.natW (natW_anti lam) hf
  have hFd : map (Int.castRingHom ℂ) f ∈ delSq ℂ N lam := by
    rw [← (h3 N lam).1]
    exact dualWeylMap ℤ ℂ (Int.castRingHom ℂ) N N lam.natW f hfN
  have hG : br (map (Int.castRingHom ℂ) f) ∈ nablaSq ℂ n sg := by
    rw [(h3 n sg).1]
    exact hB2 _ hFd
  have hfQ : map (Int.castRingHom ℚ) f ∈ nablaSq ℚ N lam :=
    dualWeylMap ℤ ℚ (Int.castRingHom ℚ) N N lam.natW f hfN
  have hpair : ∀ s ∈ nablaSq ℤ n sg, ∃ z : ℤ,
      normFock sg (map (Int.castRingHom ℂ) s) (br (map (Int.castRingHom ℂ) f)) = (z : ℂ) := by
    intro s hs
    have hsC : map (Int.castRingHom ℂ) s ∈ nablaSq ℂ n sg :=
      dualWeylMap ℤ ℂ (Int.castRingHom ℂ) n n sg.natW s hs
    obtain ⟨fI, hfI, hio⟩ := hI1 s hs
    obtain ⟨z, hz⟩ := (h2 N lam _ hfQ).mpr ⟨f, hf, rfl⟩ fI hfI
    refine ⟨z, ?_⟩
    rw [← hT _ hsC _ hFd, hio, mapZC fI, mapZC f, normFock_map, normFockQ_symm, hz]
    push_cast
    rfl
  have : Fintype (ssIdx n n sg.natW) := (sSIdxFinite n n sg.natW).fintype
  obtain ⟨b, hWB, hb⟩ := sSBasis ℂ n n sg.natW
  have hb' : ∀ m : ssIdx n n sg.natW, ∃ p : MvPolynomial (Fin n × Fin n) ℤ,
      p ∈ nablaSq ℤ n sg ∧ map (Int.castRingHom ℂ) p = b m := by
    intro m
    obtain ⟨K, sz, hsz, I, hsh, -, hbm⟩ := (hb m).2.2
    refine ⟨bideterminant ℤ sz hsz I, ?_, ?_⟩
    · have := bidetMem ℤ n n K sz hsz I
      rw [hsh] at this
      exact this
    · rw [hbm, map_bidet_int]
  choose p hp hpb using hb'
  have hbeq : (fun m => map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) (p m))) = b := by
    funext m
    rw [← mapZC, hpb]
  have hspan : br (map (Int.castRingHom ℂ) f) ∈
      Submodule.span ℂ (Set.range fun m => map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) (p m))) := by
    rw [hbeq, hWB.2.1]
    exact hG
  have hq : ∀ m, ∃ q : ℚ, fockF (map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) (p m)))
      (br (map (Int.castRingHom ℂ) f)) = (q : ℂ) := by
    intro m
    obtain ⟨z, hz⟩ := hpair (p m) (hp m)
    refine ⟨z * fockQ (extremal ℚ n sg) (extremal ℚ n sg), ?_⟩
    unfold normFock at hz
    rw [div_eq_iff (fockF_ext_ne sg), mapZC] at hz
    rw [hz, extremal_map, brFockF_map]
    push_cast
    rfl
  obtain ⟨G0, hG0s, hG0⟩ := rat_of_pairings _ _ hspan hq
  have hG0N : G0 ∈ nablaSq ℚ n sg := by
    refine (Submodule.span_le.mpr ?_) hG0s
    rintro _ ⟨m, rfl⟩
    exact dualWeylMap ℤ ℚ (Int.castRingHom ℚ) n n sg.natW (p m) (hp m)
  obtain ⟨f0, hf0, hf0eq⟩ := (h2 n sg G0 hG0N).mp (by
    intro g hg
    obtain ⟨z, hz⟩ := hpair g hg
    refine ⟨z, ?_⟩
    apply (Rat.cast_injective (α := ℂ))
    rw [← normFock_map, ← hG0, ← mapZC, normFock_swap, hz]
    simp)
  refine ⟨f0, hf0, ?_⟩
  rw [hG0, ← hf0eq, ← mapZC]
end PI.WGL
