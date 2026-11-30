-- Prove2me | solution 1 for GlobalTheory.LocalInv.temperedSizes_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:57:08.190472+00:00
-- url     : https://prove2.me/submissions/bbe32cde-ef60-4a44-80eb-a38de50f0164

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
import Theorems.hex_7a.hex_98.Thm_GlobalTheory_LocalInv_norm_le_of_isPurePair
import Theorems.hex_54.hex_8e.Thm_GlobalTheory_LocalInv_one_lt_normV
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_27.hex_16.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk



set_option autoImplicit false
noncomputable section
open Module Polynomial
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.LocalInv
namespace GlobalTheory.LocalInv
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂)
    (A : NAut N) (T : GlobalTheory.RowTie.WDTie N A), GlobalTheory.LocalInv.TemperedSizes N A T.eig := by
  intro R H what₂ N A T w σ hσ a ha α hα
  have hm := mem_Weil_of_isFrob (N.plOm.2 w) hσ
  rw [← T.dim w a]
  rw [T.tempered w a] at ha
  change α ∈ ((T.e w a).inePol σ).roots at hα
  generalize T.e w a = x at ha hα ⊢
  induction x using WD.ind with
  | hP n b =>
    rw [WD.inePol_of_mem _ hm, WD.charPol_mk] at hα
    rw [WD.tempered_mk] at ha
    rw [WD.lpDim_mk]
    have hroot : IsRoot (b.ρ ⟨σ, hm⟩).charpoly α :=
      (mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hα
    have hev : Module.End.HasEigenvalue (b.ρ ⟨σ, hm⟩) α :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hroot
    have hq : (1 : ℝ) < ((normV w : ℕ) : ℝ) := by exact_mod_cast one_lt_normV w
    exact norm_le_of_isPurePair hq b.nilpotent (ha ⟨σ, hm⟩ (deg_eq_one_iff.mpr hσ)) hev
end GlobalTheory.LocalInv
