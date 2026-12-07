-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgStartOne.degree_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:40.968515+00:00
-- url     : https://prove2.me/submissions/aa0065c9-78ac-4d37-b60b-f62a41ae2b82

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial
import Theorems.hex_2d.hex_58.Thm_GlobalTheory_CompanionTheory_RgStartOne_modExp_zero
import Theorems.hex_a9.hex_16.Thm_GlobalTheory_CompanionTheory_RgStartOne_modExp_two
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_40.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_modExp_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStartOne
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
namespace GlobalTheory.CompanionTheory.RgStartOne
theorem _root_.solution (n j : ℕ) (hj : ∑ i, dims n j i = n) (c0 c2 : ℂ) :
    (-(c0 - (dims n j 0 : ℂ) * (((dims n j 0 : ℂ) - 1) / 2 - (modExp (fun i => Fin (dims n j i)) 0 : ℂ) / 2) +
      (dims n j 0 : ℂ) * ((dims n j 0 : ℂ) - 1) / 2) +
      (c2 - (dims n j 2 : ℂ) * (((dims n j 2 : ℂ) - 1) / 2 - (modExp (fun i => Fin (dims n j i)) 2 : ℂ) / 2) +
      (dims n j 2 : ℂ) * ((dims n j 2 : ℂ) - 1) / 2)) = c2 - c0 - (j : ℂ) * ((n : ℂ) - j) := by
  rw [modExp_zero, modExp_two]
  have h0 : dims n j 0 = j := rfl
  have h2 : dims n j 2 = j := rfl
  have h1 : (dims n j 1 : ℂ) = (n : ℂ) - 2 * j := by
    have : dims n j 0 + dims n j 1 + dims n j 2 = n := by rw [← Fin.sum_univ_three]; exact hj
    rw [h0, h2] at this
    have e : ((j + dims n j 1 + j : ℕ) : ℂ) = n := by rw [this]
    push_cast at e
    linear_combination e
  push_cast
  rw [h0, h2, h1]
  ring
end GlobalTheory.CompanionTheory.RgStartOne
