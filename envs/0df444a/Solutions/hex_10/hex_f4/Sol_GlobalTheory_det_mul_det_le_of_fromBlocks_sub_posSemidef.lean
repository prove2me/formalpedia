-- Prove2me | solution 1 for GlobalTheory.det_mul_det_le_of_fromBlocks_sub_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:54:07.504476+00:00
-- url     : https://prove2.me/submissions/2cd243d4-162f-4532-9440-dc3dbe192cce

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_5d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDetGramAppendLe
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3c.hex_24.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gramSt_det_re_le_of_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {A : Matrix m m ℂ} {X : Matrix m k ℂ} {Y : Matrix k m ℂ}
    {D B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (h : (fromBlocks A X Y (D - B)).PosSemidef) :
    A.det.re * B.det.re ≤ (fromBlocks A X Y D).det.re := by
  have hY : Y = Xᴴ := (isHermitian_fromBlocks_iff.mp h.1).2.1.symm
  subst hY
  have : Invertible A := hA.isUnit.invertible
  have hS : (D - B - Xᴴ * A⁻¹ * X).PosSemidef := (PosDef.fromBlocks₁₁ X (D - B) hA).mp h
  have hdet : (fromBlocks A X Xᴴ D).det = A.det * (D - Xᴴ * A⁻¹ * X).det := by
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hS' : (D - Xᴴ * A⁻¹ * X - B).PosSemidef := by
    rwa [sub_right_comm]
  have hmono := gramSt_det_re_le_of_sub hB hS'
  obtain ⟨hAre, hAim⟩ := Complex.pos_iff.mp hA.det_pos
  rw [hdet, Complex.mul_re, ← hAim, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left hmono hAre.le
end GlobalTheory
