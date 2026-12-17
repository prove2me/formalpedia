-- Prove2me | solution 2 for GlobalTheory.UPel.HT.unifCls_root
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:32:53.495552+00:00
-- url     : https://prove2.me/submissions/ea9281f1-1065-4ed9-8d61-d0e2699edbf5

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
theorem _root_.solution {n : ℕ} (hn : 0 < n) (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) :
    ∃ v : ℤ, IsCoprime v n ∧ (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (v : ℂ) / n) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hζ' : IsPrimitiveRoot (ζ : ℂ) n := IsPrimitiveRoot.coe_units_iff.mpr hζ
  obtain ⟨i, -, hi, he⟩ := (Complex.isPrimitiveRoot_iff (ζ : ℂ) n hn0).mp hζ'
  refine ⟨-(i:ℤ), ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.neg_gcd, Int.gcd_natCast_natCast]; exact hi
  · rw [← he]; congr 1; push_cast; ring
