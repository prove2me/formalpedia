-- Prove2me | solution 1 for GlobalTheory.NonDomVanish.famU_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:53:23.649136+00:00
-- url     : https://prove2.me/submissions/6ffaffdb-68d1-480e-89aa-65e491af1bb0

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
import Theorems.hex_1c.hex_8c.Thm_GlobalTheory_NonDomVanish_famU_of_ne
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_NonDomVanish_famU_self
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {J : Type} [DecidableEq J] {m : J → ℕ} {S : Type} [CommRing S] (τ₀ τ : J) :
    famU (m := m) τ₀ (1 : Matrix (Fin (m τ₀)) (Fin (m τ₀)) S) τ = 1 := by
  by_cases h : τ = τ₀
  · subst h; simp [famU_self]
  · simp [famU_of_ne _ h]
