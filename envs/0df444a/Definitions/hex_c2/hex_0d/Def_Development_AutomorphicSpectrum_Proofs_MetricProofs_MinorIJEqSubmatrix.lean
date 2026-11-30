-- Prove2me | Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:49:58.177472+00:00
-- url     : https://prove2.me/theorems/c20dd3a6-d63c-592c-bc3c-00a3013ba4e8
-- title:
--   Minor IJEq Submatrix
-- statement:
--   Definitions and structural lemmas for Minor IJEq Submatrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}
def schurPlane (H : Matrix (Fin N) (Fin N) ℂ) (C : Finset (Fin N)) (ca cb : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  H.submatrix ![ca, cb] ![ca, cb] -
    H.submatrix ![ca, cb] (C.orderEmbOfFin rfl) * (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl))⁻¹ *
      H.submatrix (C.orderEmbOfFin rfl) ![ca, cb]
def selCol (r : Fin 2) : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun x _ => if x = r then 1 else 0
def lineCol (t : ℂ) : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun x _ => ![1, t] x
end GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
namespace GlobalTheory.CompanionTheory.Ar.PB
end GlobalTheory.CompanionTheory.Ar.PB


