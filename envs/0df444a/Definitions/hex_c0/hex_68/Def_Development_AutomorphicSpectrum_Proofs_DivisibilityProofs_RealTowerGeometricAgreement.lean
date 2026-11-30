-- Prove2me | Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:34:41.12014+00:00
-- url     : https://prove2.me/theorems/c068b323-09fa-559a-a591-ebbed17f1f1b
-- title:
--   Real Tower Geometric Agreement
-- statement:
--   Definitions and structural lemmas for Real Tower Geometric Agreement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerGeometricAgreement.lean

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
namespace RealGeo
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
def lineCoef : Option (Ψ × Fin N) → Option (Ψ × Fin N) → ℤ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some r, some p => Cmp.rootCoef r p
end RealGeo
end GlobalTheory.CompanionTheory.Ar.Top


