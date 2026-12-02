-- Prove2me | Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:26:12.245042+00:00
-- url     : https://prove2.me/theorems/6a39171a-aede-551d-86b4-27b7e5d77dd5
-- title:
--   Comp Of Cech Pt
-- statement:
--   Definitions and structural lemmas for Comp Of Cech Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompOfCechPt.lean

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CompanionTheory.CechPts
open CategoryTheory.Limits
variable {Y X : Scheme.{0}} (f : Y ⟶ X)
def baseOf {k : ℕ} {U : Scheme.{0}} (z : Sx (cech f) k U) : U ⟶ X :=
  (WidePullback.base (fun _ : Fin (k + 1) => yoneda.map f)).app (op U) z
def compOf {k : ℕ} {U : Scheme.{0}} (z : Sx (cech f) k U) (i : Fin (k + 1)) : U ⟶ Y :=
  (WidePullback.π (fun _ : Fin (k + 1) => yoneda.map f) i).app (op U) z
end GlobalTheory.CompanionTheory.CechPts


