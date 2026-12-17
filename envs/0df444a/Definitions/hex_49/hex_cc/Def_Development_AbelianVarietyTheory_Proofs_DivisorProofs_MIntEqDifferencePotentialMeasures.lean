-- Prove2me | Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasures
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasures
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:37:11.499145+00:00
-- url     : https://prove2.me/theorems/49ccb8a6-c98a-58a6-ac84-fc2519c25e82
-- title:
--   MInt Eq Difference Potential Measures
-- statement:
--   Definitions and structural lemmas for MInt Eq Difference Potential Measures, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqDifferencePotentialMeasures.lean

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedChartHolomorphicCompatStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace GlobalTheory.Mean4O.CoverInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e}
variable (I : ManIs M Y) {a : Fin (M.n + 1)} {P : LocPot (M.X a)} {j : Fin (M.A a).n}
  {c : AlgChart Y.str (I.ε a) e}
variable [SecondCountableTopology (M.X a)]
end GlobalTheory.Mean4O.CoverInt


