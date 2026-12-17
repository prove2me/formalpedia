-- Prove2me | Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:16:50.827656+00:00
-- url     : https://prove2.me/theorems/46f37b14-1cff-51ca-89ae-bdeff02b2f3c
-- title:
--   Metric Smooth Psh Iff Potential Psh
-- statement:
--   Definitions and structural lemmas for Metric Smooth Psh Iff Potential Psh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open Filter Topology GlobalTheory.ChartGlue
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PotSmoothPsh
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}
section Levi
variable {σ : F →+* ℂ} {m : Var.Met Y σ Δ}
end Levi
section Man
variable {M' : Man Y.dim} (I' : ManIs M' Y) (a' : Fin (M'.n + 1))
end Man
end GlobalTheory.PotSmoothPsh


