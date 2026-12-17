-- Prove2me | Definitions.hex_e9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormPotentialSumSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormPotentialSumSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:07:22.577504+00:00
-- url     : https://prove2.me/theorems/e96e6629-f51a-5127-b6fc-2aca8d251751
-- title:
--   Levi Form Potential Sum Smooth
-- statement:
--   Definitions and structural lemmas for Levi Form Potential Sum Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonic
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.CxPts
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LeviRelation
section Values
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ}
end Values
section Norms
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {σ : F →+* ℂ} {C : CxSt F}
end Norms
end GlobalTheory.LeviRelation
namespace GlobalTheory.LeviRelation
section Local
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e} (I : ManIs M Y)
  (a : Fin (M.n + 1)) {ι : Type} [Fintype ι] (Δ : ι → Y.Dv) (m : ∀ i, (cxSt F).Met Y (I.ε a) (Δ i))
  (k : ι → ℤ)
def relFun (p : M.X a) : ℝ :=
  ∑ i, (k i : ℝ) * (-lnN (m i) (genAt (Δ i) (under (I.pt a p))) (I.pt a p)) +
    Real.log ‖ratVal (∏ i, (genAt (Δ i) (under (I.pt a p)) : Y.Fn) ^ k i) (I.pt a p)‖
end Local
end GlobalTheory.LeviRelation
namespace GlobalTheory.LeviRelation
end GlobalTheory.LeviRelation


