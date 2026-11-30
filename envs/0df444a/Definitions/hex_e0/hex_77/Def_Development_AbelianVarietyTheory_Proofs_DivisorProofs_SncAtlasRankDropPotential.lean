-- Prove2me | Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:24.168169+00:00
-- url     : https://prove2.me/theorems/e0778a95-84d0-56e2-8bf5-d715623edea0
-- title:
--   Snc Atlas Rank Drop Potential
-- statement:
--   Definitions and structural lemmas for Snc Atlas Rank Drop Potential, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
namespace GlobalTheory.SNCRankDrop
open Filter Topology
noncomputable def insZero {n : ℕ} (a : Fin (n + 1)) : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Fin.insertNth a 0 z
      map_add' := fun x y => by
        funext b
        refine Fin.succAboveCases a ?_ (fun c => ?_) b <;> simp
      map_smul' := fun t x => by
        funext b
        refine Fin.succAboveCases a ?_ (fun c => ?_) b <;> simp }
end GlobalTheory.SNCRankDrop


