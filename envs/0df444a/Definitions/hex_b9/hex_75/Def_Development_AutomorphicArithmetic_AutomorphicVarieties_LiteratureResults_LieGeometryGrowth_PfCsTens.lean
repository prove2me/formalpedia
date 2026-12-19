-- Prove2me | Definitions.hex_b9.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PfCsTens
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PfCsTens
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:57:35.793314+00:00
-- url     : https://prove2.me/theorems/b9752f1d-f4f0-58b8-b241-5a0232f4b1a2
-- title:
--   Pf Cs Tens
-- statement:
--   Definitions and structural lemmas for Pf Cs Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PfCsTens.lean

import Definitions.hex_64.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairDefs
import Definitions.hex_62.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PfCsLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC
open UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open scoped TensorProduct
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (E a) in

def csSub : Submodule ℂ (Sm E a) where
  carrier := {φ | Pf.Cs φ.1}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro φ ψ ⟨R, hR⟩ ⟨S, hS⟩
    refine ⟨max R S, fun g hg => ?_⟩
    have h1 := hR g (lt_of_le_of_lt (le_max_left _ _) hg)
    have h2 := hS g (lt_of_le_of_lt (le_max_right _ _) hg)
    show φ.1 g + ψ.1 g = 0
    rw [h1, h2, add_zero]
  smul_mem' := by
    rintro c φ ⟨R, hR⟩
    refine ⟨R, fun g hg => ?_⟩
    show c • φ.1 g = 0
    rw [hR g hg, smul_zero]
end


