-- Prove2me | Definitions.hex_6f.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CardQuotientPowSubmoduleGrowsFinrank
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CardQuotientPowSubmoduleGrowsFinrank
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:51:36.215828+00:00
-- url     : https://prove2.me/theorems/6f833e27-c4e7-52d1-8e2d-e0faa409f18e
-- title:
--   Card Quotient Pow Submodule Grows Finrank
-- statement:
--   Definitions and structural lemmas for Card Quotient Pow Submodule Grows Finrank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CardQuotientPowSubmoduleGrowsFinrank.lean

import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs
import Definitions.hex_a6.hex_42.Def_ReciprocityTheory_GroupCohomology_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
noncomputable def redMap {l : ℕ} [Fact l.Prime] {X Y : Type} [AddCommGroup X] [Module ℤ_[l] X] [AddCommGroup Y]
    [Module ℤ_[l] Y] (f : X →ₗ[ℤ_[l]] Y) (m : ℕ) : (X ⧸ lSub l X m) →ₗ[ℤ_[l]] (Y ⧸ lSub l Y m) :=
  Submodule.mapQ _ _ f fun x hx => by
    obtain ⟨y, rfl⟩ := mem_lSub.1 hx
    exact mem_lSub.2 ⟨f y, (map_smul _ _ _).symm⟩


