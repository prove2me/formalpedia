-- Prove2me | Definitions.hex_39.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArPres
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArPres
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:59:27.579817+00:00
-- url     : https://prove2.me/theorems/395ab659-7558-51a2-867b-14f835f4bafb
-- title:
--   Ar Pres
-- statement:
--   Definitions and structural lemmas for Ar Pres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DegreeCountCohomology/ArPres.lean

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_db.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_SumDegF
import Definitions.hex_45.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_DecSplit
import Definitions.hex_25.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_CcAt
import Definitions.hex_22.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArPresAlt
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
section SlopeTestRemainingChoices
variable {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
def plF (s : HidaSetting l L Ω) {q : ℕ} (v : Fin q → Plc (Lp L)) : Vl l L ⊕ s.St ⊕ Option (Fin q) → Plc (Lp L)
  | .inl u => u.1
  | .inr (.inl u) => u.1
  | .inr (.inr none) => s.v0
  | .inr (.inr (some j)) => v j
def vaF (s : HidaSetting l L Ω) {q : ℕ} (B : Fin q → ValuationSubring Ω) :
    Vl l L ⊕ s.St ⊕ Option (Fin q) → ValuationSubring Ω
  | .inl u => s.A u.1
  | .inr (.inl u) => s.A u.1
  | .inr (.inr o) => o.elim (s.A s.v0) B
end SlopeTestRemainingChoices


