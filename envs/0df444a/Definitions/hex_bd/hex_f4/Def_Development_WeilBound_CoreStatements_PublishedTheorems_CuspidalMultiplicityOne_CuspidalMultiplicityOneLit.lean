-- Prove2me | Definitions.hex_bd.hex_f4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CuspidalMultiplicityOne_CuspidalMultiplicityOneLit
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CuspidalMultiplicityOne_CuspidalMultiplicityOneLit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:54:28.058478+00:00
-- url     : https://prove2.me/theorems/bdf43864-aca0-56c1-ac7a-824cad27aab7
-- title:
--   Cuspidal Multiplicity One Lit
-- statement:
--   Definitions and structural lemmas for Cuspidal Multiplicity One Lit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CuspidalMultiplicityOne/CuspidalMultiplicityOneLit.lean

import Mathlib
import Definitions.hex_46.hex_4f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOneUnitary_14837e2dca937e24
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Lit1
def CuspidalMultiplicityOneLit : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ), 1 ≤ n →
    ∀ π : CuspSub E n, π.IsUnitary → {π' : CuspSub E n | π'.Iso π}.Subsingleton
end PositivityTheory.Lit1
end


