-- Prove2me | Definitions.hex_06.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SrcOfRepIso
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SrcOfRepIso
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T09:58:09.587184+00:00
-- url     : https://prove2.me/theorems/06c43903-83f2-576b-876b-f7c530a53c75
-- title:
--   Src Of Rep Iso
-- statement:
--   Definitions and structural lemmas for Src Of Rep Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SrcOfRepIso.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
namespace GlobalTheory.Ord2.SrcConj
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
end GlobalTheory.Ord2.SrcConj
end


