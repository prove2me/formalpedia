-- Prove2me | Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KumValSubMem
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_KumValSubMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T19:00:02.41098+00:00
-- url     : https://prove2.me/theorems/f25f4a18-cbe5-5d22-89d6-3e4021ea326f
-- title:
--   Kum Val Sub Mem
-- statement:
--   Definitions and structural lemmas for Kum Val Sub Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KumValSubMem.lean

import Mathlib
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_48.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HtCoLOfEq
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Definitions.hex_96.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RecipConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
noncomputable section
namespace GlobalTheory.LambdaValuationPowers.LocGlue
open GlobalTheory.LambdaValuationPowers.HTCoUniq ReciprocityTheory.Neutral.Cmp
end GlobalTheory.LambdaValuationPowers.LocGlue


