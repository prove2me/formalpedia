-- Prove2me | Definitions.hex_14.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUseN
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUseN
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T11:33:23.994859+00:00
-- url     : https://prove2.me/theorems/1481f0ff-e052-5264-86a4-67c0622f318a
-- title:
--   Vanish Ord Of Kato Use N
-- statement:
--   Definitions and structural lemmas for Vanish Ord Of Kato Use N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VanishOrdOfKatoUseN.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_f9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUse
import Definitions.hex_fe.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KatoEulerSystems_KatoNOfKato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
namespace GlobalTheory.Ord2.VanishNarrow
open Polynomial
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
end GlobalTheory.Ord2.VanishNarrow
namespace GlobalTheory.Ord2
end GlobalTheory.Ord2
end


