-- Prove2me | Definitions.hex_4b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualFiniteIdelicIffLocal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualFiniteIdelicIffLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:07:46.821615+00:00
-- url     : https://prove2.me/theorems/4bd140cc-6284-5d63-a4dc-af39bad5a11c
-- title:
--   Hecke Char Conj Self Dual Finite Idelic Iff Local
-- statement:
--   Definitions and structural lemmas for Hecke Char Conj Self Dual Finite Idelic Iff Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharConjSelfDualFiniteIdelicIffLocal.lean

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.FrobDense GlobalTheory.CuspRep.NormTriv
namespace GlobalTheory.CuspRep.CsdFin
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation "𝐜" => AlgEquiv.toRingEquiv (IsCMField.complexConj L)
end GlobalTheory.CuspRep.CsdFin


