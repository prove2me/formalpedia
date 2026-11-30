-- Prove2me | Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:56:26.918349+00:00
-- url     : https://prove2.me/theorems/ab06422b-4b19-5e36-9361-579f8ce4adb2
-- title:
--   Is Csd Of Char Of Res
-- statement:
--   Definitions and structural lemmas for Is Csd Of Char Of Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCsdOfCharOfRes.lean

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.Mem.Chr
open GlobalTheory.FrobDense
namespace GlobalTheory.CuspRep.NormTriv
section General
variable {L : Type} [Field L] [NumberField L]
abbrev cU (c : L ≃+* L) : Lˣ →* Lˣ := Units.map c.toMonoidHom
def normFin (c : L ≃+* L) (χ : HChar L) : Ideles L →* ℂˣ :=
  (χ.1.comp (finId L)).comp ((MonoidHom.id _ * Units.map (conjFin c).toMonoidHom).comp (Units.map (pFin L).toMonoidHom))
end General
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation "𝐅" => maximalRealSubfield L
local notation "𝐜" => AlgEquiv.toRingEquiv (IsCMField.complexConj L)
end GlobalTheory.CuspRep.NormTriv


