-- Prove2me | Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:05:28.540053+00:00
-- url     : https://prove2.me/theorems/e3a9aeb5-014b-5e42-b500-6daf9c0535b5
-- title:
--   Subsingleton Rank Zero
-- statement:
--   Definitions and structural lemmas for Subsingleton Rank Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SubsingletonRankZero.lean

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr.CharModel
namespace GlobalTheory.CuspRep.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (E) in
omit [IsTotallyComplex E] in

def absC (s : ℂ) : HChar E := ⟨absHom E s, (absChar E s).2⟩
section CM
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end CM
end GlobalTheory.CuspRep.Model


