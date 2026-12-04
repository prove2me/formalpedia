-- Prove2me | Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelf
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:59:54.207161+00:00
-- url     : https://prove2.me/theorems/059fc3be-2207-511c-a081-a55e385f1e66
-- title:
--   Cuspidal Twist Ramified Char Ne Self
-- statement:
--   Definitions and structural lemmas for Cuspidal Twist Ramified Char Ne Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalTwistRamifiedCharNeSelf.lean

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_ff.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationDivZpowOrd
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
namespace GlobalTheory.TwistRamified
section Gen
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} (hρ : GlobalTheory.PRep.IsSmooth ρ) {H : Subgroup G} (hH : IsCompact (H : Set G))
end Gen
section Cusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end Cusp
end GlobalTheory.TwistRamified
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
namespace GlobalTheory.TwistRamified
section Local
variable {E : Type} [Field E] [NumberField E]
end Local
end GlobalTheory.TwistRamified
namespace GlobalTheory.TwistRamified
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.TwistRamified


