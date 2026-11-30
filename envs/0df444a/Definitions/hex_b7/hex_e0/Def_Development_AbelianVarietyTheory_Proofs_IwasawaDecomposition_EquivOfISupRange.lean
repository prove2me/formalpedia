-- Prove2me | Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:57:49.774887+00:00
-- url     : https://prove2.me/theorems/b7e06cf2-9bff-549f-8aa7-396aa064b40e
-- title:
--   Equiv Of ISup Range
-- statement:
--   Definitions and structural lemmas for Equiv Of ISup Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EquivOfISupRange.lean

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Matrix
namespace GlobalTheory.CuspRep.LocUniq
section Rep
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
def isoPart (σ : Representation ℂ G W) (ρ : Representation ℂ G V) : Submodule ℂ V :=
  ⨆ f : σ.IntertwiningMap ρ, LinearMap.range f.toLinearMap
end Rep
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
end GlobalTheory.CuspRep.LocUniq


