-- Prove2me | Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:55:43.272342+00:00
-- url     : https://prove2.me/theorems/67492dc3-6026-42c8-9e3b-dfa4834bad57
-- title:
--   PSection Count Drop Filt
-- statement:
--   Definitions and structural lemmas for PSection Count Drop Filt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean

import Mathlib
import Definitions.hex_82.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltSt
import Definitions.hex_7e.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltKernelSt
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_32.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSubvarDrop
import Definitions.hex_ff.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotGraded
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
namespace SectionCount.Drop.Filt
section Ideals
variable {S : Type u} [CommRing S] {N : ℕ}
end Ideals
section Charts
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Charts
section FieldCharts
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end FieldCharts
end SectionCount.Drop.Filt
end


