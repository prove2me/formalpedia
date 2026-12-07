-- Prove2me | Definitions.hex_d8.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsBlockPoint
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsBlockPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:58:31.417583+00:00
-- url     : https://prove2.me/theorems/d8af3cab-57c7-5eab-b389-8485ac5542ad
-- title:
--   Is Block Point
-- statement:
--   Definitions and structural lemmas for Is Block Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsBlockPoint.lean

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_a0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMajorantFrameCompactSubgroupLeStatement
import Definitions.hex_eb.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsConjMemMajCptFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
namespace GlobalTheory.CompanionTheory.GoodPos
end GlobalTheory.CompanionTheory.GoodPos


