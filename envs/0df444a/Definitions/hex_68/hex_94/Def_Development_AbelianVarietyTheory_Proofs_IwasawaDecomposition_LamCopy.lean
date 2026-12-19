-- Prove2me | Definitions.hex_68.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamCopy
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamCopy
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T12:55:35.212587+00:00
-- url     : https://prove2.me/theorems/6894e666-bafd-588b-b563-209f23a39bbf
-- title:
--   Lam Copy
-- statement:
--   Definitions and structural lemmas for Lam Copy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LamCopy.lean

import Mathlib
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.HeightCounting GlobalTheory.TwInputs.Move GlobalTheory.HeightCounting.SideCopy
open Formalism.L2.DIV Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.HeightCounting.SideCopy.LamCopy
open GlobalTheory.Mem.R3.Tr
end GlobalTheory.HeightCounting.SideCopy.LamCopy


