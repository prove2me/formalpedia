-- Prove2me | Definitions.hex_36.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeckeCharacterFinitePart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeckeCharacterFinitePart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:38.864295+00:00
-- url     : https://prove2.me/theorems/361df7cb-c2ea-5d2d-b2cd-88253f80370d
-- title:
--   Continuous Hecke Character Finite Part
-- statement:
--   Definitions and structural lemmas for Continuous Hecke Character Finite Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousHeckeCharacterFinitePart.lean

import Mathlib
import Definitions.hex_c6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPhaseAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormExact
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HeckeUChar
open IsDedekindDomain Topology
end GlobalTheory.HeckeUChar


