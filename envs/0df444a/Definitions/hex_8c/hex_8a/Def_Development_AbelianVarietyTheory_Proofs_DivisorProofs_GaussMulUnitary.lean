-- Prove2me | Definitions.hex_8c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussMulUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussMulUnitary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T00:13:58.800991+00:00
-- url     : https://prove2.me/theorems/8c8a9c6f-8ac7-5f9f-9762-afbed3e4630d
-- title:
--   Gauss Mul Unitary
-- statement:
--   Definitions and structural lemmas for Gauss Mul Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussMulUnitary.lean

import Mathlib
import Definitions.hex_97.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacOfMemFockA
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacKInf.LeviFix
variable {D : D7}
end GlobalTheory.VacKInf.LeviFix
namespace GlobalTheory.VacKInf
end GlobalTheory.VacKInf
end


