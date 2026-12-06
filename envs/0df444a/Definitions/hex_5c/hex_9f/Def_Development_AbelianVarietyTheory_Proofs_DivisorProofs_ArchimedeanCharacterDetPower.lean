-- Prove2me | Definitions.hex_5c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCharacterDetPower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCharacterDetPower
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:50:25.877854+00:00
-- url     : https://prove2.me/theorems/5c9fe46d-ea40-5ba0-b899-e9b4b85ab000
-- title:
--   Archimedean Character Det Power
-- statement:
--   Definitions and structural lemmas for Archimedean Character Det Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanCharacterDetPower.lean

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolRead
end GlobalTheory.HolRead


