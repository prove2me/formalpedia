-- Prove2me | Definitions.hex_fc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueZeroEqExtZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueZeroEqExtZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T10:39:53.91788+00:00
-- url     : https://prove2.me/theorems/fc65e78e-0a3e-50cc-a094-b5b48d6b7ffe
-- title:
--   Glue Zero Eq Ext Zero
-- statement:
--   Definitions and structural lemmas for Glue Zero Eq Ext Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueZeroEqExtZero.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacBox
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPointsStatement
import Definitions.hex_e9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransformStatement
import Definitions.hex_f3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransformStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo


