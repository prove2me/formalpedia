-- Prove2me | Definitions.hex_4f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothCuspFormMemUnitaryRapidDecayForms
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothCuspFormMemUnitaryRapidDecayForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:05:37.739288+00:00
-- url     : https://prove2.me/theorems/4f6bee36-d21a-5d68-8dd7-aed6a62764b7
-- title:
--   Smooth Cusp Form Mem Unitary Rapid Decay Forms
-- statement:
--   Definitions and structural lemmas for Smooth Cusp Form Mem Unitary Rapid Decay Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothCuspFormMemUnitaryRapidDecayForms.lean

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_56.hex_45.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsQuotHeightMulExpInfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.CuspDeriv
end GlobalTheory.Mem.CuspDeriv
end


