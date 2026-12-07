-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.stdPos_sig
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:51:18.99896+00:00
-- url     : https://prove2.me/submissions/189a6e0d-5eaf-492c-b3d9-5548a6275653

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (D : D7) (n : ℕ) (τ : D.host.E →+* ℂ) : (stdPos D n).sig τ = (n, 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
