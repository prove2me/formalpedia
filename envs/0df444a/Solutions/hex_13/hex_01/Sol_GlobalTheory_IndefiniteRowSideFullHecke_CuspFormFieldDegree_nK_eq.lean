-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.nK_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:17.590241+00:00
-- url     : https://prove2.me/submissions/9fe84c34-1b6d-4e30-acac-f3bb6825ea30

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open scoped TensorProduct ComplexOrder
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
theorem _root_.solution (D : D7) : nK D = Module.finrank ℤ (OO D) := (RingOfIntegers.rank (KK D)).symm
end GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
