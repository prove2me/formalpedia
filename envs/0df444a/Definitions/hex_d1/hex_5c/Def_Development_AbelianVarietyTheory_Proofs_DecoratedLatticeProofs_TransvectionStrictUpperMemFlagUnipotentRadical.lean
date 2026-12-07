-- Prove2me | Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionStrictUpperMemFlagUnipotentRadical
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionStrictUpperMemFlagUnipotentRadical
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T20:57:25.298552+00:00
-- url     : https://prove2.me/theorems/d15cd5fd-c9f2-59d6-b9f9-6c299dc5be01
-- title:
--   Transvection Strict Upper Mem Flag Unipotent Radical
-- statement:
--   Definitions and structural lemmas for Transvection Strict Upper Mem Flag Unipotent Radical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TransvectionStrictUpperMemFlagUnipotentRadical.lean

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
namespace GlobalTheory.TransvFlag
open GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
end GlobalTheory.TransvFlag


