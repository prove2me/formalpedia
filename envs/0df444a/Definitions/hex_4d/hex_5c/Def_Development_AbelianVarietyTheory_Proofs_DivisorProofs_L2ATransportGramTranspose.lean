-- Prove2me | Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ATransportGramTranspose
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ATransportGramTranspose
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:59.056227+00:00
-- url     : https://prove2.me/theorems/4d5ce722-6d80-526a-b11d-9e364df1fa20
-- title:
--   L2 ATransport Gram Transpose
-- statement:
--   Definitions and structural lemmas for L2 ATransport Gram Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2ATransportGramTranspose.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_f2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumIsUnitaryAdelicSchwartzStatement
import Definitions.hex_98.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairPartnerInverseTransposeStatement
import Definitions.hex_86.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationL2Isometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
namespace GlobalTheory.WeilL2Transport
end GlobalTheory.WeilL2Transport
end


