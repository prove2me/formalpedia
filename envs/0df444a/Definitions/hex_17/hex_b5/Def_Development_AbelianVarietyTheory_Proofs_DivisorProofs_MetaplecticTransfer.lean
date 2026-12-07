-- Prove2me | Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticTransfer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:55:30.452676+00:00
-- url     : https://prove2.me/theorems/17b51d96-80b3-5e4d-8c11-2efec441c781
-- title:
--   Metaplectic Transfer
-- statement:
--   Definitions and structural lemmas for Metaplectic Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetaplecticTransfer.lean

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_42.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSymplecticSplitting
import Definitions.hex_34.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPairingCoordinatesSchrodingerFollandStatement
import Definitions.hex_ac.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticGroupMatrixOfPreservesPhaseSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix
noncomputable section
namespace GlobalTheory.ArchUniq
open GlobalTheory.RealWeil
end GlobalTheory.ArchUniq
open scoped SchwartzMap Matrix TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchUniq
namespace GlobalTheory.ArchUniq
end GlobalTheory.ArchUniq


