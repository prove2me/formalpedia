-- Prove2me | Definitions.hex_00.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairingRankOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairingRankOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T21:14:14.635342+00:00
-- url     : https://prove2.me/theorems/0022699e-ecfe-51f0-a6de-d8a8020b4e0d
-- title:
--   Symplectic Pairing Rank One
-- statement:
--   Definitions and structural lemmas for Symplectic Pairing Rank One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticPairingRankOne.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.IsoSymp
end GlobalTheory.ThK.IsoSymp
end


