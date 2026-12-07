-- Prove2me | Definitions.hex_9b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainProductHaarLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainProductHaarLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:48:07.947412+00:00
-- url     : https://prove2.me/theorems/9bc124a3-92e8-5a82-aff8-2b566b1c4cd9
-- title:
--   Fundamental Domain Product Haar Lattice
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Product Haar Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainProductHaarLattice.lean

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
namespace GlobalTheory.DblBox
end GlobalTheory.DblBox


