-- Prove2me | Definitions.hex_5a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimesLargeOfSizesUsed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimesLargeOfSizesUsed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:31:34.947834+00:00
-- url     : https://prove2.me/theorems/5aac4530-2eca-4731-a3e8-e2feb29f6a8c
-- title:
--   Primes Large Of Sizes Used
-- statement:
--   Definitions and structural lemmas for Primes Large Of Sizes Used, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimesLargeOfSizesUsed.lean

import Mathlib
import Definitions.hex_2f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeAutomorphismLcm
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Definitions.hex_a3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLeSuccOfDvdMinkM
import Definitions.hex_dc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntSmulMem
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DGamPrimeToLevel
open Formalism.BasicNotions Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm
def PrimesLarge (D : D7) : Prop :=
  (∀ u, minkRank D + 1 < (D.mem u).A.T) ∧ (∀ a, minkRank D + 1 < D.host.g a) ∧
    minkRank D + 1 < D.host.q ∧ minkRank D + 1 < D.host.d
end GlobalTheory.DGamPrimeToLevel
end


