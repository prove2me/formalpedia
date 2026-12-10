-- Prove2me | Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T11:04:02.764719+00:00
-- url     : https://prove2.me/theorems/ed3da76f-1e1e-5662-8948-12eed7c300d8
-- title:
--   Verschiebung Frobenius Kernel Range
-- statement:
--   Definitions and structural lemmas for Verschiebung Frobenius Kernel Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerschiebungFrobeniusKernelRange.lean

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct IsLocalRing
namespace GlobalTheory
namespace PDiv
end PDiv
namespace PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable (h : (p : R) = 0) (G : PDivGroup p R)
section Residue
variable [IsDomain R] [IsDiscreteValuationRing R] (h' : (p : ResidueField R) = 0)
  (bN : Function.Bijective (liftSemi (G.toBase (ResidueField R)).rig))
  (bM : Function.Bijective (liftSemi ((G.toBase (ResidueField R)).frobTwist h h').rig))
include bN bM
end Residue
end PDivGroup
end GlobalTheory


