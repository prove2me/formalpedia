-- Prove2me | Definitions.hex_9e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFactorOfIndEtAtPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFactorOfIndEtAtPrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T10:24:49.074665+00:00
-- url     : https://prove2.me/theorems/9eb2b63c-e292-5c8b-9265-700d598aed59
-- title:
--   Exists Etale Factor Of Ind Et At Prime
-- statement:
--   Definitions and structural lemmas for Exists Etale Factor Of Ind Et At Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleFactorOfIndEtAtPrime.lean

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_81.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFactorOfIndEt
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfIsColimit
import Definitions.hex_e7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfIsLocalization
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits
open scoped TensorProduct
namespace GlobalTheory.IndEtFactorLoc
def constColim (R : Type) [CommRing R] :
    IsColimit (Cocone.mk (CommRingCat.of R)
      (𝟙 ((Functor.const (Discrete PUnit.{1})).obj (CommRingCat.of R)))) where
  desc c := c.ι.app ⟨⟨⟩⟩
  fac c j := by rcases j with ⟨⟨⟩⟩; simp
  uniq c m hm := by simpa using hm ⟨⟨⟩⟩
end GlobalTheory.IndEtFactorLoc


