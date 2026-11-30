-- Prove2me | Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:34.661724+00:00
-- url     : https://prove2.me/theorems/1d22f781-2d80-59a9-acb8-a0b904025df8
-- title:
--   Setting Inhabited
-- statement:
--   Definitions and structural lemmas for Setting Inhabited, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_PDiv_kerIdeal_le_ker_iff
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply


set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
namespace GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
def trivialGroup : PDivGroup p O where
  height := 0
  A _ := O
  rank_eq n q := by
    have := q.nontrivial
    simp [Module.rankAtStalk_eq_finrank_of_free]
  res _ := BialgHom.id O O
  res_surjective _ := surjective_id
  ker_res n := le_antisymm (fun a ha => by rw [show a = 0 from ha]; exact zero_mem _)
    ((PDiv.kerIdeal_le_ker_iff _ (AlgHom.id O O)).2 fun a => by
      simpa using (PDiv.mulBy O O (p ^ n)).toAlgHom.commutes a)
end GlobalTheory.DieudonneTest


