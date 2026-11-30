-- Prove2me | solution 1 for GlobalTheory.HermCount.card_hData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:28:30.177126+00:00
-- url     : https://prove2.me/submissions/69839f09-6a8a-4716-b48c-d62bc28d035e

import Mathlib
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaExponentHnfGL
import Definitions.hex_32.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardHermiteDataPowerQ
import Theorems.hex_be.hex_82.Thm_GlobalTheory_HermCount_card_res
import Theorems.hex_44.hex_46.Thm_GlobalTheory_HermCount_sum_pos
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
open GroundTheory.Automorphic GLnLocal Iwasawa
open scoped ValuativeRel
open GlobalTheory GlobalTheory.HermCount
namespace GlobalTheory.HermCount
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (l : Fin n → ℕ),
    Nat.card (GlobalTheory.HermCount.HData F n l) = Spherical.qF F ^ (∑ i : Fin n, (n - 1 - i.val) * l i) := by
  intro F _ _ _ _ n l
  rw [HData, Nat.card_pi]
  simp only [card_res]
  rw [Finset.prod_pow_eq_pow_sum, sum_pos]
end GlobalTheory.HermCount
