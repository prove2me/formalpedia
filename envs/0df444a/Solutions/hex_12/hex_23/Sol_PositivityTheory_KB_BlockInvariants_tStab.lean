-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.tStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:42:17.108494+00:00
-- url     : https://prove2.me/submissions/9df09e9d-4c04-4722-90cc-aaeab87b4b36

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_0b.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Transport
import Theorems.hex_53.hex_6a.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_mat_one
import Theorems.hex_a4.hex_aa.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_padMat_eq
import Theorems.hex_fa.hex_ad.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_padMat_conjTranspose
import Theorems.hex_47.hex_be.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_padMat_mul
import Theorems.hex_ca.hex_7b.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_padMat_map
import Theorems.hex_c7.hex_29.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_coe_emb_inv
import Theorems.hex_41.hex_57.Thm_PositivityTheory_KB_BlockInvariants_BlockSumPreservesCone_coe_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open BlockSumPreservesCone
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : TStab := by
  intro L _ _ n N h γ
  apply HS_ext
  intro w
  rw [mat_add]
  show mat (actL (emb L N (stab (𝓞 L) n N h γ)) (one L N).1) w =
    padM (mat (actL (emb L n γ) (one L n).1) w) + padMat ℂ (0 : Matrix (Fin n) (Fin n) ℂ)
  rw [mat_actL, mat_actL, coe_emb_inv, coe_emb_inv, ← map_inv, coe_stab, padMat_map, mat_one, mat_one,
    padMat_conjTranspose]
  simp only [Matrix.mul_one]
  rw [← padMat_mul h, padMat_eq]
end PositivityTheory.KB.BlockInvariants
