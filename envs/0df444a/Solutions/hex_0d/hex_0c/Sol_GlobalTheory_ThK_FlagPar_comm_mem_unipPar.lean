-- Prove2me | solution 1 for GlobalTheory.ThK.FlagPar.comm_mem_unipPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:46:32.060143+00:00
-- url     : https://prove2.me/submissions/75ad2231-497c-477b-b91f-a3dd743c2d39

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Theorems.hex_c2.hex_e2.Thm_GlobalTheory_ThK_FlagPar_act_inv
import Theorems.hex_d9.hex_d0.Thm_GlobalTheory_ThK_FlagPar_act_mul
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_ThK_FlagPar_mem_unipCols_iff
import Theorems.hex_ba.hex_f3.Thm_GlobalTheory_ThK_FlagPar_act_of_mem_unipFlag
import Theorems.hex_43.hex_90.Thm_GlobalTheory_ThK_FlagPar_act_of_isLeviFlag
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_23.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagPar
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} {pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))} {i : ℕ}
namespace GlobalTheory.ThK.FlagPar
theorem _root_.solution {Y : Spc F E (d₁ - 2 * i)} {h₁ : UA σ Y.J} {m u : UA σ W.J} (hm : IsLeviFlag H' pl i h₁ m)
    (hu : u ∈ unipFlag σ W H' pl i) : u * m * u⁻¹ * m⁻¹ ∈ unipPar σ W H' pl i := by
  obtain ⟨A, h⟩ := act_of_mem_unipFlag hu
  have k := act_of_isLeviFlag hm
  have := act_mul (act_mul (act_mul h k) (act_inv h.1 h.2)) (act_inv k.1 k.2)
  rw [mul_one, mul_inv_cancel, inv_one, mul_one, one_mul, inv_one, mul_one, mul_inv_cancel] at this
  exact mem_unipCols_iff.2 this
end GlobalTheory.ThK.FlagPar
