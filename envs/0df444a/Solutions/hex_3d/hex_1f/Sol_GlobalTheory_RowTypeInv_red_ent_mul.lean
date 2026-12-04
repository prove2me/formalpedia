-- Prove2me | solution 1 for GlobalTheory.RowTypeInv.red_ent_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:37.878998+00:00
-- url     : https://prove2.me/submissions/b00d5432-1cf9-4e98-8320-87a265778f02

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Theorems.hex_d4.hex_68.Thm_P2M_GlobalTheory_RowTypeInv_reduction_sum__0b7260281d76
import Theorems.hex_60.hex_82.Thm_GlobalTheory_RowTypeInv_ent_mul
import Theorems.hex_26.hex_34.Thm_GlobalTheory_RowTypeInv_intAt_ent
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q} {k₀ r t n : ℕ} {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)}
namespace GlobalTheory.RowTypeInv
theorem _root_.solution (hg : g ∈ JG P q k₀ r t n 0) (p : ℕ) (hp : p < n) (p' : ℕ) (hp' : p' < n) :
    ∑ l ∈ Finset.range n, redP P (ent g.toLinearMap p l) * redP P (ent (g⁻¹).toLinearMap l p') =
      if p = p' then 1 else 0 := by
  have hg' := Subgroup.inv_mem _ hg
  have h1 := congrArg (redP P) (ent_mul g p p' hp hp')
  rw [reduction_sum₂ P _ _ fun l => (intAt_ent hg p l).mul (intAt_ent hg' l p')] at h1
  refine Eq.trans (Finset.sum_congr rfl fun l _ => (reduction_mul (intAt_ent hg p l) (intAt_ent hg' l p')).symm)
    (h1.trans ?_)
  split_ifs
  exacts [reduction_one₂ P, reduction_zero P]
end GlobalTheory.RowTypeInv
