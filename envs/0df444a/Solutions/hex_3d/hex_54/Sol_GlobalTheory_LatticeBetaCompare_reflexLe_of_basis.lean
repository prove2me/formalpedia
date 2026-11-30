-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.reflexLe_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:58.670793+00:00
-- url     : https://prove2.me/submissions/57af47f2-50f4-4456-84cd-c8f7f1600542

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_bb.hex_2f.Thm_GlobalTheory_LatticeBetaCompare_isBe_principal
import Theorems.hex_2b.hex_83.Thm_GlobalTheory_LatticeBetaCompare_isBe_mul
import Theorems.hex_54.hex_b6.Thm_GlobalTheory_LatticeBetaCompare_isBe_pow
import Theorems.hex_97.hex_32.Thm_GlobalTheory_LatticeBetaCompare_isBe_prod
import Theorems.hex_6f.hex_07.Thm_GlobalTheory_LatticeBetaCompare_isBe_of_pow
import Theorems.hex_c0.hex_06.Thm_GlobalTheory_LatticeBetaCompare_isBe_div
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : Host E} (Dw : Datum H) {l : Level H} (c : Coeff l)
variable {Dw c}
variable (Dw c)
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (hB : ReflexBasis Dw c) : ReflexLe Dw c := by
  obtain ⟨m, 𝔠, h, γ, ψ, hx, hγ, hψ⟩ := hB
  intro 𝔞 h0
  obtain ⟨a, ⟨ha, e⟩, -⟩ := hx (ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h0⟩)
  have h1 : ∀ i, IsBe Dw c (𝔠 i) (ψ i) := fun i => isBe_of_pow (Nat.zero_lt_of_lt (ha i)) (by
    rw [hγ, hψ]; exact isBe_principal Dw c _)
  simp only [← map_pow, ← map_prod] at e
  obtain ⟨x, y, hx0, -, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 e
  have h2 := isBe_mul (isBe_principal Dw c y) (isBe_prod Finset.univ fun i => isBe_pow (h1 i) (a i))
  simp only [SubmonoidClass.coe_finset_prod, SubmonoidClass.coe_pow] at hxy
  rw [← hxy] at h2
  exact ⟨_, isBe_div (by simpa using hx0) (isBe_principal Dw c x) h2⟩
end GlobalTheory.LatticeBetaCompare
