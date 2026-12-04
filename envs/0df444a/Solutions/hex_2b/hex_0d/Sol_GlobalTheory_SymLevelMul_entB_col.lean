-- Prove2me | solution 1 for GlobalTheory.SymLevelMul.entB_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:35.762744+00:00
-- url     : https://prove2.me/submissions/8923cf53-5370-499a-87b0-b96f6bcca8a0

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
import Theorems.hex_0a.hex_0c.Thm_GlobalTheory_SymLevelMul_entB_eq
import Theorems.hex_0c.hex_0c.Thm_GlobalTheory_SymLevelMul_co_bvec
import Theorems.hex_19.hex_4a.Thm_GlobalTheory_SymLevelMul_co_sub
import Theorems.hex_9b.hex_38.Thm_GlobalTheory_SymLevelMul_co_of_mem_flagS
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_70.hex_88.Thm_GlobalTheory_SymLevelInv_intAt_ite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory.SymLevelMul
theorem _root_.solution (hq : q ≠ 0) (hP : (q : 𝓞 E) ∈ P.asIdeal) {k₀ rS r t n c : ℕ} (hk : k₀ ≤ n) (hr : k₀ + rS < r)
    (hn : r ≤ n + c) {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ JGsym P q k₀ rS r t n c)
    (l p' : ℕ) (hl : l < n + c) (hp' : p' < r) (h : bd5 k₀ rS (symIdx k₀ rS p') ≤ symIdx k₀ rS l) :
    redP P (entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap l p') = if l = p' then 1 else 0 := by
  have h1 := (hg.2.2 (symIdx k₀ rS p') (symIdx_lt hr.le hp')).2
  unfold bvecS at h1
  rw [symIdxInv_symIdx] at h1
  obtain ⟨h3, h4⟩ := co_of_mem_flagS hq hP hk h1 hl h
  have e2 : entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap l p' =
      co q k₀ n c (g (bvecG E q k₀ n c p') - bvecG E q k₀ n c p') l + if l = p' then 1 else 0 := by
    rw [entB_eq hq, co_sub, co_bvec hq hk hl (by omega)]
    exact (sub_add_cancel _ _).symm
  rw [e2, reduction_add h3 (intAt_ite _), h4, zero_add]
  split_ifs
  · exact reduction_one' P
  · exact redP_zero' P
end GlobalTheory.SymLevelMul
