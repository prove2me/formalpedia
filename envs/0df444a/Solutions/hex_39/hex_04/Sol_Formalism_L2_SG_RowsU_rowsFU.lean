-- Prove2me | solution 1 for Formalism.L2.SG.RowsU.rowsFU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:51:12.540982+00:00
-- url     : https://prove2.me/submissions/b06423b0-9c44-4abd-ab5b-d9ca4f59d9fe

import Mathlib
import Definitions.hex_2b.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FamRaise
import Definitions.hex_a5.hex_50.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFinal
import Definitions.hex_18.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsAll
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Theorems.hex_12.hex_23.Thm_Formalism_L2_SG_RowsU_rowsNDU
import Theorems.hex_75.hex_37.Thm_Formalism_L2_SG_RowsU_rowsDegU
import Theorems.hex_32.hex_d9.Thm_Formalism_L2_SG_RowsU_rowsOneU
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂
set_option linter.dupNamespace false
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsU
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
  (Cg cb Cu cT CT C0 A : ℝ)
namespace Formalism.L2.SG.RowsU
theorem _root_.solution (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hT : rows_TiesF Fm C1 X Y)
    (hTI : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairTermInjective (X x hx i) (Y x hx i u u'))
    (hBL : ∀ x (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairBetaLattice (Fm.D x i) u u') (U : UC)
    (hU : UAdm Fm C1 X Y Cg cb Cu cT CT C0 A U) :
    ∀ C ≥ c0U CT A C0 Fm.CGam U, OwnEv Fm fun C' Cl x i => ∀ (hx : Fm.x1 < x) u u',
      Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A →
        RowsND (X x hx i) (Y x hx i u u') C ∧ RowsDeg (X x hx i) (Y x hx i u u') C ∧
          RowsOne (X x hx i) (Y x hx i u u') C := by
  intro C hC
  have h1 := rowsNDU Fm C1 X Y Cg cb Cu cT CT C0 A hAdm hT U hU C (le_trans (le_max_left _ _) hC)
  have h2 := rowsDegU Fm C1 X Y Cg cb Cu cT CT C0 A hAdm hT U hU C
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  have h3 := rowsOneU Fm C1 X Y Cg cb Cu cT CT C0 A hAdm hT hTI hBL U hU C
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine OwnEv.mono ?_ ((h1.and h2).and h3)
  rintro C' Cl x i ⟨⟨a, b⟩, c⟩ hx u u' hH
  exact ⟨a hx u u' hH, b hx u u' hH, c hx u u' hH⟩
end Formalism.L2.SG.RowsU
