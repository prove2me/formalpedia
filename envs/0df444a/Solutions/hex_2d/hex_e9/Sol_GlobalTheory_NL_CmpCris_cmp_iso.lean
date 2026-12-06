-- Prove2me | solution 1 for GlobalTheory.NL.CmpCris.cmp_iso
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:04.89086+00:00
-- url     : https://prove2.me/submissions/706ce5b3-22b2-4923-94a4-cfac2c51ea27

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSumStatement
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_4e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZeroStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachCrystallineComparison
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmpIsoOfExpansions
import Theorems.hex_6a.hex_28.Thm_GlobalTheory_NL_CmpCris_cmp_iso_of_expansions
import Theorems.hex_34.hex_5d.Thm_GlobalTheory_NL_CmpCris_full_of_std
import Theorems.hex_3c.hex_fa.Thm_GlobalTheory_NL_CmpCris_prim_one
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_17.hex_ee.Thm_GlobalTheory_T_crystallineFrobenius_bijOn_letters_directSum
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_T_wachExpansion_basis_divisibility
import Theorems.hex_69.hex_d6.Thm_GlobalTheory_T_wach_lattice_eq_std_powerSeries_at_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CmpCris
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
set_option maxHeartbeats 1000000
theorem solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL) (T : Lt K LL) (hT : IsCrys ((D.loc l).PD K) T.ρ) :
    GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison.CmpIso ((HW l).W K s LL h) ((D.loc l).PD K).p T := by
  have := ((D.loc l).PD K).finK₀
  have : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  have hstd := GlobalTheory.T.wach_lattice_eq_std_powerSeries_at_zero D HW F Cm l K s LL h T hT
  have hD := GlobalTheory.T.crystallineFrobenius_bijOn_letters_directSum D HW l K s LL h T hT
  obtain ⟨nb⟩ := GlobalTheory.NL.N_basis D HW F l K s LL h T hT
  exact cmp_iso_of_expansions ((HW l).W K s LL h) Subtype.val_injective T
    (fun i => ex (Cm l) h T i 1) (fun i x => ((Cm l).C K s LL h).tie.cmp_eq T hT i x) hstd
    hD.2.1 hD.2.2.1 nb
    (fun i y => (((GlobalTheory.T.wachExpansion_basis_divisibility D HW F Cm l K s LL h T hT i 1 (prim_one l)
        (full_of_std (hstd i))).2 _ nb).2.2 y 1).1)
    (fun i x m hx => by
      have key := ((Cm l).C K s LL h).tie.levB_φ T hT i 1 (prim_one _) x m hx 0
      have h1 : (1 : ↥LL.1) ^ ((D.loc l).PD K).p = 1 := one_pow _
      simp only [h1] at key
      unfold ex
      exact key)
