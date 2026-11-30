-- Prove2me | solution 1 for GlobalTheory.NormSum.AdLattice.intG_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:21:44.629364+00:00
-- url     : https://prove2.me/submissions/a9823cce-e8ec-495f-95fb-d2c223f784bd

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.AdLattice
namespace GlobalTheory.NormSum.AdLattice
theorem _root_.solution (D : D7) (N : ℕ) (k : GA D N) (hk : k ∈ intG D N) :
    IntG D (k : GL (Fin N) (AE D)) := by
  have hmul : ∀ M M' : Matrix (Fin N) (Fin N) (AE D), (∀ i j, M i j ∈ OhE D) → (∀ i j, M' i j ∈ OhE D) →
      ∀ i j, (M * M') i j ∈ OhE D := by
    intro M M' h h' i j
    rw [Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (h i l) (h' l j)
  induction hk using Subgroup.closure_induction with
  | mem k hk => exact hk
  | one =>
    intro i j
    have h1 : (1 : Matrix (Fin N) (Fin N) (AE D)) i j ∈ OhE D := by
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    rw [OneMemClass.coe_one, inv_one]
    exact ⟨h1, h1⟩
  | mul a b _ _ ha hb =>
    intro i j
    rw [Subgroup.coe_mul, mul_inv_rev, Units.val_mul, Units.val_mul]
    exact ⟨hmul _ _ (fun i j => (ha i j).1) (fun i j => (hb i j).1) i j,
      hmul _ _ (fun i j => (hb i j).2) (fun i j => (ha i j).2) i j⟩
  | inv a _ ha =>
    intro i j
    rw [Subgroup.coe_inv, inv_inv]
    exact ⟨(ha i j).2, (ha i j).1⟩
end GlobalTheory.NormSum.AdLattice
