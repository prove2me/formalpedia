-- Prove2me | solution 1 for GlobalTheory.FinPl.PsiUnit.psiUni_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:51:33.874628+00:00
-- url     : https://prove2.me/submissions/27e5dd99-33ea-49a0-a52f-d23fb27457c3

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiUnipotentTrivialOnLevel
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_FinPl_PsiUnit_psiE_eq_one_of_local
import Theorems.hex_81.hex_12.Thm_GlobalTheory_FinPl_PsiUnit_entry_line
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_62.hex_e1.Thm_GlobalTheory_FinPlLoc_idem_mem_intAt
import Theorems.hex_ac.hex_de.Thm_GlobalTheory_MixPer_psiE_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.FinPl GlobalTheory.FinPlLoc Filter Topology
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PsiUnit
variable {D : D7}
namespace GlobalTheory.FinPl.PsiUnit
theorem _root_.solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) {V V₀ : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ) (LV : Lat V)
    (LV₀ : Lat V₀) (P : Pl D → Prop), IsStdChar D ψ (-1) → IsSelfDualC V LV →
    (∀ v, P v → MonoAt dV LV LV₀ v ∧ PrimAt ψ dV LV v) → ∀ u : UX D ρ, MxAt P (u.1.1 - 1) → InK V LV P (dV.levi u.1) →
    psiUni ψ u.1 = 1 := by
  intro D ψ V V₀ ρ dV LV LV₀ P hψ _ hP u hu hK
  have key : ∀ i j : Fin ρ, j.1 = i.1 + 1 → psiE ψ (u.1.1 i j) = 1 := fun i j hij => by
    have hne : i ≠ j := fun e => by rw [e] at hij; omega
    have hs : u.1.1 i j ∈ idAt D P := by
      have := hu i j
      rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at this
    refine psiE_eq_one_of_local ψ hψ.1.1 hs fun v hv => ?_
    have h := ((hP v hv).2 i j hij _ (Ideal.mul_mem_right _ _ (idem_mem_idAt _))).1
      (entry_line dV hv (hP v hv).1 hK i j) _ (idem_mem_intAt _)
    rwa [mul_right_comm, idem_mul_self] at h
  unfold psiUni upSum
  refine Finset.sum_induction _ (fun x => psiE ψ x = 1) (fun a b ha hb => by rw [psiE_add, ha, hb, one_mul])
    (psiE_zero ψ) fun i _ => ?_
  refine Finset.sum_induction _ (fun x => psiE ψ x = 1) (fun a b ha hb => by rw [psiE_add, ha, hb, one_mul])
    (psiE_zero ψ) fun j _ => ?_
  split_ifs with h
  · exact key i j h
  · exact psiE_zero ψ
end GlobalTheory.FinPl.PsiUnit
