-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.term_Fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:14:53.624559+00:00
-- url     : https://prove2.me/submissions/bd99596c-af0c-43cd-8830-bc82144b08fe

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
import Theorems.hex_65.hex_c2.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_tv_congr
import Theorems.hex_2a.hex_52.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_tv_cupC
import Theorems.hex_96.hex_d5.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_tv_d
import Theorems.hex_41.hex_fe.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_zero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (A : C ⥤ CommAlgCat.{0} R)
namespace CrystallineSemistableComparison.Onto.FormUniqueness
theorem _root_.solution (ℓ' : Cn (modF A) 0) : ∀ (k : ℕ) (ℓ : Fin k → Cn (modF A) 0) {m : ℕ} (s : ComposableArrows C m)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : Monotone g),
    tv A s (Fm A ℓ' k ℓ) g hg = tv A s ℓ' (fun _ => g (Fin.last k)) monotone_const *
      ∏ j : Fin k, (tv A s (ℓ j) (fun _ => g j.succ) monotone_const - tv A s (ℓ j) (fun _ => g j.castSucc) monotone_const)
  | 0, ℓ, m, s, g, hg => by
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact tv_congr A s ℓ' hg monotone_const (fun t => by
        rw [show t = Fin.last 0 from Fin.ext (by have := t.isLt; simp only [Fin.val_last]; omega)])
  | k + 1, ℓ, m, s, g, hg => by
      rw [Fm_succ, tv_cupC, tv_d, Fin.sum_univ_two, solution ℓ' k, Fin.prod_univ_succ]
      have ge : ∀ {x y : Fin (k + 1 + 1)}, (x : ℕ) = y → (g x : ℕ) = g y := fun h => by rw [Fin.ext h]
      have t0 : ∀ t : Fin (0 + 1), t = 0 := fun t => Fin.ext (by have := t.isLt; simp only [Fin.val_zero]; omega)
      have e1 : tv A s (ℓ 0) ((g ∘ front (Nat.add_comm 1 k)) ∘ (0 : Fin 2).succAbove)
          ((hg.comp (front_mono _)).comp (Fin.strictMono_succAbove _).monotone) =
          tv A s (ℓ 0) (fun _ => g (0 : Fin (k + 1)).succ) monotone_const :=
        tv_congr A s _ _ _ (fun t => by
          rw [t0 t]; exact ge (by simp [front]))
      have e0 : tv A s (ℓ 0) ((g ∘ front (Nat.add_comm 1 k)) ∘ (1 : Fin 2).succAbove)
          ((hg.comp (front_mono _)).comp (Fin.strictMono_succAbove _).monotone) =
          tv A s (ℓ 0) (fun _ => g (0 : Fin (k + 1)).castSucc) monotone_const :=
        tv_congr A s _ _ _ (fun t => by
          rw [t0 t]; exact ge (by simp [front]))
      have eL : tv A s ℓ' (fun _ => (g ∘ back (Nat.add_comm 1 k)) (Fin.last k)) monotone_const =
          tv A s ℓ' (fun _ => g (Fin.last (k + 1))) monotone_const :=
        tv_congr A s _ _ _ (fun t => ge (by simp [back]; omega))
      have eP : ∀ j : Fin k,
          tv A s (ℓ j.succ) (fun _ => (g ∘ back (Nat.add_comm 1 k)) j.succ) monotone_const -
            tv A s (ℓ j.succ) (fun _ => (g ∘ back (Nat.add_comm 1 k)) j.castSucc) monotone_const =
          tv A s (ℓ j.succ) (fun _ => g j.succ.succ) monotone_const -
            tv A s (ℓ j.succ) (fun _ => g j.succ.castSucc) monotone_const := fun j => by
        rw [tv_congr A s _ _ _ (fun t => show ((g ∘ back (Nat.add_comm 1 k)) j.succ : ℕ) = (g j.succ.succ : ℕ) from
              ge (by simp [back]; omega)),
          tv_congr A s _ _ _ (fun t => show ((g ∘ back (Nat.add_comm 1 k)) j.castSucc : ℕ) = (g j.succ.castSucc : ℕ) from
              ge (by simp [back]; omega))]
      rw [e1, e0, eL, Finset.prod_congr rfl fun j _ => eP j]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
      ring
end CrystallineSemistableComparison.Onto.FormUniqueness
