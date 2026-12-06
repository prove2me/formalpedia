-- Prove2me | solution 1 for GlobalTheory.T.haar_measure_weyl_cell_odd_unitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:39:02.499253+00:00
-- url     : https://prove2.me/submissions/57ca6013-34cf-44de-a975-63b483f71236

import Mathlib
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitary
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_47.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitaryStatement
import Theorems.hex_8a.hex_d8.Thm_Formalism_DoubleCosetMeasures_P_GLRed_relIndex_mul_measure
import Theorems.hex_7e.hex_9c.Thm_GlobalTheory_BorelUMod_relIndex_unipLat
import Theorems.hex_bc.hex_48.Thm_GlobalTheory_BorelUMod_upLat_mono
import Theorems.hex_0f.hex_d6.Thm_GlobalTheory_LFun_IntPtsUnitary_isOpen_isCompact_KU
import Theorems.hex_e1.hex_b5.Thm_GlobalTheory_SatakeWeyl_mem_KU_iff
import Theorems.hex_ee.hex_1c.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockU_injective
import Theorems.hex_63.hex_e7.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_exists_blockU
import Theorems.hex_7a.hex_9a.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_inBlock_blockU
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_isIdealWeight_wt
import Theorems.hex_76.hex_a0.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_mem_unipLat_wt
import Theorems.hex_96.hex_07.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_sum_wt
import Theorems.hex_83.hex_78.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_three_two
import Theorems.hex_31.hex_67.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_three_zero
import Theorems.hex_ac.hex_f8.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_mem_cellU_last_iff
import Theorems.hex_26.hex_38.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_shellU_mono
import Theorems.hex_d0.hex_d5.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_val_rev_lo_of_last
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
namespace Volume
section Block
variable {L : Type} [Field L] {n m : ℕ}
end Block
end Volume
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
namespace Volume
section Block
variable {L : Type} [Field L] {n m : ℕ}
end Block
end Volume
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
namespace Volume
section Block
variable {L : Type} [Field L] {n m : ℕ}
end Block
end Volume
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
namespace Volume
section Block
variable {L : Type} [Field L] {n m : ℕ}
end Block
end Volume
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
namespace Volume
section Block
variable {L : Type} [Field L] {n m : ℕ}
end Block
end Volume
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
namespace Volume
section Block
variable {L : Type} [Field L] {n m : ℕ}
end Block
end Volume
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
namespace Volume
section Unitary
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
end Unitary
end Volume
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.LGrp GlobalTheory.BorelUMod
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
open Volume
theorem measure_shellU : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ [MeasurableSpace (cellU y)] [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure],
      μ ((KU σ n).subgroupOf (cellU y)) = 1 →
    ∀ j : ℕ, μ (shellU k y j) = (q : ENNReal) ^ (j + 2 * (j / 2)) := by
  intro L _ _ _ ϖ σ q h n k hk hn y hyK hy _ _ μ _ hμ j
  have hA := val_rev_lo_of_last k hk hn
  have hC : ∀ u : GU σ n, u ∈ cellU y ↔ InBlock (lo k) u := mem_cellU_last_iff L ϖ σ q h n k hk hn y hyK hy
  let φ : (borelU σ 3).U →* cellU y :=
    (blockU σ (lo k) hA).codRestrict (cellU y) fun w => (hC _).2 (inBlock_blockU σ _ hA w)
  have hφ : Function.Injective φ := fun u w e => blockU_injective σ _ hA (congrArg Subtype.val e)
  have hc : ∀ w, cornerU k (φ w : GU σ n) = w.1.1.val 0 2 := fun w => by
    have := blockHom_apply (three (lo k) hA) w.1.1.val 0 2
    rwa [three_zero, three_two] at this
  let S : ℕ → Subgroup (cellU y) := fun j => (unipLat h.2.1 (isWeight_wt j)).map φ
  have hSe : ∀ j : ℕ, (S j : Set (cellU y)) = shellU k y j := fun j => by
    ext u
    obtain ⟨w, hw⟩ := exists_blockU hA ((hC _).1 u.2)
    obtain rfl : φ w = u := Subtype.ext hw
    show φ w ∈ S j ↔ Valued.v (cornerU k (φ w : GU σ n)) ≤ _
    rw [hc, ← mem_unipLat_wt h.2.1]
    exact Subgroup.mem_map_iff_mem hφ
  have hS0 : S 0 = (KU σ n).subgroupOf (cellU y) := by
    ext u
    rw [Subgroup.mem_subgroupOf, GlobalTheory.SatakeWeyl.mem_KU_iff h.2.1]
    constructor
    · rintro ⟨w, hw, rfl⟩ i j
      show blockHom (three (lo k) hA) w.1.1.val i j ∈ intL L
      have h1 : ∀ {m : ℕ} (a b : Fin m), (1 : Matrix (Fin m) (Fin m) L) a b ∈ intL L := fun a b => by
        rw [Matrix.one_apply]
        split_ifs
        exacts [one_mem _, zero_mem _]
      rcases cases_range (three (lo k) hA) i j with ⟨a, b, rfl, rfl⟩ | e
      · rw [blockHom_apply, ← sub_add_cancel (w.1.1.val a b) ((1 : Matrix (Fin 3) (Fin 3) L) a b)]
        refine add_mem ?_ (h1 a b)
        rcases le_or_gt b a with e | e
        · rw [← Matrix.sub_apply, hw.1 a b e]
          exact zero_mem _
        · have := hw.2 a b e
          have e0 : wt 0 a b = 0 := by simp [wt]
          rwa [e0] at this
      · rw [blockHom_out _ _ e]
        exact h1 i j
    · intro hu
      rw [← SetLike.mem_coe, hSe]
      exact hu _ _
  have hS : ∀ j : ℕ, IsOpen (S j : Set (cellU y)) := fun j => by
    refine Subgroup.isOpen_mono (H₁ := S 0) (fun u hu => ?_) ?_
    · rw [← SetLike.mem_coe, hSe] at hu ⊢
      exact shellU_mono k y (by omega) hu
    · rw [hS0]
      exact (GlobalTheory.LFun.IntPtsUnitary.isOpen_isCompact_KU L ϖ σ q n h).1.preimage continuous_subtype_val
  have hq : q ≠ 0 := by have := h.2.2.2.2.2.1; omega
  induction j with
  | zero => rw [← hSe, hS0, hμ]; simp
  | succ j ih =>
    have e : (S j).relIndex (S (j + 1)) = _ :=
      (Subgroup.relIndex_map_map_of_injective _ _ hφ).trans
        (relIndex_unipLat h (isWeight_wt (j + 1)) (isWeight_wt j) (isIdealWeight_wt j))
    haveI : ((S j).subgroupOf (S (j + 1))).FiniteIndex := ⟨ne_of_eq_of_ne e (pow_ne_zero _ hq)⟩
    have := Formalism.DoubleCosetMeasures.P.GLRed.relIndex_mul_measure (S j) (S (j + 1))
      (Subgroup.map_mono fun _ hu => upLat_mono (isIdealWeight_wt j).1 hu)
      (hS j).measurableSet μ
    rw [← hSe, ← this, hSe, ih, e, Nat.cast_pow, ← pow_add, sum_wt]
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ [MeasurableSpace (cellU y)] [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure],
      μ ((KU σ n).subgroupOf (cellU y)) = 1 →
    ∀ j : ℕ, μ (shellU k y j) = (q : ENNReal) ^ (j + 2 * (j / 2)) := by
  first | exact @GlobalTheory.WeylCell.WeylUnipotentShell.measure_shellU | exact GlobalTheory.WeylCell.WeylUnipotentShell.measure_shellU | (intros; apply GlobalTheory.WeylCell.WeylUnipotentShell.measure_shellU <;> assumption)
