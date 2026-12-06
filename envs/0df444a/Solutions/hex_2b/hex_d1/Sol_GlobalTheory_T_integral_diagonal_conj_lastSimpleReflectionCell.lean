-- Prove2me | solution 1 for GlobalTheory.T.integral_diagonal_conj_lastSimpleReflectionCell
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:51.367465+00:00
-- url     : https://prove2.me/submissions/392a9a38-c405-46f9-8921-ef0609e95a76

import Mathlib
import Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalConjLastSimpleReflectionCell
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_a3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalConjLastSimpleReflectionCellStatement
import Theorems.hex_8a.hex_d8.Thm_Formalism_DoubleCosetMeasures_P_GLRed_relIndex_mul_measure
import Theorems.hex_7e.hex_9c.Thm_GlobalTheory_BorelUMod_relIndex_unipLat
import Theorems.hex_bc.hex_48.Thm_GlobalTheory_BorelUMod_upLat_mono
import Theorems.hex_0f.hex_d6.Thm_GlobalTheory_LFun_IntPtsUnitary_isOpen_isCompact_KU
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_LGrp_mem_borelU_U
import Theorems.hex_e1.hex_b5.Thm_GlobalTheory_SatakeWeyl_mem_KU_iff
import Theorems.hex_84.hex_bd.Thm_GlobalTheory_T_haarMeasure_unique_sigmaCompact_normalised_compactOpen
import Theorems.hex_0a.hex_10.Thm_GlobalTheory_T_unitaryWeylCellShell_isOpenCompactSubgroup
import Theorems.hex_69.hex_a3.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_InBlock_out
import Theorems.hex_53.hex_27.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockHom_injective
import Theorems.hex_85.hex_22.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockHom_submatrix
import Theorems.hex_ee.hex_1c.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_blockU_injective
import Theorems.hex_7a.hex_9a.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_inBlock_blockU
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_isIdealWeight_wt
import Theorems.hex_76.hex_a0.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_mem_unipLat_wt
import Theorems.hex_96.hex_07.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_sum_wt
import Theorems.hex_83.hex_78.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_three_two
import Theorems.hex_31.hex_67.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Volume_three_zero
import Theorems.hex_45.hex_cd.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_conj_mem_cellU_last
import Theorems.hex_58.hex_8b.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_diag_inv_of_diag
import Theorems.hex_ac.hex_f8.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_mem_cellU_last_iff
import Theorems.hex_97.hex_5e.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_mem_shellU_depth
import Theorems.hex_26.hex_38.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_shellU_mono
import Theorems.hex_1f.hex_75.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_v_cornerU_conj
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
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open GlobalTheory.LGrp Formalism.UG
noncomputable section
namespace GlobalTheory.BorelUMod
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
omit [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.BorelUMod
end
end
section
open GlobalTheory.LGrp Formalism.UG
noncomputable section
namespace GlobalTheory.BorelUMod
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
omit [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.BorelUMod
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
theorem exists_blockU {σ : L →+* L} {A : Fin n} (hA : A.rev.val = A.val + 2) {u : GU σ n} (hu : InBlock A u) :
    ∃ w, blockU σ A hA w = u := by
  set e := three A hA with he
  have h1 := blockHom_submatrix e _ (hu.out hA)
  set X := (u.1.val).submatrix e e with hX
  have hinv := (mem_GU_iff_adjJ σ _).1 u.2
  have h2 : blockHom e (adjJ σ X) = (u.1⁻¹).val := by
    rw [← adjJ_blockHom σ e (three_rev A hA), h1, hinv]
  have h3 : X * adjJ σ X = 1 := blockHom_injective e (by rw [map_mul, map_one, h1, h2, Units.mul_inv])
  have h4 : adjJ σ X * X = 1 := blockHom_injective e (by rw [map_mul, map_one, h1, h2, Units.inv_mul])
  let g : GL (Fin 3) L := ⟨X, adjJ σ X, h3, h4⟩
  have hg : g ∈ GU σ 3 := (mem_GU_iff_adjJ σ g).2 rfl
  refine ⟨⟨⟨g, hg⟩, (mem_borelU_U σ 3 _).2 ⟨fun a b hab => hu.1.1 (e a) (e b) ?_, fun a => hu.1.2 (e a)⟩⟩,
    Subtype.ext (Units.ext h1)⟩
  rw [Fin.lt_def] at hab ⊢
  rw [he, three_val, three_val]
  omega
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
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.haar_measure_weyl_cell_odd_unitary : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ [MeasurableSpace (cellU y)] [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure],
      μ ((KU σ n).subgroupOf (cellU y)) = 1 →
    ∀ j : ℕ, μ (shellU k y j) = (q : ENNReal) ^ (j + 2 * (j / 2)) := by
  first | exact @GlobalTheory.WeylCell.WeylUnipotentShell.measure_shellU | exact GlobalTheory.WeylCell.WeylUnipotentShell.measure_shellU | (intros; apply GlobalTheory.WeylCell.WeylUnipotentShell.measure_shellU <;> assumption)
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem integral_conj_diag_cellU_last :
    ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ [MeasurableSpace (cellU y)] [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure],
      μ ((KU σ n).subgroupOf (cellU y)) = 1 →
    ∀ t : GU σ n, (∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) →
      (∀ F : GU σ n → ℂ, ∫ u : cellU y, F (t⁻¹ * (u : GU σ n) * t) ∂μ =
        (q : ℂ) ^ (-4 * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k))) * ∫ u : cellU y, F (u : GU σ n) ∂μ) ∧
      (∀ F : GU σ n → ENNReal, ∫⁻ u : cellU y, F (t⁻¹ * (u : GU σ n) * t) ∂μ =
        ‖(q : ℂ) ^ (-4 * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k)))‖ₑ * ∫⁻ u : cellU y, F (u : GU σ n) ∂μ) := by
  intro L _ _ _ ϖ σ q hU n k hk hn y hy hw _ _ μ _ hμ t ht
  have hsh := (GlobalTheory.T.unitaryWeylCellShell_isOpenCompactSubgroup L ϖ σ q hU n k hk hn y hy hw).1
  have hvol := GlobalTheory.T.haar_measure_weyl_cell_odd_unitary L ϖ σ q hU n k hk hn y hy hw μ hμ
  have hcv := v_cornerU_conj hU.2.1 k t ht
  have hq : (2 : ℕ) ≤ q := hU.2.2.2.2.2.1
  generalize ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k)) = o at hcv ⊢
  have hm := conj_mem_cellU_last hU hk hn hy hw t ht
  have hm' := conj_mem_cellU_last hU hk hn hy hw t⁻¹ (diag_inv_of_diag t ht)
  let κ : cellU y ≃* cellU y :=
    { toFun := fun u => ⟨t⁻¹ * u * t, hm u u.2⟩
      invFun := fun u => ⟨t⁻¹⁻¹ * u * t⁻¹, hm' u u.2⟩
      left_inv := fun u => Subtype.ext (by simp [mul_assoc])
      right_inv := fun u => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun u v => Subtype.ext (by simp [mul_assoc]) }
  have hc : Continuous κ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hc' : Continuous κ.symm := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let e : cellU y ≃ᵐ cellU y := (Homeomorph.mk κ.toEquiv hc hc').toMeasurableEquiv
  have he : ∀ u : cellU y, ((e u : cellU y) : GU σ n) = t⁻¹ * u * t := fun u => rfl
  haveI : (μ.map e).IsHaarMeasure := MulEquiv.isHaarMeasure_map μ κ hc hc'
  haveI : LocallyCompactSpace (cellU y) :=
    (hsh 0).2.1.locallyCompactSpace_of_mem_nhds_of_group ((hsh 0).1.mem_nhds (hsh 0).2.2.1)
  have hpre : ∀ j : ℤ, e ⁻¹' shellU k y j = shellU k y (j - 2 * o) := by
    intro j
    ext u
    simp only [Set.mem_preimage, shellU, Set.mem_setOf_eq, he, hcv]
    rw [WithZero.exp_sub, le_div_iff₀' (WithZero.exp_pos)]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hnorm : ‖(q : ℂ) ^ (-4 * o)‖ = (q : ℝ) ^ (-4 * o) := by
    rw [norm_zpow, Complex.norm_natCast]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = |o| := ⟨o.natAbs, by simp⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = a - o := ⟨(a - o).toNat, by
    rw [Int.toNat_of_nonneg]; rw [ha]; linarith [le_abs_self o]⟩
  have key : μ.map e = ‖(q : ℂ) ^ (-4 * o)‖ₑ • μ := by
    refine GlobalTheory.T.haarMeasure_unique_sigmaCompact_normalised_compactOpen (cellU y) μ (μ.map e) (fun j : ℕ => shellU k y j)
      (fun j => ⟨(hsh j).2.1, (hsh j).1.measurableSet⟩) ?_ (shellU k y ((2 * a : ℕ) : ℤ)) _ (hsh _).1 (hsh _).2.1
      ⟨1, (hsh _).2.2.1⟩ ?_
    · exact Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 ⟨_, mem_shellU_depth k y u⟩
    · rw [e.map_apply, hpre]
      have h2 : ((2 * a : ℕ) : ℤ) - 2 * o = ((2 * b : ℕ) : ℤ) := by push_cast; rw [hb]; ring
      rw [h2, hvol, hvol, ← ofReal_norm_eq_enorm, hnorm, ← ENNReal.ofReal_natCast q,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg q), ← ENNReal.ofReal_pow (Nat.cast_nonneg q),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0]
      congr 1
      have e1 : 2 * a / 2 = a := by omega
      have e2 : 2 * b / 2 = b := by omega
      rw [e1, e2]
      push_cast
      rw [hb]; ring
  refine ⟨fun F => ?_, fun F => ?_⟩
  · have h := integral_map_equiv (μ := μ) e (fun u : cellU y => F (u : GU σ n))
    rw [key, integral_smul_measure, toReal_enorm, hnorm, Complex.real_smul] at h
    simp only [he] at h
    rw [← h]
    push_cast
    rfl
  · have h := lintegral_map_equiv (μ := μ) (fun u : cellU y => F (u : GU σ n)) e
    rw [key, lintegral_smul_measure, smul_eq_mul] at h
    simp only [he] at h
    exact h.symm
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
    ∀ t : GU σ n, (∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) →
      (∀ F : GU σ n → ℂ, ∫ u : cellU y, F (t⁻¹ * (u : GU σ n) * t) ∂μ =
        (q : ℂ) ^ (-4 * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k))) * ∫ u : cellU y, F (u : GU σ n) ∂μ) ∧
      (∀ F : GU σ n → ENNReal, ∫⁻ u : cellU y, F (t⁻¹ * (u : GU σ n) * t) ∂μ =
        ‖(q : ℂ) ^ (-4 * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k)))‖ₑ * ∫⁻ u : cellU y, F (u : GU σ n) ∂μ) := by
  first | exact @GlobalTheory.WeylCell.WeylUnipotentShell.integral_conj_diag_cellU_last | exact GlobalTheory.WeylCell.WeylUnipotentShell.integral_conj_diag_cellU_last | (intros; apply GlobalTheory.WeylCell.WeylUnipotentShell.integral_conj_diag_cellU_last <;> assumption)
