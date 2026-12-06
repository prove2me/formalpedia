-- Prove2me | solution 1 for GlobalTheory.T.unitary_inverse_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:41:08.743848+00:00
-- url     : https://prove2.me/submissions/c5abd53e-6ef3-48eb-ba8d-2c98f60e21a2

import Mathlib
import Definitions.hex_b7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryInverseReduction
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_92.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryInverseReductionStatement
import Theorems.hex_8a.hex_d8.Thm_Formalism_DoubleCosetMeasures_P_GLRed_relIndex_mul_measure
import Theorems.hex_fd.hex_78.Thm_Formalism_UG_Final_SphericalExistsU
import Theorems.hex_2c.hex_71.Thm_Formalism_UG_P_fIwasawa_iwasawa
import Theorems.hex_84.hex_f1.Thm_Formalism_UG_P_fIwasawa_ordL_mul
import Theorems.hex_7e.hex_9c.Thm_GlobalTheory_BorelUMod_relIndex_unipLat
import Theorems.hex_bc.hex_48.Thm_GlobalTheory_BorelUMod_upLat_mono
import Theorems.hex_41.hex_10.Thm_GlobalTheory_BorelUMod_v_eq_exp
import Theorems.hex_dc.hex_48.Thm_GlobalTheory_CompanionTheory_InvStep_cSimpleU_ne_zero
import Theorems.hex_5e.hex_53.Thm_GlobalTheory_CompanionTheory_InvStep_shift_cell
import Theorems.hex_ac.hex_6d.Thm_GlobalTheory_GKConjScale_coe_mul_le_iff
import Theorems.hex_05.hex_cf.Thm_GlobalTheory_GKConjScale_inv_offdiag
import Theorems.hex_af.hex_13.Thm_GlobalTheory_GKConjScale_v_eq_ofAdd_ordL
import Theorems.hex_ae.hex_6c.Thm_GlobalTheory_LFun_IntPtsUnitary_coe_GLint
import Theorems.hex_d1.hex_1c.Thm_GlobalTheory_LFun_IntPtsUnitary_coe_KU
import Theorems.hex_0f.hex_d6.Thm_GlobalTheory_LFun_IntPtsUnitary_isOpen_isCompact_KU
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_LGrp_mem_borelU_U
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_f4.hex_50.Thm_GlobalTheory_LineUMod_locCompact_secondCountable
import Theorems.hex_e1.hex_b5.Thm_GlobalTheory_SatakeWeyl_mem_KU_iff
import Theorems.hex_22.hex_11.Thm_GlobalTheory_ShellSum_hasSum_shell
import Theorems.hex_09.hex_71.Thm_GlobalTheory_ShellSum_iUnion_shell
import Theorems.hex_24.hex_bd.Thm_GlobalTheory_ShellSum_shellMass_nonneg
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_ShellSum_shell_disjoint
import Theorems.hex_e4.hex_69.Thm_GlobalTheory_ShellU_isOpen_ball
import Theorems.hex_41.hex_38.Thm_GlobalTheory_ShellU_measure_chain
import Theorems.hex_84.hex_81.Thm_GlobalTheory_ShellU_mem_antiBall
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_ShellU_relIndex_antiBall
import Theorems.hex_66.hex_a5.Thm_GlobalTheory_T_chiDeltaU_conj_longSimpleReflection_unitary
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_T_hasSum_cSU_power_differences
import Theorems.hex_a6.hex_0a.Thm_GlobalTheory_T_mem_weylCellUnitaryGroup_longSimpleReflection_iff
import Theorems.hex_cf.hex_b3.Thm_GlobalTheory_T_sphericalVector_value_unitaryRankOne_gindikinKarpelevich
import Theorems.hex_95.hex_53.Thm_GlobalTheory_T_unitaryBorel_eq_diagonal_mul_unipotent
import Theorems.hex_45.hex_c9.Thm_GlobalTheory_T_unitaryRankOne_sphericalIntegrand_diagonal_torus_factor
import Theorems.hex_0a.hex_10.Thm_GlobalTheory_T_unitaryWeylCellShell_isOpenCompactSubgroup
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_T_unitaryWeylSimpleReflection_rev_comm_sq_eq_one
import Theorems.hex_cd.hex_64.Thm_GlobalTheory_WeylCell_IsWeylRep_inv
import Theorems.hex_fc.hex_9f.Thm_GlobalTheory_WeylCell_RankOneUnitary_chiDeltaU_congr
import Theorems.hex_da.hex_07.Thm_GlobalTheory_WeylCell_RankOneUnitary_ordL_of_v_eq
import Theorems.hex_01.hex_f1.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_chiDeltaU_one
import Theorems.hex_e2.hex_f9.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heisM_apply
import Theorems.hex_fd.hex_80.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heisM_mul_opp
import Theorems.hex_39.hex_0c.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heis_inv_val
import Theorems.hex_3f.hex_a7.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heis_val
import Theorems.hex_6e.hex_ba.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_isBorelU_one
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_map_heisM_rev
import Theorems.hex_20.hex_1c.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_mem_KU_of_int
import Theorems.hex_f3.hex_e6.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_monomial_mul_apply
import Theorems.hex_aa.hex_ed.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_inv
import Theorems.hex_34.hex_04.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_monomial_entry
import Theorems.hex_ae.hex_8b.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_v_heisM_le
import Theorems.hex_0b.hex_29.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_v_sq_le
import Theorems.hex_90.hex_e1.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Atone_level_sets
import Theorems.hex_79.hex_38.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_Atone_sums_over_levels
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
import Theorems.hex_e4.hex_fd.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_mem_shellU_iff_depth
import Theorems.hex_26.hex_38.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_shellU_mono
import Theorems.hex_1f.hex_75.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_v_cornerU_conj
import Theorems.hex_d0.hex_d5.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_val_rev_lo_of_last
import Theorems.hex_8a.hex_f5.Thm_GlobalTheory_WeylCell_diagConjU
import Theorems.hex_77.hex_5a.Thm_GlobalTheory_WeylCell_exists_data_U
import Theorems.hex_99.hex_f6.Thm_GlobalTheory_WeylCell_gl_conj_apply_of_offdiag
import Theorems.hex_ac.hex_03.Thm_GlobalTheory_WeylCell_isClosed_cell
import Theorems.hex_77.hex_7e.Thm_GlobalTheory_cellU_rankOne_shape
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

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
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open scoped NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.InvStep
open GlobalTheory.ShellU GlobalTheory.GKConjScale GlobalTheory.UnipShiftU
theorem shell_measure' : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L]
    (ϖ : L) (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q → ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 →
    Even n → ∀ (y : GU σ n), y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ [MeasurableSpace (cellU y)] [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure],
    μ ((KU σ n).subgroupOf (cellU y)) = 1 → ∀ (j : ℤ),
    MeasurableSet {u : cellU y | Valued.v ((((u : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k).rev) ≤
        ((Multiplicative.ofAdd j : Multiplicative ℤ) : WithZero (Multiplicative ℤ))} ∧
    μ {u : cellU y | Valued.v ((((u : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k).rev) ≤
        ((Multiplicative.ofAdd j : Multiplicative ℤ) : WithZero (Multiplicative ℤ))} = (q : ENNReal) ^ j := by
  intro L _ _ _ ϖ σ q hU n k hk hn y hyK hy _ _ μ _ hμ j
  have hidx := relIndex_antiBall hU
  obtain ⟨-, -, -, hv, -, hq2, -⟩ := hU
  have haa : lo k ≠ (lo k).rev := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_rev, Fin.coe_castLE] at this
    have := k.2
    omega
  have hshape := cellU_rankOne_shape L σ n k hk hn y hy
  set a := lo k with ha
  let M : cellU y → Matrix (Fin n) (Fin n) L := fun u => (((u : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
  let c : cellU y → L := fun u => M u a a.rev
  have hstr : ∀ u : cellU y, M u = 1 + Matrix.single a a.rev (c u) := by
    intro u
    ext i l
    rw [Matrix.add_apply, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [Matrix.one_apply_ne haa, zero_add]
    · rw [add_zero]
      exact (hshape u).1 u.2 i l (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)
  have hprod : ∀ b d : L, (1 + Matrix.single a a.rev b) * (1 + Matrix.single a a.rev d) =
      1 + Matrix.single a a.rev (b + d) := by
    intro b d
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.single_mul_single_of_ne _ _ _ _ haa.symm,
      Matrix.single_add]
    simp only [Matrix.one_mul, Matrix.mul_one, add_zero]
    abel
  have hent : ∀ b : L, (1 + Matrix.single a a.rev b : Matrix (Fin n) (Fin n) L) a a.rev = b := by
    intro b
    rw [Matrix.add_apply, Matrix.one_apply_ne haa, Matrix.single_apply_same, zero_add]
  have hM : ∀ u w : cellU y, M (u * w) = M u * M w := fun u w => rfl
  have hmul : ∀ u w : cellU y, c (u * w) = c u + c w := by
    intro u w
    show M (u * w) a a.rev = c u + c w
    rw [hM, hstr u, hstr w, hprod, hent]
  have hone : c 1 = 0 := Matrix.one_apply_ne haa
  have hinv : ∀ u, c u⁻¹ = -c u := fun u => by
    have := hmul u⁻¹ u
    rw [inv_mul_cancel, hone] at this
    linear_combination -this
  have hanti : ∀ u, σ (c u) = -c u := fun u => by
    have := (LGrp.mem_GU_iff σ n _).1 (u : GU σ n).2 a a.rev
    rw [Fin.rev_rev] at this
    rw [← hinv]
    exact this.symm
  have hsurj : ∀ b : L, σ b = -b → ∃ u : cellU y, c u = b := by
    intro b hb
    let g : GL (Fin n) L := ⟨1 + Matrix.single a a.rev b, 1 + Matrix.single a a.rev (-b),
      by rw [hprod]; simp, by rw [hprod]; simp⟩
    have hg : g ∈ GU σ n := by
      rw [LGrp.mem_GU_iff]
      intro i l
      show (1 + Matrix.single a a.rev (-b) : Matrix (Fin n) (Fin n) L) i l =
        σ ((1 + Matrix.single a a.rev b : Matrix (Fin n) (Fin n) L) l.rev i.rev)
      rw [Matrix.add_apply, Matrix.add_apply, map_add, Matrix.one_apply, Matrix.one_apply, Matrix.single_apply,
        Matrix.single_apply, apply_ite σ, apply_ite σ, map_one, map_zero, hb]
      congr 1
      · exact if_congr (by rw [Fin.rev_inj, eq_comm]) rfl rfl
      · refine if_congr ?_ rfl rfl
        rw [Fin.rev_inj, and_comm, Fin.rev_eq_iff]
    refine ⟨⟨⟨g, hg⟩, (hshape _).2 fun i l h => ?_⟩, hent b⟩
    show (1 + Matrix.single a a.rev b : Matrix (Fin n) (Fin n) L) i l = _
    rw [Matrix.add_apply, Matrix.single_apply, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), add_zero]
  let φ : cellU y →* Multiplicative L :=
    { toFun := fun u => Multiplicative.ofAdd (c u)
      map_one' := by simp only [hone]; rfl
      map_mul' := fun u w => by simp only [hmul]; rfl }
  let H : ℤ → Subgroup (cellU y) := fun j => (AddSubgroup.toSubgroup (antiBall σ j)).comap φ
  have memH : ∀ j (u : cellU y), u ∈ H j ↔ Valued.v (c u) ≤ WithZero.exp j := by
    intro j u
    show (c u) ∈ antiBall σ j ↔ _
    rw [mem_antiBall]
    exact ⟨fun h => h.2, fun h => ⟨hanti u, h⟩⟩
  have hset : ∀ j, (H j : Set (cellU y)) = c ⁻¹' {x : L | Valued.v x ≤ WithZero.exp j} :=
    fun j => Set.ext (memH j)
  have hc : Continuous c :=
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem a a.rev
  have hm : ∀ j, MeasurableSet (H j : Set (cellU y)) := fun j => by
    rw [hset]
    exact ((isOpen_ball hv j).preimage hc).measurableSet
  have hle : ∀ j, H j ≤ H (j + 1) := fun j u hu =>
    (memH _ _).2 (((memH _ _).1 hu).trans (WithZero.exp_le_exp.2 (by omega)))
  have hi : ∀ j, (H j).relIndex (H (j + 1)) = q := fun j => by
    show ((AddSubgroup.toSubgroup (antiBall σ j)).comap φ).relIndex
      ((AddSubgroup.toSubgroup (antiBall σ (j + 1))).comap φ) = q
    rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self, AddSubgroup.relIndex_toSubgroup, hidx]
    intro b hb
    obtain ⟨u, hu⟩ := hsurj (Multiplicative.toAdd b) hb.1
    exact ⟨u, congrArg Multiplicative.ofAdd hu⟩
  have hint : ∀ u : cellU y, Valued.v (c u) ≤ 1 → ∀ i l, M u i l ∈ intL L := by
    intro u hu i l
    rw [hstr u, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    refine add_mem ?_ ?_ <;> split_ifs
    · exact one_mem _
    · exact zero_mem _
    · exact hu
    · exact zero_mem _
  have hH0 : H 0 = (KU σ n).subgroupOf (cellU y) := by
    ext u
    rw [memH, WithZero.exp_zero, Subgroup.mem_subgroupOf, ← SetLike.mem_coe, LFun.IntPtsUnitary.coe_KU,
      LFun.IntPtsUnitary.coe_GLint]
    constructor
    · intro h
      exact ⟨hint u h, hint u⁻¹ (by rwa [hinv, Valuation.map_neg])⟩
    · intro h
      exact h.1 a a.rev
  have hfin := measure_chain μ H (q := q) (by omega) hm hle hi (by rw [hH0]; exact hμ) j
  have hmj := hm j
  rw [hset] at hfin hmj
  exact ⟨hmj, hfin⟩
end GlobalTheory.CompanionTheory.InvStep
end
end
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
namespace GlobalTheory
namespace ShellSum
open Function
theorem integral_geom_on_shells {X : Type} [MeasurableSpace X] (μ : Measure X) (q : ℕ) (hq : 2 ≤ q) (a : ℂ)
    (ha : ‖a‖ < 1) (H : ℕ → Set X) (hH : ∀ j, MeasurableSet (H j)) (hmono : Monotone H)
    (hU : ⋃ j, H j = Set.univ) (hμ : ∀ j, μ (H j) = (q : ENNReal) ^ j) (F : X → ℂ)
    (hF0 : ∀ x ∈ H 0, F x = 1) (hF : ∀ j x, x ∈ H (j + 1) → x ∉ H j → F x = (a / q) ^ (j + 1)) :
    Integrable F μ ∧ ∫ x, F x ∂μ = cSL q a ∧ ∫⁻ x, ‖F x‖ₑ ∂μ = ‖cSL q ((‖a‖ : ℝ) : ℂ)‖ₑ := by
  set S := shell H with hSdef
  have hSm : ∀ j, MeasurableSet (S j) := by
    intro j; cases j with
    | zero => exact hH 0
    | succ j => exact (hH _).diff (hH _)
  have hSd : Pairwise (Disjoint on S) := shell_disjoint hmono
  have hSU : ⋃ j, S j = Set.univ := iUnion_shell hmono hU
  have hSF : ∀ j, ∀ x ∈ S j, F x = shellVal q a j := by
    intro j x hx; cases j with
    | zero => exact hF0 x hx
    | succ j => exact hF j x hx.1 hx.2
  have hSμ : ∀ j, μ (S j) = ENNReal.ofReal (shellMass q j) := by
    intro j; cases j with
    | zero => simp [hSdef, shell, shellMass, hμ]
    | succ j =>
      show μ (H (j + 1) \ H j) = _
      rw [measure_diff (hmono (Nat.le_succ j)) (hH j).nullMeasurableSet
          (by rw [hμ]; exact ENNReal.pow_ne_top (by simp)),
        hμ, hμ, shellMass, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  have hSr : ∀ j, μ.real (S j) = shellMass q j := by
    intro j; rw [Measure.real, hSμ, ENNReal.toReal_ofReal (shellMass_nonneg q hq j)]
  have hmeas : AEStronglyMeasurable F μ := by
    rw [← Measure.restrict_univ (μ := μ), ← hSU, aestronglyMeasurable_iUnion_iff]
    intro j
    refine (aestronglyMeasurable_const (b := shellVal q a j)).congr ?_
    filter_upwards [ae_restrict_mem (hSm j)] with x hx
    exact (hSF j x hx).symm
  set s : ℝ := (1 - (q : ℝ)⁻¹ * ‖a‖) / (1 - ‖a‖) with hsdef
  have hq1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hs0 : 0 ≤ s := by
    apply div_nonneg
    · have : (q : ℝ)⁻¹ * ‖a‖ ≤ 1 := mul_le_one₀ hq1 (norm_nonneg a) ha.le
      linarith
    · linarith
  have hsC : ((s : ℝ) : ℂ) = cSL q ((‖a‖ : ℝ) : ℂ) := by
    rw [hsdef]; unfold cSL; push_cast; ring
  have hreal : HasSum (fun j => ‖shellVal q a j‖ * shellMass q j) s := by
    have e : (fun j => ((‖shellVal q a j‖ * shellMass q j : ℝ) : ℂ)) =
        fun j => shellVal q ((‖a‖ : ℝ) : ℂ) j * (shellMass q j : ℂ) := by
      funext j
      cases j with
      | zero => simp [shellVal]
      | succ j => simp [shellVal, norm_pow, norm_div]
    refine Complex.hasSum_ofReal.1 ?_
    show HasSum (fun j => ((‖shellVal q a j‖ * shellMass q j : ℝ) : ℂ)) ((s : ℝ) : ℂ)
    rw [e, hsC]
    exact hasSum_shell q hq ((‖a‖ : ℝ) : ℂ) (by simpa using ha)
  have hL : ∫⁻ x, ‖F x‖ₑ ∂μ = ‖cSL q ((‖a‖ : ℝ) : ℂ)‖ₑ := by
    rw [← setLIntegral_univ, ← hSU, lintegral_iUnion hSm hSd]
    have hterm : ∀ j, ∫⁻ x in S j, ‖F x‖ₑ ∂μ = ENNReal.ofReal (‖shellVal q a j‖ * shellMass q j) := by
      intro j
      rw [setLIntegral_congr_fun (hSm j) (fun x hx => by rw [hSF j x hx]), setLIntegral_const, hSμ,
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (norm_nonneg _) (shellMass_nonneg q hq j))
      hreal.summable, hreal.tsum_eq, ← hsC, ← ofReal_norm_eq_enorm, Complex.norm_real,
      Real.norm_of_nonneg hs0]
  have hint : Integrable F μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, hL]
    exact enorm_lt_top
  refine ⟨hint, ?_, hL⟩
  have h1 := hasSum_integral_iUnion hSm hSd hint.integrableOn
  rw [hSU, Measure.restrict_univ] at h1
  refine h1.unique ?_
  have e3 : (fun n => ∫ x in S n, F x ∂μ) = fun j => shellVal q a j * (shellMass q j : ℂ) := by
    funext j
    rw [setIntegral_congr_fun (hSm j) (fun x hx => hSF j x hx), setIntegral_const, hSr, Complex.real_smul,
      mul_comm]
  rw [e3]
  exact hasSum_shell q hq a ha
end ShellSum
end GlobalTheory
end
end
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
namespace GlobalTheory
theorem integral_geometric_shells : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (q : ℕ), 2 ≤ q →
    ∀ (a : ℂ), ‖a‖ < 1 →
    ∀ (H : ℕ → Set X), (∀ j, MeasurableSet (H j)) → Monotone H → ⋃ j, H j = Set.univ →
    (∀ j, μ (H j) = (q : ENNReal) ^ j) → ∀ (F : X → ℂ), (∀ x ∈ H 0, F x = 1) →
    (∀ j x, x ∈ H (j + 1) → x ∉ H j → F x = (a / q) ^ (j + 1)) →
    Integrable F μ ∧ ∫ x, F x ∂μ = cSL q a ∧ ∫⁻ x, ‖F x‖ₑ ∂μ = ‖cSL q ((‖a‖ : ℝ) : ℂ)‖ₑ :=
  fun μ q hq a ha H hH hmono hU hμ F hF0 hF =>
    ShellSum.integral_geom_on_shells μ q hq a ha H hH hmono hU hμ F hF0 hF
end GlobalTheory
end
end
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.integral_eq_rankOneFactorSL2_of_geometric_on_shells : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (q : ℕ), 2 ≤ q → ∀ (a : ℂ), ‖a‖ < 1 →
    ∀ (H : ℕ → Set X), (∀ j, MeasurableSet (H j)) → Monotone H → ⋃ j, H j = Set.univ →
    (∀ j, μ (H j) = (q : ENNReal) ^ j) → ∀ (F : X → ℂ), (∀ x ∈ H 0, F x = 1) →
    (∀ j x, x ∈ H (j + 1) → x ∉ H j → F x = (a / q) ^ (j + 1)) →
    Integrable F μ ∧ ∫ x, F x ∂μ = cSL q a ∧ ∫⁻ x, ‖F x‖ₑ ∂μ = ‖cSL q ((‖a‖ : ℝ) : ℂ)‖ₑ := by
  first | exact @GlobalTheory.integral_geometric_shells | exact GlobalTheory.integral_geometric_shells | (intros; apply GlobalTheory.integral_geometric_shells <;> assumption)
end
section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
namespace GlobalTheory.CompanionTheory.InvStep
section Cell
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q n : ℕ}
theorem spherical_even (h : IsUnramInv ϖ σ q) (k : Fin (n / 2)) (hk : ¬ k.val + 1 < n / 2) (hn : Even n) (y : GU σ n)
    (hyK : y ∈ KU σ n) (hy : IsWeylRep (simpleU k) (y : GL (Fin n) L)) [MeasurableSpace (cellU y)]
    [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure] (hμ : μ ((KU σ n).subgroupOf (cellU y)) = 1)
    (α : Fin (n / 2) → ℂˣ) (hαk : ‖(α k : ℂ)‖ < 1) (φ : GU σ n → ℂ) (hφ : IsSphericalU q (fun i => (α i : ℂ)) φ)
    (hφ1 : φ 1 = 1) :
    Integrable (fun u : cellU y => φ (y⁻¹ * u)) μ ∧ ∫ u : cellU y, φ (y⁻¹ * u) ∂μ = cSimpleU q k α := by
  have hq2 : 2 ≤ q := h.2.2.2.2.2.1
  let H : ℕ → Set (cellU y) := fun j => {u : cellU y |
    Valued.v ((((u : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k).rev) ≤
      ((Multiplicative.ofAdd (j : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}
  have hHm : ∀ j, MeasurableSet (H j) := fun j => (shell_measure' L ϖ σ q h n k hk hn y hyK hy μ hμ j).1
  have hHμ : ∀ j, μ (H j) = (q : ENNReal) ^ j := fun j => by
    have := (shell_measure' L ϖ σ q h n k hk hn y hyK hy μ hμ j).2
    rw [zpow_natCast] at this; exact this
  have hmono : Monotone H := by
    intro i j hij u hu
    simp only [H, Set.mem_setOf_eq] at hu ⊢
    exact le_trans hu (WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (by exact_mod_cast hij)))
  have hcov : ⋃ j, H j = Set.univ := by
    refine Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 ?_
    show ∃ j : ℕ, Valued.v ((((u : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k).rev) ≤ _
    induction Valued.v ((((u : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k).rev)
      using WithZero.recZeroCoe with
    | zero => exact ⟨0, zero_le'⟩
    | coe a =>
      refine ⟨(Multiplicative.toAdd a).toNat, WithZero.coe_le_coe.2 ?_⟩
      show Multiplicative.toAdd a ≤ ((Multiplicative.toAdd a).toNat : ℤ)
      exact Int.self_le_toNat _
  have hshape : ∀ u : cellU y, ∀ i j, ¬ (i = lo k ∧ j = (lo k).rev) →
      ((((u : GU σ n)) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = (1 : Matrix (Fin n) (Fin n) L) i j :=
    fun u => (GlobalTheory.T.mem_weylCellUnitaryGroup_longSimpleReflection_iff L σ n k hk hn y hy u).1 u.2
  have hval := fun u : cellU y =>
    GlobalTheory.T.sphericalVector_value_unitaryRankOne_gindikinKarpelevich L ϖ σ q h n k hk hn (fun i => (α i : ℂ)) φ hφ hφ1 y hyK hy u (hshape u)
  have hF0 : ∀ x ∈ H 0, φ (y⁻¹ * x) = 1 := by
    intro x hx
    rw [hval x, if_pos]
    simpa [H] using hx
  have hF : ∀ j x, x ∈ H (j + 1) → x ∉ H j → φ (y⁻¹ * x) = ((α k : ℂ) / q) ^ (j + 1) := by
    intro j x hx1 hx0
    have hv : Valued.v ((((x : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k).rev) =
        ((Multiplicative.ofAdd (((j + 1 : ℕ)) : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      simp only [H, Set.mem_setOf_eq, not_le] at hx1 hx0
      revert hx1 hx0
      induction Valued.v ((((x : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k).rev)
        using WithZero.recZeroCoe with
      | zero => intro _ h0; exact absurd h0 (not_lt.2 zero_le')
      | coe a =>
        intro h1 h0
        have h1' : Multiplicative.toAdd a ≤ ((j + 1 : ℕ) : ℤ) := WithZero.coe_le_coe.1 h1
        have h0' : (j : ℤ) < Multiplicative.toAdd a := WithZero.coe_lt_coe.1 h0
        congr 1
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        push_cast at h1' ⊢
        omega
    have hord := GlobalTheory.WeylCell.RankOneUnitary.ordL_of_v_eq _ _ hv
    have hnot : ¬ Valued.v ((((x : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k).rev) ≤ 1 := by
      rw [hv, ← WithZero.coe_one, WithZero.coe_le_coe]
      show ¬ (((j + 1 : ℕ) : ℤ) ≤ 0)
      omega
    rw [hval x, if_neg hnot, hord, neg_neg, zpow_natCast, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
  obtain ⟨hInt1, hI1, -⟩ := GlobalTheory.T.integral_eq_rankOneFactorSL2_of_geometric_on_shells μ q hq2 (α k : ℂ) hαk H hHm hmono hcov hHμ (fun x => φ (y⁻¹ * x)) hF0 hF
  refine ⟨hInt1, ?_⟩
  rw [hI1]
  simp [cSimpleU, hk, hn]
end Cell
end GlobalTheory.CompanionTheory.InvStep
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
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory.WeylCell.WeylUnipotentShell.Atone
theorem _root_.GlobalTheory.WeylCell.WeylUnipotentShell.integral_depth_cell : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ [MeasurableSpace (cellU y)] [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure],
      μ ((KU σ n).subgroupOf (cellU y)) = 1 →
    ∀ z : ℂ, ‖z‖ < 1 →
      Integrable (fun u : cellU y => (z / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n)) μ ∧
      ∫ u : cellU y, (z / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n) ∂μ = cSU q z ∧
      ∫⁻ u : cellU y, ‖(z / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n)‖ₑ ∂μ = ‖cSU q ((‖z‖ : ℝ) : ℂ)‖ₑ := by
  intro L _ _ _ ϖ σ q hq n k hk hn y hy hwy _ _ μ _ hμ z hz
  have q2 : 2 ≤ q := hq.2.2.2.2.2.1
  have hsh := GlobalTheory.T.unitaryWeylCellShell_isOpenCompactSubgroup L ϖ σ q hq n k hk hn y hy hwy
  have hvol := GlobalTheory.T.haar_measure_weyl_cell_odd_unitary L ϖ σ q hq n k hk hn y hy hwy μ hμ
  let f : cellU y → ℕ := fun u => depthU k (u : GU σ n)
  let V : ℕ → ℝ := fun j => (q : ℝ) ^ (j + 2 * (j / 2))
  have hV0 : ∀ j, 0 ≤ V j := fun j => by positivity
  have hlev : ∀ j : ℕ, {u : cellU y | f u ≤ j} = shellU k y j := by
    intro j; ext u; exact (mem_shellU_iff_depth k y j u).symm
  have hmeas : ∀ j : ℕ, MeasurableSet {u : cellU y | f u ≤ j} := fun j => by
    rw [hlev]; exact (hsh.1 j).1.measurableSet
  have hV : ∀ j : ℕ, μ {u : cellU y | f u ≤ j} = ENNReal.ofReal (V j) := fun j => by
    rw [hlev, hvol j, ENNReal.ofReal_pow (Nat.cast_nonneg q), ENNReal.ofReal_natCast]
  obtain ⟨hf, hlv⟩ := level_sets μ f V hmeas hV hV0
  let w : ℕ → ℝ := fun j => V j - if j = 0 then 0 else V (j - 1)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    simp only [w, V]
    split_ifs with h
    · simp only [sub_zero]; positivity
    · rw [sub_nonneg]; exact pow_le_pow_right₀ hq1 (by omega)
  have hwc : ∀ j : ℕ, ((w j : ℝ) : ℂ) = (q : ℂ) ^ (j + 2 * (j / 2)) -
      (if j = 0 then 0 else (q : ℂ) ^ (j - 1 + 2 * ((j - 1) / 2))) := fun j => by
    simp only [w, V]; split_ifs <;> push_cast <;> rfl
  let c : ℕ → ℂ := fun j => (z / (q : ℂ) ^ 2) ^ j
  have hs : HasSum (fun j => c j * (w j : ℂ)) (cSU q z) := by
    simp only [c, hwc]; exact GlobalTheory.T.hasSum_cSU_power_differences q q2 z hz
  have hz' : ‖((‖z‖ : ℝ) : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]; exact hz
  have hs' := GlobalTheory.T.hasSum_cSU_power_differences q q2 _ hz'
  have hterm : ∀ j : ℕ, (((‖z‖ : ℝ) : ℂ) / (q : ℂ) ^ 2) ^ j *
      ((q : ℂ) ^ (j + 2 * (j / 2)) - (if j = 0 then 0 else (q : ℂ) ^ (j - 1 + 2 * ((j - 1) / 2)))) =
      ((‖c j‖ * w j : ℝ) : ℂ) := fun j => by
    rw [← hwc]; simp only [c, norm_pow, norm_div, Complex.norm_natCast]; push_cast; rfl
  simp only [hterm] at hs'
  have hsum : Summable (fun j => ‖c j‖ * w j) := Complex.summable_ofReal.1 hs'.summable
  have hr := hsum.hasSum
  have heq : cSU q ((‖z‖ : ℝ) : ℂ) = ((∑' j, ‖c j‖ * w j : ℝ) : ℂ) :=
    hs'.unique (Complex.hasSum_ofReal.2 hr)
  obtain ⟨h1, h2, h3⟩ := sums_over_levels μ f hf w hw0 hlv c _ hs _ hr
  refine ⟨h2, h3, ?_⟩
  rw [h1, heq, ← ofReal_norm_eq_enorm, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (hw0 j))]
end
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.integral_depth_power_lastSimpleReflectionCell : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ [MeasurableSpace (cellU y)] [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure],
      μ ((KU σ n).subgroupOf (cellU y)) = 1 →
    ∀ z : ℂ, ‖z‖ < 1 →
      Integrable (fun u : cellU y => (z / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n)) μ ∧
      ∫ u : cellU y, (z / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n) ∂μ = cSU q z ∧
      ∫⁻ u : cellU y, ‖(z / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n)‖ₑ ∂μ = ‖cSU q ((‖z‖ : ℝ) : ℂ)‖ₑ := by
  first | exact @GlobalTheory.WeylCell.WeylUnipotentShell.integral_depth_cell | exact GlobalTheory.WeylCell.WeylUnipotentShell.integral_depth_cell | (intros; apply GlobalTheory.WeylCell.WeylUnipotentShell.integral_depth_cell <;> assumption)
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
namespace GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
theorem heis_mem_GU_iff (σ : L →+* L) {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hr : i.rev = k) (hj : j.rev = j) (p q r : L) :
    Heisenberg₂ hij hjk hik p q r ∈ GU σ n ↔ σ q = -p ∧ σ p = -q ∧ σ r = p * q - r := by
  rw [GlobalTheory.LGrp.mem_GU_iff]
  simp only [heis_inv_val, heis_val, map_heisM_rev σ hr hj]
  constructor
  · intro h
    have h1 := h i j
    have h2 := h j k
    have h3 := h i k
    simp [heisM_apply, hij, hjk, hik, hij.symm, hjk.symm, hik.symm] at h1 h2 h3
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩ s t
    rw [h1, h2, h3]
end GlobalTheory.WeylCell.U21HeisenbergElement
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
namespace GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
theorem value_point : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ (α : Fin (n / 2) → ℂ) (φ : GU σ n → ℂ), IsSphericalU q α φ → φ 1 = 1 →
    ∀ u : cellU y, φ (y⁻¹ * (u : GU σ n)) = (α k / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n) := by
  intro L _ _ _ ϖ σ q hq n k hk hn y hy hyw α φ hφ hφ1 u0
  obtain ⟨u, hu0⟩ := u0
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := (mem_cellU_last_iff L ϖ σ q hq n k hk hn y hy hyw u).1 hu0
  obtain ⟨hσσ, hσ, -⟩ := hq
  have hn2 : n = 2 * k.val + 3 := by
    have h2 := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hn)
    have := k.isLt
    omega
  show φ (y⁻¹ * u) = (α k / (q : ℂ) ^ 2) ^ depthU k u
  unfold depthU cornerU
  have hs : simpleU k = Equiv.swap (lo k) (lo k).rev := by unfold simpleU; rw [if_neg hk]
  set a : Fin n := lo k with ha
  set a' : Fin n := a.rev with ha'
  have hav : a.val = k.val := rfl
  have ha'v : a'.val = k.val + 2 := by rw [ha', Fin.val_rev]; omega
  obtain ⟨m, hmv⟩ : ∃ m : Fin n, m.val = k.val + 1 := ⟨⟨k.val + 1, by omega⟩, rfl⟩
  have haa' : a ≠ a' := fun h => by have := congrArg Fin.val h; omega
  have ham : a ≠ m := fun h => by have := congrArg Fin.val h; omega
  have hma' : m ≠ a' := fun h => by have := congrArg Fin.val h; omega
  have hra : a'.rev = a := by rw [ha', Fin.rev_rev]
  have hrm : m.rev = m := Fin.ext (by rw [Fin.val_rev]; omega)
  set b := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a m with hb
  set d := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) m a' with hd
  set c := ((u : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a' with hc
  have hU : (u : GL (Fin n) L) = Heisenberg₂ ham hma' haa' b d c := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [heis_val, heisM_apply]
    by_cases h1 : a = i ∧ m = j
    · obtain ⟨rfl, rfl⟩ := h1
      simp [ham, ham.symm, hma'.symm, hb]
    by_cases h2 : m = i ∧ a' = j
    · obtain ⟨rfl, rfl⟩ := h2
      simp [ham, hma', hd]
    by_cases h3 : a = i ∧ a' = j
    · obtain ⟨rfl, rfl⟩ := h3
      simp [ham.symm, hma', haa', hc]
    rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero, add_zero]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg h.ne]
      refine hu3 i j h ?_
      simp only [Fin.lt_iff_val_lt_val, Fin.ext_iff] at h h1 h2 h3 ⊢
      omega
    · rw [if_pos rfl]; exact hu2 i
    · rw [if_neg h.ne']; exact hu1 i j h
  obtain ⟨hσd, hσb, hσc⟩ := (heis_mem_GU_iff σ ham hma' haa' ha'.symm hrm b d c).1 (hU ▸ u.2)
  obtain ⟨hvd, hvb⟩ := v_sq_le hσ hσb hσc
  clear_value b d c
  by_cases hv : Valued.v c ≤ 1
  · have hb1 : Valued.v b ≤ 1 := by
      by_contra h
      push Not at h
      exact absurd (hvb.trans hv) (not_le.2 (one_lt_mul'' h h))
    have huK : u ∈ KU σ n := mem_KU_of_int hσ u fun s t => by
      rw [hU, heis_val]; exact v_heisM_le _ _ _ hb1 (hvd ▸ hb1) hv s t
    have h := hφ 1 1 (y⁻¹ * u) (isBorelU_one σ n) (mul_mem (inv_mem hy) huK)
    rw [one_mul, one_mul] at h
    have h0 : (-ordL c).toNat = 0 := by
      by_cases h0 : c = 0
      · rw [h0]; simp [ordL]
      · rw [GlobalTheory.BorelUMod.v_eq_exp h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv
        omega
    rw [h, chiDeltaU_one, hφ1, one_mul, h0, pow_zero]
  push Not at hv
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hv; exact not_lt_of_ge zero_le' hv
  have he0 : σ c ≠ 0 := (map_ne_zero σ).2 hc0
  have hvc0 : Valued.v c ≠ 0 := (map_ne_zero _).2 hc0
  have hbc : Valued.v b ≤ Valued.v c := by
    rcases le_total (Valued.v b) 1 with h | h
    · exact h.trans hv.le
    · exact (le_mul_of_one_le_left' h).trans hvb
  have hℓ : Heisenberg₂ hma'.symm ham.symm haa'.symm (-b / c) (-d / σ c) (σ c)⁻¹ ∈ GU σ n := by
    rw [heis_mem_GU_iff σ _ _ _ hra hrm]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_div₀, map_neg, hσd, hσσ]; ring
    · rw [map_div₀, map_neg, hσb]; ring
    · rw [map_inv₀, hσσ]
      field_simp
      linear_combination hσc
  let κ : GU σ n := ⟨_, hℓ⟩
  have hκ : κ ∈ KU σ n := mem_KU_of_int hσ κ fun s t => by
    refine v_heisM_le _ _ _ ?_ ?_ ?_ s t
    · rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ hbc zero_le'
    · rw [map_div₀, Valuation.map_neg, hσ, hvd]; exact div_le_one_of_le₀ hbc zero_le'
    · rw [map_inv₀, hσ]; exact inv_le_one_of_one_le₀ hv.le
  set Pb : GU σ n := y⁻¹ * u * κ with hPb
  have e : Pb * 1 * κ⁻¹ = y⁻¹ * u := by rw [hPb]; group
  have hyK : (y : GL (Fin n) L) ∈ GLint (Fin n) (intL L) := hy.2
  have hyiw := IsWeylRep.inv hyw
  set M : Matrix (Fin n) (Fin n) L := heisM a m a' b d c * heisM a' m a (-b / c) (-d / σ c) (σ c)⁻¹ with hMdef
  have hM := heisM_mul_opp ham hma' haa' b d c (-b / c) (-d / σ c) (σ c)⁻¹
    (by field_simp; linear_combination hσc) (by field_simp; ring) (by field_simp; ring)
  rw [← hMdef] at hM
  have hP : ∀ i j, (((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j =
      (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i) *
        M (Equiv.swap a a' i) j := by
    intro i j
    have : (((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
        (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * M := by
      rw [hPb, hMdef, ← heis_val ham hma' haa' b d c, ← heis_val hma'.symm ham.symm haa'.symm, ← hU]
      simp [Matrix.mul_assoc, κ]
    rw [this, monomial_mul_apply hyiw, inv_inv, hs]
  have hunit : ∀ i, (((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i) ≠ 0 ∧
      ordL ((((y : GL (Fin n) L)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i (Equiv.swap a a' i)) = 0 :=
    fun i => by
      have := ordL_monomial_entry hyiw (inv_mem hyK) i
      rwa [inv_inv, hs] at this
  clear_value M
  have hB : IsBorelU Pb := by
    intro i j hji
    have hj : j.val < i.val := hji
    rw [hP, hM]
    apply mul_eq_zero_of_right
    have n1 : ∀ s t : Fin n, s.val ≠ t.val → ¬ s = t := fun s t h e => h (congrArg Fin.val e)
    by_cases h1 : i = a
    · rw [h1] at hj
      rw [h1, Equiv.swap_apply_left]
      simp [n1 a' j (by omega), n1 a j (by omega), n1 m j (by omega)]
    by_cases h2 : i = a'
    · rw [h2] at hj
      rw [h2, Equiv.swap_apply_right]
      simp [n1 a' j (by omega), ham.symm, haa'.symm]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    by_cases h3 : i = m
    · rw [h3] at hj
      rw [h3]
      simp [n1 a' j (by omega), n1 m j (by omega), ham, hma'.symm]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, n1 i j (by omega)]
  rw [← e, hφ Pb 1 κ⁻¹ hB (inv_mem hκ), hφ1, mul_one]
  have hdiag : ∀ i : Fin n, i.val < k.val →
      ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) = 0 := by
    intro i hi
    have h1 : a ≠ i := fun h => by have := congrArg Fin.val h; omega
    have h2 : a' ≠ i := fun h => by have := congrArg Fin.val h; omega
    have h3 : m ≠ i := fun h => by have := congrArg Fin.val h; omega
    have := (hunit i).2
    rw [hP, hM]
    rw [Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm] at this ⊢
    simpa [h1, h2, h3] using this
  have hdiag_a : ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a) = -ordL c := by
    obtain ⟨h1, h2⟩ := hunit a
    have h3 : M (Equiv.swap a a' a) a = (σ c)⁻¹ := by
      rw [Equiv.swap_apply_left, hM]
      simp [haa', haa'.symm, ham.symm, hma']
    have h4 : ordL (σ c) = ordL c := by simp only [ordL, hσ]
    rw [hP, h3, P.fIwasawa_ordL_mul _ _ h1 (inv_ne_zero he0), h2, ordL_inv he0, zero_add, h4]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, -ordL c = D := by
    rw [GlobalTheory.BorelUMod.v_eq_exp hc0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv
    exact Int.eq_ofNat_of_zero_le hv.le
  unfold chiDeltaU
  rw [Finset.prod_eq_single k]
  · rw [dif_pos (by omega)]
    show α k ^ ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a) *
        (q : ℂ) ^ (-(ordL ((((Pb : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a)) *
          ((n : ℤ) - 1 - 2 * (k.val : ℤ))) = _
    have e3 : -(D : ℤ) * ((n : ℤ) - 1 - 2 * (k.val : ℤ)) = -((2 * D : ℕ) : ℤ) := by
      rw [show (n : ℤ) - 1 - 2 * (k.val : ℤ) = 2 by omega]; push_cast; ring
    rw [hdiag_a, hD, e3, Int.toNat_natCast, zpow_neg, zpow_natCast, zpow_natCast, div_pow, ← pow_mul, div_eq_mul_inv]
  · intro i _ hik
    have hi : i.val < k.val := by
      have : i.val ≠ k.val := fun h => hik (Fin.ext h)
      omega
    rw [dif_pos (by omega), hdiag _ hi]
    simp
  · simp
end GlobalTheory.WeylCell.U21HeisenbergElement
end
end
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitaryThreeRankOne_sphericalVector_cell_value : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q →
    ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 → ¬ Even n →
    ∀ y : GU σ n, y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ (α : Fin (n / 2) → ℂ) (φ : GU σ n → ℂ), IsSphericalU q α φ → φ 1 = 1 →
    ∀ u : cellU y, φ (y⁻¹ * (u : GU σ n)) = (α k / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n) := by
  first | exact @GlobalTheory.WeylCell.U21HeisenbergElement.value_point | exact GlobalTheory.WeylCell.U21HeisenbergElement.value_point | (intros; apply GlobalTheory.WeylCell.U21HeisenbergElement.value_point <;> assumption)
end
section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
namespace GlobalTheory.CompanionTheory.InvStep
section Cell
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q n : ℕ}
theorem spherical_cell (h : IsUnramInv ϖ σ q) (k : Fin (n / 2)) (hk : ¬ k.val + 1 < n / 2) (y : GU σ n)
    (hyK : y ∈ KU σ n) (hy : IsWeylRep (simpleU k) (y : GL (Fin n) L)) [MeasurableSpace (cellU y)]
    [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure] (hμ : μ ((KU σ n).subgroupOf (cellU y)) = 1)
    (α : Fin (n / 2) → ℂˣ) (hαk : ‖(α k : ℂ)‖ < 1) (φ : GU σ n → ℂ) (hφ : IsSphericalU q (fun i => (α i : ℂ)) φ)
    (hφ1 : φ 1 = 1) :
    Integrable (fun u : cellU y => φ (y⁻¹ * u)) μ ∧ ∫ u : cellU y, φ (y⁻¹ * u) ∂μ = cSimpleU q k α := by
  by_cases hn : Even n
  · exact spherical_even h k hk hn y hyK hy μ hμ α hαk φ hφ hφ1
  · have hA := GlobalTheory.T.integral_depth_power_lastSimpleReflectionCell L ϖ σ q h n k hk hn y hyK hy μ hμ (α k) hαk
    have hpt : ∀ u : cellU y, φ (y⁻¹ * (u : GU σ n)) = ((α k : ℂ) / (q : ℂ) ^ 2) ^ depthU k (u : GU σ n) :=
      GlobalTheory.T.unitaryThreeRankOne_sphericalVector_cell_value L ϖ σ q h n k hk hn y hyK hy (fun i => (α i : ℂ)) φ hφ hφ1
    simp_rw [hpt]
    refine ⟨hA.1, ?_⟩
    rw [hA.2.1]
    simp [cSimpleU, hk, hn]
end Cell
end GlobalTheory.CompanionTheory.InvStep
end
end
section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
namespace GlobalTheory.CompanionTheory.InvStep
section Cell
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q n : ℕ}
theorem integrable_cell (h : IsUnramInv ϖ σ q) (k : Fin (n / 2)) (hk : ¬ k.val + 1 < n / 2) (y : GU σ n)
    (hyK : y ∈ KU σ n) (hy : IsWeylRep (simpleU k) (y : GL (Fin n) L)) [MeasurableSpace (cellU y)]
    [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure] (hμ : μ ((KU σ n).subgroupOf (cellU y)) = 1)
    (α : Fin (n / 2) → ℂˣ) (hαk : ‖(α k : ℂ)‖ < 1) (ψ : GU σ n → ℂ)
    (hψ : ∀ b g : GU σ n, IsBorelU b → ψ (b * g) = chiDeltaU q (fun i => (α i : ℂ)) b * ψ g)
    (S : Set (GU σ n)) (hS : IsOpen S) (h1 : (1 : GU σ n) ∈ S) (hinv : ∀ g ∈ S, ∀ x, ψ (x * g) = ψ x) :
    Integrable (fun u : cellU y => ψ (y⁻¹ * u)) μ := by
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun g => by
    have hO : IsOpen ((fun x => g⁻¹ * x) ⁻¹' S) := hS.preimage (continuous_const.mul continuous_id)
    have hg : g ∈ (fun x => g⁻¹ * x) ⁻¹' S := by simpa using h1
    refine (tendsto_const_nhds (x := ψ g)).congr' (Filter.eventually_of_mem (hO.mem_nhds hg) fun x hx => ?_)
    have := hinv _ hx g
    rw [mul_inv_cancel_left] at this
    exact this.symm
  obtain ⟨-, hKc⟩ := GlobalTheory.LFun.IntPtsUnitary.isOpen_isCompact_KU L ϖ σ q n h
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨Φ, hΦ, hΦ1, -⟩ := Formalism.UG.Final.SphericalExistsU L ϖ σ q n (n / 2) h (by omega) (by omega)
    (fun i => (α i : ℂ)) fun i => (α i).ne_zero
  obtain ⟨hI, -⟩ := spherical_cell h k hk y hyK hy μ hμ α hαk Φ hΦ hΦ1
  have hb : ∀ g, ‖ψ g‖ ≤ max C 0 * ‖Φ g‖ := by
    intro g
    obtain ⟨b, κ, hb, hκ, rfl⟩ := Formalism.UG.P.fIwasawa_iwasawa σ h.1 h.2.1 g
    have e2 := hΦ b 1 κ hb hκ
    rw [mul_one, hΦ1, mul_one] at e2
    rw [hψ b κ hb, e2, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC κ hκ).trans (le_max_left _ _)) (norm_nonneg _)
  refine (hI.norm.const_mul (max C 0)).mono'
    (hcont.comp (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => hb _)
end Cell
end GlobalTheory.CompanionTheory.InvStep
end
end
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open scoped NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.InvStep
open GlobalTheory.ShellU GlobalTheory.GKConjScale GlobalTheory.UnipShiftU
theorem conjScale' : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L]
    (ϖ : L) (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q → ∀ (n : ℕ) (k : Fin (n / 2)), ¬ k.val + 1 < n / 2 →
    Even n → ∀ (y : GU σ n), y ∈ KU σ n → IsWeylRep (simpleU k) (y : GL (Fin n) L) →
    ∀ [MeasurableSpace (cellU y)] [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure],
    μ ((KU σ n).subgroupOf (cellU y)) = 1 → ∀ (t : GU σ n),
    (∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) →
    (∀ F : GU σ n → ℂ, ∫ u : cellU y, F (t⁻¹ * u * t) ∂μ =
        (q : ℂ) ^ (-2 * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k))) *
          ∫ u : cellU y, F u ∂μ) ∧
    ∀ F : GU σ n → ENNReal, ∫⁻ u : cellU y, F (t⁻¹ * u * t) ∂μ =
        (q : ENNReal) ^ (-2 * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k))) *
          ∫⁻ u : cellU y, F u ∂μ := by
  intro L _ _ _ ϖ σ q hU n k hk hn y hyK hy _ _ μ _ hμ t ht
  haveI : SecondCountableTopology L := (GlobalTheory.LineUMod.locCompact_secondCountable hU).2
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) L) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → L))
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) L)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) L)).symm.secondCountableTopology
  haveI : SecondCountableTopology (GL (Fin n) L) := Units.isEmbedding_embedProduct.secondCountableTopology
  haveI : SecondCountableTopology (GU σ n) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SecondCountableTopology (cellU y) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨hKo, hKc⟩ := GlobalTheory.LFun.IntPtsUnitary.isOpen_isCompact_KU L ϖ σ q n hU
  haveI : LocallyCompactSpace (cellU y) := by
    have hN : IsClosed (cellU y : Set (GU σ n)) := (isClosed_cell _).preimage continuous_subtype_val
    have h1 : IsOpen ((KU σ n).subgroupOf (cellU y) : Set (cellU y)) := hKo.preimage continuous_subtype_val
    have h2 : IsCompact ((KU σ n).subgroupOf (cellU y) : Set (cellU y)) :=
      hN.isClosedEmbedding_subtypeVal.isCompact_preimage hKc
    exact h2.locallyCompactSpace_of_mem_nhds_of_group (h1.mem_nhds (one_mem _))
  have htinv := inv_offdiag t ht
  have hdc := (GlobalTheory.WeylCell.diagConjU L σ n y _ hy t ht).2
  have hdc' := (GlobalTheory.WeylCell.diagConjU L σ n y _ hy t⁻¹ htinv).2
  let c : cellU y ≃* cellU y :=
    { toFun := fun u => ⟨t⁻¹ * u * t, hdc u u.2⟩
      invFun := fun u => ⟨t * u * t⁻¹, by simpa using hdc' u u.2⟩
      left_inv := fun u => Subtype.ext (by simp [mul_assoc])
      right_inv := fun u => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have hc : Continuous c :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hc' : Continuous c.symm :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  haveI : (μ.map c).IsHaarMeasure := MulEquiv.isHaarMeasure_map μ c hc hc'
  have hE : MeasurableEmbedding c := (Homeomorph.mk c.toEquiv hc hc').measurableEmbedding

  set T : Matrix (Fin n) (Fin n) L := ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) with hTd
  set a : Fin n := lo k with ha
  set r : ℤ := ordL (T a a) with hr
  have hσv : ∀ x, Valued.v (σ x) = Valued.v x := hU.2.1
  have hprod : σ (T a.rev a.rev) * T a a = 1 := by
    have hu := (GlobalTheory.LGrp.mem_GU_iff σ n (t : GL (Fin n) L)).1 t.2 a a
    have h := congrFun (congrFun (Units.inv_mul (t : GL (Fin n) L)) a) a
    rw [Matrix.mul_apply, Finset.sum_eq_single a] at h
    · rw [← hu, h, Matrix.one_apply_eq]
    · intro b _ hb; exact mul_eq_zero_of_right _ (ht b a hb)
    · simp
  have ha0 : T a a ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hva : Valued.v (T a a) = ((Multiplicative.ofAdd (-r) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) :=
    v_eq_ofAdd_ordL ha0
  have hva' : Valued.v (T a.rev a.rev) = ((Multiplicative.ofAdd r : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    have h := congrArg Valued.v hprod
    rw [map_mul, hσv, map_one, hva] at h
    rw [eq_inv_of_mul_eq_one_left h, ← WithZero.coe_inv, ← ofAdd_neg, neg_neg]

  let S : ℤ → Set (cellU y) := fun j => {u : cellU y |
    Valued.v ((((u : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a.rev) ≤
      ((Multiplicative.ofAdd j : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}
  have hsh : ∀ j : ℤ, MeasurableSet (S j) ∧ μ (S j) = (q : ENNReal) ^ j := shell_measure' L ϖ σ q hU n k hk hn y hyK hy μ hμ
  have hpre : c ⁻¹' S 0 = S (-2 * r) := by
    ext u
    simp only [S, Set.mem_preimage, Set.mem_setOf_eq]
    show Valued.v (((((t : GL (Fin n) L))⁻¹ * ((u : GU σ n) : GL (Fin n) L) * (t : GL (Fin n) L) : GL (Fin n) L) :
      Matrix (Fin n) (Fin n) L) a a.rev) ≤ _ ↔ _
    rw [gl_conj_apply_of_offdiag ht, map_mul, map_mul, map_inv₀, ← hTd, hva, hva', ← WithZero.coe_inv,
      mul_right_comm, ← WithZero.coe_mul, coe_mul_le_iff]
    have e : ((Multiplicative.ofAdd (-r))⁻¹ * Multiplicative.ofAdd r)⁻¹ * Multiplicative.ofAdd (0 : ℤ) =
        (Multiplicative.ofAdd (-2 * r) : Multiplicative ℤ) := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
      ring
    rw [e]
  have hq0 : q ≠ 0 := by have := hU.2.2.2.2.2.1; omega
  set Q : ℝ≥0 := (q : ℝ≥0) ^ (-2 * r) with hQd
  have hQ : (Q : ℝ≥0∞) = (q : ℝ≥0∞) ^ (-2 * r) := by
    rw [hQd, ENNReal.coe_zpow (by exact_mod_cast hq0)]
    simp
  have hmap : μ.map c (S 0) = (q : ℝ≥0∞) ^ (-2 * r) := by
    rw [Measure.map_apply hE.measurable (hsh 0).1, hpre, (hsh _).2]
  have hS0 : μ (S 0) = 1 := by rw [(hsh 0).2, zpow_zero]
  have e := Measure.isMulLeftInvariant_eq_smul (μ.map c) μ
  have hfac : Measure.haarScalarFactor (μ.map c) μ = Q := by
    have h := congrArg (fun ν : Measure (cellU y) => ν (S 0)) e
    simp only [Measure.smul_apply, hS0, hmap, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact ENNReal.coe_injective (h.symm.trans hQ.symm)
  have hmu : μ.map c = Q • μ := e.trans (by rw [hfac])
  refine ⟨fun F => ?_, fun F => ?_⟩
  · refine (hE.integral_map (fun v : cellU y => F v)).symm.trans ?_
    rw [hmu, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    congr 1
    rw [hQd]
    push_cast
    rfl
  · refine (hE.lintegral_map (fun v : cellU y => F v)).symm.trans ?_
    rw [hmu, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, hQ]
end GlobalTheory.CompanionTheory.InvStep
end
end
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
namespace GlobalTheory
theorem haar_unique_of_sigmaCompact_normalised :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ν]
    (K : ℕ → Set G), (∀ j, IsCompact (K j) ∧ MeasurableSet (K j)) → (⋃ j, K j) = Set.univ →
    ∀ (s : Set G) (c : ENNReal), IsOpen s → IsCompact s → s.Nonempty → ν s = c * μ s → ν = c • μ := by
  intro G _ _ _ _ _ _ μ ν _ _ _ K hK hcov s c hso hsc hsn hνs
  have key : ∀ A : Set G, IsCompact (closure A) →
      ν A = (Measure.haarScalarFactor ν μ : ENNReal) * μ A := fun A hA => by
    have := Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure ν μ hA
    rw [this, ENNReal.smul_def, smul_eq_mul]
  have hs0 : μ s ≠ 0 := (hso.measure_pos μ hsn).ne'
  have hstop : μ s ≠ ⊤ := hsc.measure_lt_top.ne
  have hc : c = (Measure.haarScalarFactor ν μ : ENNReal) := by
    have h1 := key s (hsc.closure_of_subset subset_rfl)
    rw [hνs] at h1
    exact (ENNReal.mul_left_inj hs0 hstop).mp h1
  subst hc
  ext A hA
  let B : ℕ → Set G := fun j => A ∩ Set.accumulate K j
  have hBmono : Monotone B := fun i j hij => Set.inter_subset_inter_right _ (Set.monotone_accumulate hij)
  have hBcl : ∀ j, IsCompact (closure (B j)) := fun j =>
    (isCompact_accumulate (fun i => (hK i).1) j).closure_of_subset Set.inter_subset_right
  have hBU : (⋃ j, B j) = A := by
    simp only [B, ← Set.inter_iUnion, Set.iUnion_accumulate, hcov, Set.inter_univ]
  rw [← hBU, hBmono.measure_iUnion, hBmono.measure_iUnion]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact iSup_congr fun j => key _ (hBcl j)
end GlobalTheory
end
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.haarMeasure_unique_sigmaCompact_normalised_compactOpen : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ν]
    (K : ℕ → Set G), (∀ j, IsCompact (K j) ∧ MeasurableSet (K j)) → (⋃ j, K j) = Set.univ →
    ∀ (s : Set G) (c : ENNReal), IsOpen s → IsCompact s → s.Nonempty → ν s = c * μ s → ν = c • μ := by
  first | exact @GlobalTheory.haar_unique_of_sigmaCompact_normalised | exact GlobalTheory.haar_unique_of_sigmaCompact_normalised | (intros; apply GlobalTheory.haar_unique_of_sigmaCompact_normalised <;> assumption)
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
section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.integral_diagonal_conj_lastSimpleReflectionCell : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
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
end
section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
namespace GlobalTheory.CompanionTheory.InvStep
section Cell
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q n : ℕ}
theorem scale_cell (h : IsUnramInv ϖ σ q) (k : Fin (n / 2)) (hk : ¬ k.val + 1 < n / 2) (y : GU σ n)
    (hyK : y ∈ KU σ n) (hy : IsWeylRep (simpleU k) (y : GL (Fin n) L)) [MeasurableSpace (cellU y)]
    [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure] (hμ : μ ((KU σ n).subgroupOf (cellU y)) = 1)
    (α : Fin (n / 2) → ℂˣ) (t : GU σ n)
    (ht : ∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) :
    ∃ s : ℂ, (∀ F : GU σ n → ℂ, ∫ u : cellU y, F (t⁻¹ * u * t) ∂μ = s * ∫ u : cellU y, F u ∂μ) ∧
      chiDeltaU q (fun i => (α i : ℂ)) (y⁻¹ * t * y) * s = chiDeltaU q (fun i => (actU k α i : ℂ)) t := by
  by_cases hn : Even n
  · exact ⟨_, (conjScale' L ϖ σ q h n k hk hn y hyK hy μ hμ t ht).1, GlobalTheory.T.chiDeltaU_conj_longSimpleReflection_unitary L ϖ σ q h n k hk hn y hy α t ht⟩
  · refine ⟨_, (GlobalTheory.T.integral_diagonal_conj_lastSimpleReflectionCell L ϖ σ q h n k hk hn y hyK hy μ hμ t ht).1, ?_⟩
    obtain ⟨Φ, hΦ, hΦ1, -⟩ := Formalism.UG.Final.SphericalExistsU L ϖ σ q n (n / 2) h (by omega) (by omega)
      (fun i => (α i : ℂ)) fun i => (α i).ne_zero
    have e := GlobalTheory.T.unitaryRankOne_sphericalIntegrand_diagonal_torus_factor L ϖ σ q h n k hk hn y hyK hy α Φ hΦ t ht 1 y
    have hB := (GlobalTheory.WeylCell.diagConjU L σ n y _ hy t ht).1
    have e2 : Φ (y⁻¹ * t * 1 * y) = chiDeltaU q (fun i => (α i : ℂ)) (y⁻¹ * t * y) := by
      have := hΦ (y⁻¹ * t * y) 1 1 hB (one_mem _)
      simpa [hΦ1, mul_assoc] using this
    rw [e2] at e
    simpa [hΦ1] using e
end Cell
end GlobalTheory.CompanionTheory.InvStep
end
end
section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
namespace GlobalTheory.CompanionTheory.InvStep
section Cell
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q n : ℕ}
theorem integral_law (h : IsUnramInv ϖ σ q) (k : Fin (n / 2)) (hk : ¬ k.val + 1 < n / 2) (y : GU σ n)
    (hyK : y ∈ KU σ n) (hy : IsWeylRep (simpleU k) (y : GL (Fin n) L)) [MeasurableSpace (cellU y)]
    [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure] (hμ : μ ((KU σ n).subgroupOf (cellU y)) = 1)
    (α : Fin (n / 2) → ℂˣ) (ψ : GU σ n → ℂ)
    (hψ : ∀ b g : GU σ n, IsBorelU b → ψ (b * g) = chiDeltaU q (fun i => (α i : ℂ)) b * ψ g)
    (β : GU σ n) (hβ : IsBorelU β) :
    ∫ u : cellU y, ψ (y⁻¹ * u * β) ∂μ =
      chiDeltaU q (fun i => (actU k α i : ℂ)) β * ∫ u : cellU y, ψ (y⁻¹ * u) ∂μ := by
  obtain ⟨t, ν, rfl, hν, htd, htdiag⟩ := GlobalTheory.T.unitaryBorel_eq_diagonal_mul_unipotent L σ n β hβ
  have hBt := (GlobalTheory.WeylCell.diagConjU L σ n y _ hy t htd).1
  obtain ⟨s, hs, hchi⟩ := scale_cell h k hk y hyK hy μ hμ α t htd
  have hχ : chiDeltaU q (fun i => (actU k α i : ℂ)) (t * ν) = chiDeltaU q (fun i => (actU k α i : ℂ)) t :=
    (GlobalTheory.WeylCell.RankOneUnitary.chiDeltaU_congr q _ t (t * ν) htdiag).symm
  have hpt : ∀ u : cellU y, ψ (y⁻¹ * u * (t * ν)) =
      chiDeltaU q (fun i => (α i : ℂ)) (y⁻¹ * t * y) * ψ (y⁻¹ * (t⁻¹ * u * t) * ν) := by
    intro u
    rw [← hψ _ _ hBt]
    congr 1
    group
  simp_rw [hpt]
  rw [integral_const_mul, hs (fun v => ψ (y⁻¹ * v * ν)), ← mul_assoc, hchi, hχ,
    shift_cell h k hk y hyK hy μ hμ _ ψ hψ ν hν]
end Cell
end GlobalTheory.CompanionTheory.InvStep
end
end
section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
namespace GlobalTheory.CompanionTheory.InvStep
theorem invStepU : PositivityTheory.SphericalProduct.InvStepU := by
  intro L _ _ _ ϖ σ q n h V _ _ ρ hadm hirr hsph χ j hj hχ f hf hfe
  have hk : ¬ j.val + 1 < n / 2 := by omega
  have hq2 : 2 ≤ q := h.2.2.2.2.2.1
  have hact : actU j χ = Function.update χ j (χ j)⁻¹ := by simp [actU, hk]
  rw [← hact]
  obtain ⟨-, ⟨y, hyK, hyw⟩, hμex⟩ := exists_data_U h n χ (simpleU j) (GlobalTheory.T.unitaryWeylSimpleReflection_rev_comm_sq_eq_one n j).1
  letI : MeasurableSpace (cellU y) := borel _
  haveI : BorelSpace (cellU y) := ⟨rfl⟩
  obtain ⟨μ, hμH, hμ⟩ := hμex y
  haveI := hμH
  have hlaw : ∀ (v : V) (b g : GU σ n), IsBorelU b →
      (f v).1 (b * g) = chiDeltaU q (fun i => (χ i : ℂ)) b * (f v).1 g := fun v b g hb => (f v).2 b g hb
  have htr : ∀ (g : GU σ n) (v : V) (x : GU σ n), (f (ρ g v)).1 x = (f v).1 (x * g) := fun g v x => by
    rw [hfe]
    rfl
  have hint : ∀ v : V, Integrable (fun u : cellU y => (f v).1 (y⁻¹ * u)) μ := fun v =>
    integrable_cell h j hk y hyK hyw μ hμ χ hχ _ (hlaw v) {g | ρ g v = v} (hadm.1 v) (by simp)
      fun g hg x => by rw [← htr, show ρ g v = v from hg]
  let lam : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ u : cellU y, (f v).1 (y⁻¹ * u) ∂μ
      map_add' := fun a b => by
        simp only [map_add, Submodule.coe_add, Pi.add_apply]
        exact integral_add (hint a) (hint b)
      map_smul' := fun c a => by
        simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
        exact integral_smul c _ }
  have hlam : ∀ v, lam v = ∫ u : cellU y, (f v).1 (y⁻¹ * u) ∂μ := fun _ => rfl
  have hlamB : ∀ (b : GU σ n) (v : V), IsBorelU b →
      lam (ρ b v) = chiDeltaU q (fun i => (actU j χ i : ℂ)) b * lam v := by
    intro b v hb
    rw [hlam, hlam, ← integral_law h j hk y hyK hyw μ hμ χ _ (hlaw v) b hb]
    simp_rw [htr]
  let F : V →ₗ[ℂ] psSpaceU σ q (actU j χ) :=
    { toFun := fun v => ⟨fun g => lam (ρ g v), fun b g hb => by
        show lam (ρ (b * g) v) = _
        rw [map_mul, Module.End.mul_apply, hlamB b _ hb]⟩
      map_add' := fun a b => Subtype.ext (funext fun g => by
        show lam (ρ g (a + b)) = lam (ρ g a) + lam (ρ g b)
        simp)
      map_smul' := fun c a => Subtype.ext (funext fun g => by
        show lam (ρ g (c • a)) = c * lam (ρ g a)
        simp) }
  have hFe : ∀ (g : GU σ n) (v : V), F (ρ g v) = psFunU σ q (actU j χ) g (F v) := fun g v =>
    Subtype.ext (funext fun x => by
      show lam (ρ x (ρ g v)) = lam (ρ (x * g) v)
      rw [map_mul, Module.End.mul_apply])

  obtain ⟨v₀, hv₀, hv₀0⟩ := (Submodule.ne_bot_iff _).1 hsph
  obtain ⟨Φ, hΦ, hΦ1, huniq⟩ := Formalism.UG.Final.SphericalExistsU L ϖ σ q n (n / 2) h (by omega) (by omega)
    (fun i => (χ i : ℂ)) fun i => (χ i).ne_zero
  have hsv : IsSphericalU q (fun i => (χ i : ℂ)) (f v₀).1 := by
    intro b g κ hb hκ
    rw [mul_assoc, hlaw v₀ b _ hb, ← htr, GlobalTheory.LGrp.mem_fixed.1 hv₀ κ hκ]
  have he := huniq _ hsv
  have hf0 : (f v₀).1 1 ≠ 0 := by
    intro h0
    apply hv₀0
    apply hf
    rw [map_zero]
    refine Subtype.ext ?_
    rw [he, h0]
    funext g
    simp
  have hlam0 : lam v₀ ≠ 0 := by
    have e : lam v₀ = (f v₀).1 1 * cSimpleU q j χ := by
      rw [hlam, ← (spherical_cell h j hk y hyK hyw μ hμ χ hχ Φ hΦ hΦ1).2, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u => congrFun he _)
    rw [e]
    exact mul_ne_zero hf0 (cSimpleU_ne_zero hq2 j hk χ hχ)
  let W : Subrepresentation ρ := ⟨LinearMap.ker F, fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hFe, hv, map_zero]⟩
  have hW : W = ⊥ := by
    refine (hirr.eq_bot_or_eq_top W).resolve_right fun hT => ?_
    have h1 : v₀ ∈ W.toSubmodule := by
      rw [hT]
      trivial
    have h2 : F v₀ = 0 := h1
    have h3 := congrFun (congrArg Subtype.val h2) 1
    apply hlam0
    have h4 : lam (ρ 1 v₀) = 0 := h3
    simpa using h4
  refine ⟨F, ?_, hFe⟩
  rw [← LinearMap.ker_eq_bot]
  have := congrArg Subrepresentation.toSubmodule hW
  exact this
end GlobalTheory.CompanionTheory.InvStep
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
theorem solution : PositivityTheory.SphericalProduct.InvStepU := by
  first | exact @GlobalTheory.CompanionTheory.InvStep.invStepU | exact GlobalTheory.CompanionTheory.InvStep.invStepU | (intros; apply GlobalTheory.CompanionTheory.InvStep.invStepU <;> assumption)
