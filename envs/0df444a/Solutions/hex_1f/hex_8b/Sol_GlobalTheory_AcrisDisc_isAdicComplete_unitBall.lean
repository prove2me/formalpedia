-- Prove2me | solution 1 for GlobalTheory.AcrisDisc.isAdicComplete_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:32:22.847056+00:00
-- url     : https://prove2.me/submissions/aa02b877-86cb-4fea-b33a-8a831cd056aa

import Mathlib
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSeedDiscNormBoundsStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_e5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBounded
import Theorems.hex_af.hex_94.Thm_GlobalTheory_AcrisDisc_UnitBall_inv_pow_pos
import Theorems.hex_f9.hex_81.Thm_GlobalTheory_AcrisDisc_UnitBall_mem_smul_top_iff
import Theorems.hex_8e.hex_88.Thm_GlobalTheory_AcrisDisc_UnitBall_norm_le_of_mem
import Theorems.hex_2d.hex_09.Thm_GlobalTheory_AcrisDisc_UnitBall_norm_le_one_of_mem
import Theorems.hex_43.hex_25.Thm_GlobalTheory_AcrisDisc_UnitBall_norm_pow_mul
import Theorems.hex_67.hex_05.Thm_GlobalTheory_AcrisDisc_UnitBall_tendsto_inv_pow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.AcrisDisc
section Complete
variable {l : ℕ} [hl : Fact l.Prime] {A : Type} [CommRing A] {u : A} {ρ : ℝ≥0}
namespace UnitBall
open Filter Topology
theorem isAdicComplete_unitBall (hmul : ∀ y : Disc l u ρ, ‖(l : Disc l u ρ) * y‖ = (l : ℝ)⁻¹ * ‖y‖) :
    IsAdicComplete (Ideal.span {((l : ℕ) : unitBall l u ρ)}) (unitBall l u ρ) := by
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have hb : ∀ n : ℕ, ‖(x : Disc l u ρ)‖ ≤ ((l : ℝ)⁻¹) ^ n := fun n =>
      norm_le_of_mem hmul n x (by simpa [SModEq.sub_mem] using hx n)
    have h0 : ‖(x : Disc l u ρ)‖ ≤ 0 := ge_of_tendsto' tendsto_inv_pow hb
    exact Subtype.ext (by simpa using norm_le_zero_iff.1 h0)
  · intro f hf

    have hd : ∀ m n, m ≤ n → ‖((f m : Disc l u ρ) - f n)‖ ≤ ((l : ℝ)⁻¹) ^ m := fun m n hmn => by
      have := norm_le_of_mem hmul m (f m - f n) (SModEq.sub_mem.1 (hf hmn))
      simpa using this
    have hc : CauchySeq (fun n => (f n : Disc l u ρ)) := by
      refine cauchySeq_of_le_tendsto_0 (fun N => 2 * ((l : ℝ)⁻¹) ^ N) (fun n m N hn hm => ?_) ?_
      · rw [dist_eq_norm]
        have e : (f n : Disc l u ρ) - f m = ((f N : Disc l u ρ) - f m) - ((f N : Disc l u ρ) - f n) := by ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        linarith [hd N m hm, hd N n hn]
      · simpa using tendsto_inv_pow.const_mul (2 : ℝ)
    obtain ⟨L₀, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hL1 : ‖L₀‖ ≤ 1 :=
      (isClosed_le continuous_norm continuous_const).mem_of_tendsto hL
        (Eventually.of_forall fun n => norm_le_one_of_mem (f n))
    let L : unitBall l u ρ := ⟨L₀, hL1⟩
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_smul_top_iff]
    have hn : ‖(f n : Disc l u ρ) - L₀‖ ≤ ((l : ℝ)⁻¹) ^ n := by
      have ht : Tendsto (fun k => (f n : Disc l u ρ) - f k) atTop (𝓝 ((f n : Disc l u ρ) - L₀)) :=
        tendsto_const_nhds.sub hL
      exact (isClosed_le continuous_norm continuous_const).mem_of_tendsto ht
        (eventually_atTop.2 ⟨n, fun k hk => hd n k hk⟩)
    let v : (Disc l u ρ)ˣ := (isUnit_l_disc l u ρ).unit
    have hv : (v : Disc l u ρ) = (l : Disc l u ρ) := (isUnit_l_disc l u ρ).unit_spec
    set y : Disc l u ρ := ((v⁻¹ ^ n : (Disc l u ρ)ˣ) : Disc l u ρ) * ((f n : Disc l u ρ) - L₀) with hy
    have hly : (l : Disc l u ρ) ^ n * y = (f n : Disc l u ρ) - L₀ := by
      rw [hy, ← mul_assoc, ← hv, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel,
        one_pow, Units.val_one, one_mul]
    have hy1 : ‖y‖ ≤ 1 := by
      have h2 : ((l : ℝ)⁻¹) ^ n * ‖y‖ ≤ ((l : ℝ)⁻¹) ^ n * 1 := by
        rw [← norm_pow_mul hmul, hly, mul_one]; exact hn
      exact le_of_mul_le_mul_left h2 (inv_pow_pos n)
    refine ⟨⟨y, hy1⟩, Subtype.ext ?_⟩
    push_cast
    rw [mul_comm]
    exact hly
end UnitBall
end Complete
end GlobalTheory.AcrisDisc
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.AcrisDisc
variable {l : ℕ} [hl : Fact l.Prime] {A : Type} [CommRing A] {u : A} {ρ : ℝ≥0}
theorem solution (hL : ∀ y : Disc l u ρ, ‖(l : Disc l u ρ) * y‖ = (l : ℝ)⁻¹ * ‖y‖) :
    IsAdicComplete (Ideal.span {(l : unitBall l u ρ)}) (unitBall l u ρ) := by
  exact UnitBall.isAdicComplete_unitBall hL
