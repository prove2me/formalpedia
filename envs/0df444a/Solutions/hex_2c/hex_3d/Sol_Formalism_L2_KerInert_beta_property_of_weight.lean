-- Prove2me | solution 1 for Formalism.L2.KerInert.beta_property_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:13.424019+00:00
-- url     : https://prove2.me/submissions/4b1d4683-2e6a-44a7-b7b6-e1bd49aa2c99

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
import Theorems.hex_23.hex_21.Thm_Formalism_L2_G_Pend_beRat_of
import Theorems.hex_15.hex_db.Thm_Formalism_L2_G_Pend_be_tie
import Theorems.hex_bd.hex_e6.Thm_Formalism_L2_G_Pend_exRat_of
import Theorems.hex_f8.hex_48.Thm_Formalism_L2_G_Pend_norm_k0ToC_le_iff
import Theorems.hex_19.hex_ac.Thm_Formalism_L2_G_Pend_thOf_log
import Theorems.hex_80.hex_83.Thm_Formalism_L2_G_Pend_thOf_unit
import Theorems.hex_ef.hex_f5.Thm_Formalism_L2_G_Pend_thOf_zero
import Theorems.hex_31.hex_11.Thm_Formalism_L2_G_Pend_wToC_eq
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap
import Theorems.hex_72.hex_41.Thm_Formalism_L2_KerInert_integralMv_of_integralW
import Theorems.hex_16.hex_b1.Thm_Formalism_L2_KerInert_okp_of
import Theorems.hex_2d.hex_12.Thm_Formalism_MainNotions_J_be_ab
import Theorems.hex_bf.hex_c5.Thm_Formalism_MainNotions_J_cc_Cl
import Theorems.hex_69.hex_13.Thm_Formalism_MainNotions_J_constantCoeff_sub2_eq_zero
import Theorems.hex_be.hex_f7.Thm_Formalism_MainNotions_J_hs_dg
import Theorems.hex_6b.hex_06.Thm_Formalism_MainNotions_J_logOf_X
import Theorems.hex_71.hex_f8.Thm_Formalism_MainNotions_J_logOf_add
import Theorems.hex_6a.hex_f1.Thm_Formalism_MainNotions_J_logOf_mul
import Theorems.hex_34.hex_0e.Thm_Formalism_MainNotions_J_simeq_of
import Theorems.hex_b0.hex_9b.Thm_Formalism_MainNotions_J_subtraction_formal_group_log
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.G.Pend
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p : ℕ} [Fact p.Prime] (g : G1 p)
variable {g}
theorem wToC_unit_ne (u : (WW p)ˣ) : wToC p (u : WW p) ≠ 0 := (u.isUnit.map (wToC p)).ne_zero
end Formalism.L2.G.Pend
end
end
section
noncomputable section
namespace Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
section Be
variable {p : ℕ} [hp : Fact p.Prime]
theorem be_props_at (D : Formalism.BasicNotions.D7) (g : G1 p) (hLT : LTIso g) (hOk : g.Ok) (h2 : p ≠ 2) (hin : InertK D p)
    (hM : ModelOverW g.lam g.abelian₂ g.C) (hB : BeWAt D g) :
    (∀ n : Fin 2 →₀ ℕ, coeff n (beLT hLT) ≠ 0 → 1 ≤ n 0 ∧ 1 ≤ n 1) ∧
    Formalism.MainNotions.FormalGroupSystem.Simeq p (Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0 + MvPowerSeries.X 1) (MvPowerSeries.X 2) -
              Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0) (MvPowerSeries.X 2) -
              Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 1) (MvPowerSeries.X 2))
      (0 : MvPowerSeries (Fin 3) (K0 p)) ∧
    Formalism.MainNotions.FormalGroupSystem.Simeq p (Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0) (MvPowerSeries.X 1 + MvPowerSeries.X 2) -
              Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0) (MvPowerSeries.X 1) -
              Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0) (MvPowerSeries.X 2))
      (0 : MvPowerSeries (Fin 3) (K0 p)) ∧
    ∀ α : WW p, (Formalism.MainNotions.FormalGroupSystem.sigW p)^[2] α = α →
      Formalism.MainNotions.FormalGroupSystem.Simeq p
        (Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (C (algebraMap (WW p) (K0 p) α) * MvPowerSeries.X (0 : Fin 2)) (MvPowerSeries.X 1))
        (Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0)
          (C (algebraMap (WW p) (K0 p) (Formalism.MainNotions.FormalGroupSystem.sigW p α)) * MvPowerSeries.X 1)) := by
  have hex : PowerSeries.constantCoeff g.ex = 0 := hOk.2.2.1
  have hinv : PowerSeries.subst g.ex g.l = PowerSeries.X := hOk.2.2.2
  set ep : ℂ_[p] := wToC p (epOf hLT : WW p) with hep
  have hep0 : ep ≠ 0 := wToC_unit_ne _
  have hrat : BeRat g ep := by
    rw [hep, ← witt_fraction_to_Cp_algebraMap]
    exact beRat_of g hex hB.1 (exRat_of g hOk hM) _
  set i0 : K0 p →+* ℂ_[p] := (k0ToC p).comp (algebraMap (K0 p) (K0 p)) with hi0
  have hi0' : i0 = k0ToC p := by rw [hi0, Algebra.algebraMap_self, RingHom.comp_id]
  have hi0W : ∀ x : WW p, i0 (algebraMap (WW p) (K0 p) x) = wToC p x := by
    intro x
    rw [hi0', witt_fraction_to_Cp_algebraMap]
  have htie : subst ![C ep * g.lg (MvPowerSeries.X (0 : Fin 2)), C ep * g.lg (MvPowerSeries.X (1 : Fin 2))]
      (map i0 (beLT hLT)) = g.be (MvPowerSeries.X (0 : Fin 2)) (MvPowerSeries.X (1 : Fin 2)) := by
    rw [hi0']
    exact be_tie hOk hep0 hrat
  have hlog : PowerSeries.subst
      (PowerSeries.map ((k0ToC p).comp ((algebraMap (K0 p) (K0 p)).comp (algebraMap (WW p) (K0 p)))) (thOf hLT))
      (PowerSeries.map ((k0ToC p).comp (algebraMap (K0 p) (K0 p))) (Formalism.MainNotions.FormalGroupSystem.logF p)) = PowerSeries.C ep * g.l := by
    have e1 : (k0ToC p).comp ((algebraMap (K0 p) (K0 p)).comp (algebraMap (WW p) (K0 p))) = wToC p := by
      rw [Algebra.algebraMap_self, RingHom.id_comp]
      exact wToC_eq
    have e2 : (k0ToC p).comp (algebraMap (K0 p) (K0 p)) = k0ToC p := by
      rw [Algebra.algebraMap_self, RingHom.comp_id]
    rw [e1, e2]
    exact thOf_log hLT
  have hab := be_ab g i0 (beLT hLT) ep hep0 hex hinv htie
  have hbe : constantCoeff (beLT hLT) = 0 := by
    by_contra h0
    have := (hab 0 (by rwa [coeff_zero_eq_constantCoeff_apply])).1
    simp at this
  have hs3 := hs_dg (ι := Fin 3) (cc_Cl g ep)
  have hs2' := hs_dg (ι := Fin 2) (cc_Cl g ep)
  have lX3 := fun i : Fin 3 => logOf_X g i0 ep i
  have lX2 := fun i : Fin 2 => logOf_X g i0 ep i
  let Oc : Subring (K0 p) := (algebraMap (WW p) (K0 p)).range
  have witt_mem_integers_Cp : ∀ x : WW p, algebraMap (K0 p) (K0 p) (algebraMap (WW p) (K0 p) x) ∈ Oc := by
    intro x
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact ⟨x, rfl⟩
  have iC_int : ∀ x : K0 p, x ∈ Oc ↔ ‖k0ToC p x‖ ≤ 1 := by
    intro x
    rw [norm_k0ToC_le_iff]
    rfl
  have sim := fun (ι : Type) => simeq_of (ι := ι) (K0 p) Oc witt_mem_integers_Cp (k0ToC p) iC_int (thOf hLT) (thOf_zero hLT)
    (thOf_unit hLT) _ hlog
  refine ⟨hab, ?_, ?_, ?_⟩
  · have l01 := logOf_add g i0 ep hex hinv (lX3 0) (lX3 1)
    refine sim (Fin 3) _ _ ?_ ?_
    · rw [sub_zero, map_sub, map_sub, constantCoeff_sub2_eq_zero (beLT hLT) hbe l01.1 (lX3 2).1, constantCoeff_sub2_eq_zero (beLT hLT) hbe (lX3 0).1 (lX3 2).1,
        constantCoeff_sub2_eq_zero (beLT hLT) hbe (lX3 1).1 (lX3 2).1]
      simp
    · rw [sub_zero, map_sub, map_sub, subst_sub hs3, subst_sub hs3, subtraction_formal_group_log g i0 (beLT hLT) _ hex htie l01 (lX3 2),
        subtraction_formal_group_log g i0 (beLT hLT) _ hex htie (lX3 0) (lX3 2), subtraction_formal_group_log g i0 (beLT hLT) _ hex htie (lX3 1) (lX3 2), sub_sub]
      exact integralMv_of_integralW hB.2.1.2
  · have l12 := logOf_add g i0 ep hex hinv (lX3 1) (lX3 2)
    refine sim (Fin 3) _ _ ?_ ?_
    · rw [sub_zero, map_sub, map_sub, constantCoeff_sub2_eq_zero (beLT hLT) hbe (lX3 0).1 l12.1, constantCoeff_sub2_eq_zero (beLT hLT) hbe (lX3 0).1 (lX3 1).1,
        constantCoeff_sub2_eq_zero (beLT hLT) hbe (lX3 0).1 (lX3 2).1]
      simp
    · rw [sub_zero, map_sub, map_sub, subst_sub hs3, subst_sub hs3, subtraction_formal_group_log g i0 (beLT hLT) _ hex htie (lX3 0) l12,
        subtraction_formal_group_log g i0 (beLT hLT) _ hex htie (lX3 0) (lX3 1), subtraction_formal_group_log g i0 (beLT hLT) _ hex htie (lX3 0) (lX3 2), sub_sub]
      exact integralMv_of_integralW hB.2.2.1.2
  · intro α hα
    have la := logOf_mul g i0 ep hex hinv (algebraMap (WW p) (K0 p) α) (lX2 0)
    have lb := logOf_mul g i0 ep hex hinv (algebraMap (WW p) (K0 p) (Formalism.MainNotions.FormalGroupSystem.sigW p α)) (lX2 1)
    refine sim (Fin 2) _ _ ?_ ?_
    · rw [map_sub, constantCoeff_sub2_eq_zero (beLT hLT) hbe la.1 (lX2 1).1, constantCoeff_sub2_eq_zero (beLT hLT) hbe (lX2 0).1 lb.1, sub_zero]
    · rw [map_sub, subst_sub hs2', subtraction_formal_group_log g i0 (beLT hLT) _ hex htie la (lX2 1),
        subtraction_formal_group_log g i0 (beLT hLT) _ hex htie (lX2 0) lb]
      have hok := okp_of D g.lam h2 hin hα
      rw [← hi0W, ← hi0W] at hok
      exact integralMv_of_integralW (hB.2.2.2 _ hok).2
end Be
end Formalism.L2.KerInert
end
end
section
noncomputable section
namespace Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
section Be
variable {p : ℕ} [hp : Fact p.Prime]
theorem beProp_of_ok (D : Formalism.BasicNotions.D7) (g : G1 p) (hLT : LTIso g) (hOk : g.Ok) (h2 : p ≠ 2) (hin : InertK D p)
    (hM : ModelOverW g.lam g.abelian₂ g.C) (hB : BeWAt D g) : Formalism.MainNotions.FormalGroupSystem.BeProp p (beLT hLT) := by
  obtain ⟨h1, h2', h3, h4⟩ := be_props_at D g hLT hOk h2 hin hM hB
  refine ⟨h1, h2', h3, ?_⟩
  intro α hα
  exact h4 α hα
end Be
end Formalism.L2.KerInert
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
theorem solution : BePropOfBeW := by
  intro D cc δ p _ g hLT hAt h5 hin hM hB
  exact beProp_of_ok D g hLT hAt.2.2.2.2 (by omega) hin hM hB
