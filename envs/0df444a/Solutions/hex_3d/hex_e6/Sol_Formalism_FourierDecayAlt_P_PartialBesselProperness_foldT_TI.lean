-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselProperness.foldT_TI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:20:59.521781+00:00
-- url     : https://prove2.me/submissions/91cdc367-e51e-4260-b4ff-d0071eb8cf64

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_c0.hex_a4.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_rdV_TI
import Theorems.hex_34.hex_dd.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_gI_top
import Theorems.hex_65.hex_b2.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_vanish_top
import Theorems.hex_1c.hex_fd.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_ckOn_top
import Theorems.hex_5f.hex_5e.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_int_lin
import Theorems.hex_98.hex_e2.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_int_gI
import Theorems.hex_17.hex_79.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_continuousOn
import Theorems.hex_bf.hex_d9.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_EH_apply
import Theorems.hex_de.hex_42.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_Xa_unit
import Theorems.hex_6e.hex_7a.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_Xb_unit
import Theorems.hex_64.hex_8e.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_rdV_congr
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_96.hex_52.Thm_Formalism_FourierDecayAlt_P_JFxB_ckOn_top
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_6f.hex_26.Thm_Formalism_FourierDecayAlt_P_Qx8_rdV_congr
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_04.hex_42.Thm_P2M_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_top_apply__d377369294b5
import Theorems.hex_46.hex_8c.Thm_QmCapCommW_rdV_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) {Ψ : B.Mat k n → (Wq →L[ℂ] Wp)}
    (hΨ : CkOn ⊤ (GV k n) Ψ) {U : Set (B.Mat k n)} (hU : IsOpen U) (hv : VanishL Bj e Ψ U) :
    ∀ ts : List (ℂ × Fin (2 * n + k + 1) × Fin (2 * n + k + 1)),
      CkOn ⊤ (GV k n) (foldT ts Ψ) ∧ VanishL Bj e (foldT ts Ψ) U ∧
        ∀ y ∈ U, y ∈ GV k n → foldT ts (TI Bj e Ψ) y = TI Bj e (foldT ts Ψ) y
  | [] => ⟨hΨ, hv, fun _ _ _ => rfl⟩
  | t :: ts => by
    have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
    obtain ⟨hc, hvv, ih⟩ := solution Bj e hΨ hU hv ts
    have e0 : ∀ f : B.Mat k n → (Wq →L[ℂ] Wp), foldT (t :: ts) f = Top (Q.EH k n) t.1 t.2.1 t.2.2 (foldT ts f) :=
      fun f => rfl
    refine ⟨by rw [e0]; exact ckOn_top hc _ _ _, by rw [e0]; exact vanish_top Bj e hvv _ _ _, fun y hyU hy => ?_⟩
    have hA := rdV_TI Bj e hc hvv (Xa_unit t.2.1 t.2.2).1 hyU hy
    have hB := rdV_TI Bj e hc hvv (Xb_unit t.2.1 t.2.2).1 hyU hy
    have hI0 := int_gI Bj e (Formalism.FourierDecayAlt.P.B5.ckOn_continuousOn hc) hvv hyU hy
    have hL : foldT (t :: ts) (TI Bj e Ψ) y = (if t.2.1 = t.2.2 then t.1 • TI Bj e (foldT ts Ψ) y else 0) +
        (TI Bj e (RdV (Xa k n t.2.1 t.2.2) (foldT ts Ψ)) y +
          Complex.I • TI Bj e (RdV (Xb k n t.2.1 t.2.2) (foldT ts Ψ)) y) := by
      rw [e0, top_apply', EH_apply,
        rdV_congr hU hyU hy (Xa_unit _ _).1 (fun x hx hxG => ih x hx hxG),
        rdV_congr hU hyU hy (Xb_unit _ _).1 (fun x hx hxG => ih x hx hxG), ih y hyU hy, hA.2, hB.2]
    have hR : TI Bj e (foldT (t :: ts) Ψ) y = (if t.2.1 = t.2.2 then t.1 • TI Bj e (foldT ts Ψ) y else 0) +
        (TI Bj e (RdV (Xa k n t.2.1 t.2.2) (foldT ts Ψ)) y +
          Complex.I • TI Bj e (RdV (Xb k n t.2.1 t.2.2) (foldT ts Ψ)) y) := by
      have hf : (fun x => PBQ.cP Bj x • gI Bj e (foldT (t :: ts) Ψ) x y) = fun x =>
          (if t.2.1 = t.2.2 then t.1 • (PBQ.cP Bj x • gI Bj e (foldT ts Ψ) x y) else 0) +
            (PBQ.cP Bj x • gI Bj e (RdV (Xa k n t.2.1 t.2.2) (foldT ts Ψ)) x y +
              Complex.I • (PBQ.cP Bj x • gI Bj e (RdV (Xb k n t.2.1 t.2.2) (foldT ts Ψ)) x y)) := by
        funext x
        rw [e0, gI_top]
        split_ifs
        · rw [smul_add, smul_add, smul_comm (PBQ.cP Bj x) t.1, smul_comm (PBQ.cP Bj x) Complex.I]
        · rw [smul_add, smul_zero, smul_add, smul_comm (PBQ.cP Bj x) Complex.I]
      unfold TI
      rw [hf, int_lin _ _ hI0 hA.1 hB.1]
    rw [hL, hR]
end Formalism.FourierDecayAlt.P.PartialBesselProperness
