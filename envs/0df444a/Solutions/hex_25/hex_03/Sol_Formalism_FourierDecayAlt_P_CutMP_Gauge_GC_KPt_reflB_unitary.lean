-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt.reflB_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:20:02.494665+00:00
-- url     : https://prove2.me/submissions/ec5345a6-059b-4099-af95-4975165a0363

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
import Theorems.hex_11.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_reflB_mulVec
import Theorems.hex_d3.hex_59.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_herm_conj
import Theorems.hex_a4.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_herm_proj
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_0d.hex_cc.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_add_left
import Theorems.hex_8d.hex_6b.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_smul_left
import Theorems.hex_84.hex_19.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_smul_right
import Theorems.hex_13.hex_f1.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_sub_left
import Theorems.hex_d2.hex_83.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_sub_right
import Theorems.hex_72.hex_7d.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_unitary_of_form
import Theorems.hex_3a.hex_fc.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_left
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {m : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
theorem _root_.solution {Bs : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hon : ∀ a b, herm (Hpk k r) (Bs a) (Bs b) = if a = b then 1 else 0) :
    (reflB (k := k) (r := r) Bs)ᴴ * Hpk k r * reflB Bs = Hpk k r := by
  refine Formalism.FourierDecayAlt.P.SettingConstruction.unitary_of_form (Hpk k r) _ fun x y => ?_
  rw [reflB_mulVec, reflB_mulVec]
  set Px := ∑ a, herm (Hpk k r) x (Bs a) • Bs a
  set Py := ∑ a, herm (Hpk k r) y (Bs a) • Bs a

  have hPxy : herm (Hpk k r) Px y = herm (Hpk k r) Px Py := by

    have e1 : ∀ (s : Finset (Fin m)), herm (Hpk k r) (∑ a ∈ s, herm (Hpk k r) x (Bs a) • Bs a) y =
        ∑ a ∈ s, herm (Hpk k r) x (Bs a) * herm (Hpk k r) (Bs a) y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [herm]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Formalism.FourierDecayAlt.P.SettingConstruction.herm_add_left,
          Formalism.FourierDecayAlt.P.SettingConstruction.herm_smul_left, ih]
    have e2 : ∀ (s : Finset (Fin m)), herm (Hpk k r) (∑ a ∈ s, herm (Hpk k r) x (Bs a) • Bs a) Py =
        ∑ a ∈ s, herm (Hpk k r) x (Bs a) * herm (Hpk k r) (Bs a) Py := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [herm]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Formalism.FourierDecayAlt.P.SettingConstruction.herm_add_left,
          Formalism.FourierDecayAlt.P.SettingConstruction.herm_smul_left, ih]
    rw [e1, e2]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [herm_conj y (Bs a), herm_conj Py (Bs a)]
    exact congrArg star (herm_proj hon y a).symm
  have hxPy : herm (Hpk k r) x Py = herm (Hpk k r) Px Py := by
    have h1 : herm (Hpk k r) x Py = star (herm (Hpk k r) Py x) := herm_conj Py x
    have h2 : herm (Hpk k r) Px Py = star (herm (Hpk k r) Py Px) := herm_conj Py Px

    have e1 : ∀ (s : Finset (Fin m)), herm (Hpk k r) (∑ a ∈ s, herm (Hpk k r) y (Bs a) • Bs a) x =
        ∑ a ∈ s, herm (Hpk k r) y (Bs a) * herm (Hpk k r) (Bs a) x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [herm]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Formalism.FourierDecayAlt.P.SettingConstruction.herm_add_left,
          Formalism.FourierDecayAlt.P.SettingConstruction.herm_smul_left, ih]
    have e2 : ∀ (s : Finset (Fin m)), herm (Hpk k r) (∑ a ∈ s, herm (Hpk k r) y (Bs a) • Bs a) Px =
        ∑ a ∈ s, herm (Hpk k r) y (Bs a) * herm (Hpk k r) (Bs a) Px := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [herm]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Formalism.FourierDecayAlt.P.SettingConstruction.herm_add_left,
          Formalism.FourierDecayAlt.P.SettingConstruction.herm_smul_left, ih]
    rw [h1, h2, e1, e2]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [herm_conj x (Bs a), herm_conj Px (Bs a)]
    exact congrArg star (herm_proj hon x a).symm
  simp only [Formalism.FourierDecayAlt.P.SettingConstruction.herm_sub_left, Formalism.FourierDecayAlt.P.SettingConstruction.herm_sub_right, Formalism.FourierDecayAlt.P.SettingConstruction.herm_smul_left,
    Formalism.FourierDecayAlt.P.SettingConstruction.herm_smul_right]
  rw [hPxy, hxPy]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  ring
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
