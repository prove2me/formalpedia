-- Prove2me | solution 1 for GlobalTheory.GO.exists_tup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:29.7636+00:00
-- url     : https://prove2.me/submissions/d8b120d2-56ca-43ff-a84b-aa49dc14280a

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_a5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGlobalLatticeLocalGiven
import Theorems.hex_02.hex_6f.Thm_GlobalTheory_GO_TupApx_exists_approx
import Theorems.hex_84.hex_db.Thm_GlobalTheory_GO_TupApx_colSpan_mul_eq
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_GO_TupApx_isLattice_colSpan
import Theorems.hex_4b.hex_21.Thm_GlobalTheory_GO_TupApx_span_image
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO
namespace GlobalTheory.GO
theorem _root_.solution : ∀ (p : ℕ) (O Kf : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] (X : Fields) (P : Places p O Kf) (T : PlTie X P) (n : ℕ) (hn : n = P.m + 1) (v : Fin P.nV) (L : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)), Formalism.MainNotions.G.IsLattice (P.W v) L → ∃ M : Submodule (𝓞 X.E) (Sp X.E n), Submodule.IsLattice X.E M ∧ T.tup hn M v = L := by
  intro p O Kf _ _ _ _ _ X P T n hn v L hL
  subst hn
  obtain ⟨g, hg, rfl⟩ := hL
  have hS := P.setting v
  haveI := hS.frac_alt
  obtain ⟨B, u, hu, hB⟩ := TupApx.exists_approx (T.iw v) hS.p_unif (p : X.E) (by simp)
    (fun y N => by obtain ⟨x, z, h⟩ := T.iw_dense v y N; exact ⟨x, z, h⟩) g hg
  have hdet : IsUnit B.det := by
    have h1 : T.iw v B.det = g.det * algebraMap _ _ u.det := by
      rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
      exact congrArg Matrix.det hB
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0, map_zero] at h1
    exact (hg.mul (hu.map _)).ne_zero h1.symm
  refine ⟨colSpan (𝓞 X.E) B, TupApx.isLattice_colSpan B hdet, ?_⟩
  rw [← TupApx.colSpan_mul_eq g u hu, ← hB,
    ← TupApx.span_image (T.iw v) (fun r => (T.iw_int v _).1 (IntAt.coe _ r)) B]
  rfl
end GlobalTheory.GO
