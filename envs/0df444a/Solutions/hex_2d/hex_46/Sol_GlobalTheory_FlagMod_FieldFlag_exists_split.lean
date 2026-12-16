-- Prove2me | solution 1 for GlobalTheory.FlagMod.FieldFlag.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:19:39.363757+00:00
-- url     : https://prove2.me/submissions/78058f8d-668f-4e29-ac86-a37fa161563c

import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_22.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenChartAffineOpenWithin
import Theorems.hex_5d.hex_45.Thm_GlobalTheory_AppellHumbert_exists_split
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_Ex_UnifModel_exists_split
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b7.hex_ff.Thm_GlobalTheory_KS_Primitive_exists_split
import Theorems.hex_6c.hex_27.Thm_GlobalTheory_KS_Square_exists_split
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_69.hex_c4.Thm_GlobalTheory_TvAdjust_exists_split
import Theorems.hex_6a.hex_6a.Thm_GlobalTheory_ZH_FibTorus_exists_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open Matrix
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] {n m : ℕ} (e : Matrix (Fin n) (Fin n) R)
    (he : e * e = e) (s : Fin m → Fin n)
    (hid : (e.submatrix s s).det • e = e.submatrix id s * (e.submatrix s s).adjugate * e.submatrix s id)
    (φ : R →+* S) (hu : IsUnit (φ (e.submatrix s s).det)) :
    ∃ (u : Matrix (Fin n) (Fin m) S) (w : Matrix (Fin m) (Fin n) S), w * u = 1 ∧ u * w = e.map φ := by
  set d := (e.submatrix s s).det with hd
  refine ⟨(e.submatrix id s).map φ,
    (↑hu.unit⁻¹ : S) • ((e.submatrix s s).adjugate * e.submatrix s id).map φ, ?_, ?_⟩
  · have h1 : e.submatrix s id * e.submatrix id s = e.submatrix s s := by
      rw [← Matrix.submatrix_mul e e s id s Function.bijective_id, he]
    have h2 : ((d • (1 : Matrix (Fin m) (Fin m) R)).map φ) = φ d • 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [Matrix.smul_mul, ← Matrix.map_mul, Matrix.mul_assoc, h1, Matrix.adjugate_mul, h2,
      smul_smul, hu.val_inv_mul, one_smul]
  · have h3 : (d • e).map φ = φ d • e.map φ := by ext i j; simp
    rw [Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc, ← hid, h3, smul_smul,
      hu.val_inv_mul, one_smul]
