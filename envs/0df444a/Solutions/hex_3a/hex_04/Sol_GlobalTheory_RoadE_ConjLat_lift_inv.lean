-- Prove2me | solution 1 for GlobalTheory.RoadE.ConjLat.lift_inv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:18:54.768764+00:00
-- url     : https://prove2.me/submissions/310729fa-3e8d-4e7e-9521-c9f29841e403

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
theorem _root_.solution {D : ℕ} {P Q : Matrix (Fin 2) (Fin 2) ℤ}
    (h : P.map (Int.cast : ℤ → ZMod D) * Q.map (Int.cast : ℤ → ZMod D) = 1) :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℤ, P * Q = 1 + (D : ℤ) • Z := by
  refine ⟨Matrix.of fun i j => ((P * Q - 1) i j) / (D : ℤ), ?_⟩
  have h' : (P * Q).map (Int.castRingHom (ZMod D)) = 1 := by rw [Matrix.map_mul]; exact h
  ext i j
  have hd : (D : ℤ) ∣ (P * Q - 1) i j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun (congrFun h' i) j
    simp only [Matrix.map_apply, eq_intCast] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hd]; simp
