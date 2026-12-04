-- Prove2me | solution 1 for GlobalTheory.GO.TupApx.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:26:35.063549+00:00
-- url     : https://prove2.me/submissions/fb871d1d-86f3-45f0-b66a-486eabc57247

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_a5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGlobalLatticeLocalGiven
import Theorems.hex_1b.hex_0d.Thm_GlobalTheory_GO_TupApx_exists_pow_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open GlobalTheory.GO.TupApx
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
namespace GlobalTheory.GO.TupApx
theorem _root_.solution {E : Type} [Field E] (f : E →+* K) {π : R} (hπ : Irreducible π) (t : E)
    (ht : f t = algebraMap R K π)
    (hd : ∀ (y : R) (N : ℕ), ∃ (x : E) (z : R), f x = algebraMap R K (y + π ^ N * z))
    {k : ℕ} (g : Matrix (Fin k) (Fin k) K) (hg : IsUnit g.det) :
    ∃ (B : Matrix (Fin k) (Fin k) E) (u : Matrix (Fin k) (Fin k) R), IsUnit u.det ∧
      B.map f = g * u.map (algebraMap R K) := by
  obtain ⟨a, g0, h0⟩ := exists_pow_smul (K := K) hπ g
  obtain ⟨b, h, h1⟩ := exists_pow_smul (K := K) hπ g⁻¹
  choose x z hx using fun i j => hd (g0 i j) (a + b + 1)
  have hp0 : algebraMap R K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero
  refine ⟨Matrix.of fun i j => (t ^ a)⁻¹ * x i j, 1 + π • (h * Matrix.of z), ?_, ?_⟩
  · rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    have hr : IsLocalRing.residue R π = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]; exact hπ.not_isUnit
    have : (IsLocalRing.residue R).mapMatrix (1 + π • (h * Matrix.of z)) = 1 := by
      rw [map_add, map_one]
      have : (IsLocalRing.residue R).mapMatrix (π • (h * Matrix.of z)) = 0 := by
        ext i j; simp [hr]
      rw [this, add_zero]
    rw [this]; simp
  · have e1 : (1 + π • (h * Matrix.of z)).map (algebraMap R K) =
        1 + algebraMap R K π • (h.map (algebraMap R K) * (Matrix.of z).map (algebraMap R K)) := by
      rw [← Matrix.map_mul]
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Matrix.one_apply,
        apply_ite (algebraMap R K), map_one, map_zero]
    rw [e1, ← h1, mul_add, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hg, Matrix.one_mul]
    ext i j
    have h2 := congrFun (congrFun h0 i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h2
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      map_pow, ht, hx, map_add, ← h2]
    field_simp
    ring
end GlobalTheory.GO.TupApx
