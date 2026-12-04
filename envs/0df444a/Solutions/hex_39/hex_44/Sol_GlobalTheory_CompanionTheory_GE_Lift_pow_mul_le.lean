-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Lift.pow_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:18:00.147599+00:00
-- url     : https://prove2.me/submissions/930ad2c2-e5e0-47ce-87fc-ab15865a3b4c

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Lift
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
variable {I N}
namespace GlobalTheory.CompanionTheory.GE.Lift
theorem _root_.solution (I : Ideal R) (L : ℕ → Ideal (MvPolynomial (Fin (N + 1)) R))
    (hbase : ∀ e, (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) ≤ L e)
    (hsat : ∀ e f, (∀ k, ∃ m : ℕ, X k ^ m * f ∈ L e) → f ∈ L e)
    (hcompat : ∀ e, ∀ f ∈ L e, ∀ k, ∃ m : ℕ, X k ^ m * f ∈
      L (e + 1) ⊔ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R))
    (k e : ℕ) :
    (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ k * L e ≤ L (e + k) := by
  have hstep : ∀ e, I.map (C : R →+* MvPolynomial (Fin (N + 1)) R) * L e ≤ L (e + 1) := by
    intro e
    rw [Ideal.mul_le]
    intro a ha f hf
    apply hsat (e + 1)
    intro j
    obtain ⟨m, hm⟩ := hcompat e f hf j
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hm
    refine ⟨m, ?_⟩
    have hav : a * v ∈ L (e + 1) := by
      refine hbase (e + 1) ?_
      rw [pow_succ', Ideal.map_mul]
      exact Ideal.mul_mem_mul ha hv
    have hsplit : X j ^ m * (a * f) = a * u + a * v := by
      rw [← mul_add, huv]
      ring
    rw [hsplit]
    exact add_mem (Ideal.mul_mem_left _ _ hu) hav
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    calc (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ (k + 1) * L e
        = (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ k *
            ((I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) * L e) := by
          rw [pow_succ, mul_assoc]
      _ ≤ (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ k * L (e + 1) :=
          Ideal.mul_mono_right (hstep e)
      _ ≤ L (e + 1 + k) := ih (e + 1)
      _ = L (e + (k + 1)) := by rw [add_assoc, add_comm 1 k]
end GlobalTheory.CompanionTheory.GE.Lift
