-- Prove2me | solution 1 for GlobalTheory.T.exists_inverse_preserving_adelicLatticeAtPlace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:21:06.48294+00:00
-- url     : https://prove2.me/submissions/89faa2bc-20e9-4756-a7d0-0736495bd1bc

import Mathlib
import Definitions.hex_ff.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlace
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlaceStatement
import Theorems.hex_c0.hex_76.Thm_GlobalTheory_InertLocField_at_liftT
import Theorems.hex_1f.hex_bb.Thm_GlobalTheory_InertLocField_evFin_one_sub
import Theorems.hex_87.hex_51.Thm_GlobalTheory_InertLocField_evT_liftT
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_InertLocField_liftV_mul
import Theorems.hex_68.hex_fc.Thm_GlobalTheory_InertSph_Invert_at_of_mem
import Theorems.hex_a4.hex_50.Thm_GlobalTheory_InertSph_Invert_evT_mem_latV
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_InertSph_Invert_evT_smul
import Theorems.hex_2d.hex_f9.Thm_GlobalTheory_InertSph_Invert_latV_fg
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_InertSph_Invert_latV_le
import Theorems.hex_e7.hex_cc.Thm_GlobalTheory_InertSph_Invert_liftT_evT_of_at
import Theorems.hex_b8.hex_b6.Thm_GlobalTheory_InertSph_Invert_mat_ext
import Theorems.hex_a8.hex_2a.Thm_GlobalTheory_InertSph_Invert_mulVec_liftT
import Theorems.hex_37.hex_ff.Thm_GlobalTheory_InertSph_Invert_mulVec_surj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace GlobalTheory.InertSph
open GlobalTheory.InertLocField GlobalTheory.InertSph.Invert
theorem exists_inv_keeps_latAt : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (W : Spc F E d),
    W.L.IsLattice E → ∀ (v : Pl F) (p : ℕ), (p : 𝓞 F) ∈ v.asIdeal → ∀ c : AF F, IsUnit c →
    ∀ M : Matrix (Fin d) (Fin d) (AE F E), At (evFin F v) (M - c • (1 : Matrix (Fin d) (Fin d) (AE F E))) →
    (∀ z ∈ GlobalTheory.InertSph.latAt W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt W v) →
    (∀ z ∈ GlobalTheory.InertSph.latAt W v, ∃ y ∈ GlobalTheory.InertSph.latAt W v, ∃ y' ∈ GlobalTheory.InertSph.latAt W v, z = M *ᵥ y + p • y') →
    ∃ M' : Matrix (Fin d) (Fin d) (AE F E), M * M' = 1 ∧ M' * M = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt W v, M' *ᵥ z ∈ GlobalTheory.InertSph.latAt W v := by
  intro F E _ _ _ _ _ d W hL v p hp c hc M hMc _ hsurj
  have hN := latV_le hp (latV_fg hL v) M hsurj
  have hS := mulVec_surj hL v (M.map (evT E v)) (fun u hu => by
    obtain ⟨y, -, e⟩ := hN u hu
    exact ⟨y, e⟩)
  have hdet : IsUnit (M.map (evT E v)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 hS)
  set Nv := (M.map (evT E v))⁻¹ with hNv
  set s : AF F := 1 - GlobalTheory.LatVac.liftV v 1 with hs
  have hs0 : evFin F v s = 0 := evFin_one_sub v
  have hss : s * s = s := by
    have he : GlobalTheory.LatVac.liftV v (1 : Fv F v) * GlobalTheory.LatVac.liftV v 1 = GlobalTheory.LatVac.liftV v 1 := by
      rw [← liftV_mul, mul_one]
    rw [hs, sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
  let M' : Matrix (Fin d) (Fin d) (AE F E) :=
    ((↑hc.unit⁻¹ : AF F) * s) • (1 : Matrix (Fin d) (Fin d) (AE F E)) + Nv.map (liftT E v)
  have hM'v : M'.map (evT E v) = Nv := by
    ext i j
    simp only [M', Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, evT_smul, map_mul, hs0,
      mul_zero, zero_smul, zero_add, evT_liftT]
  have hsM : s • M = (s * c) • (1 : Matrix (Fin d) (Fin d) (AE F E)) := by
    have := hMc s hs0
    rw [smul_sub, sub_eq_zero] at this
    rw [this, smul_smul]
  have hmul : M * M' = 1 := by
    apply mat_ext v
    · have h1 : (M * M').map (evT E v) = M.map (evT E v) * M'.map (evT E v) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      rw [h1, hM'v, hNv, Matrix.mul_nonsing_inv _ hdet]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply, hij]
    · rw [← hs, ← Matrix.smul_mul, hsM, Matrix.smul_mul, Matrix.one_mul]
      simp only [M', smul_add, smul_smul]
      have h0 : (s * c) • Nv.map (liftT E v) = 0 := by
        ext i j
        rw [Matrix.smul_apply, Matrix.map_apply, mul_comm, mul_smul, at_liftT v _ s hs0, smul_zero, Matrix.zero_apply]
      rw [h0, add_zero]
      congr 1
      rw [mul_assoc, ← mul_assoc c, hc.mul_val_inv, one_mul, hss]
  refine ⟨M', hmul, mul_eq_one_comm.1 hmul, fun z hz => ?_⟩
  obtain ⟨y, hy, hu⟩ := hN _ (evT_mem_latV hz)
  have hz' : z = fun i => liftT E v (evT E v (z i)) := funext fun i => (liftT_evT_of_at (at_of_mem hz i)).symm
  rw [hz', mulVec_liftT, hM'v]
  have : (fun i => evT E v (z i)) = (M.map (evT E v)) *ᵥ y := hu
  rw [this, Matrix.mulVec_mulVec, hNv, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact hy
end GlobalTheory.InertSph
end
end
end
end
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (W : Spc F E d),
    W.L.IsLattice E → ∀ (v : Pl F) (p : ℕ), (p : 𝓞 F) ∈ v.asIdeal → ∀ c : AF F, IsUnit c →
    ∀ M : Matrix (Fin d) (Fin d) (AE F E), At (evFin F v) (M - c • (1 : Matrix (Fin d) (Fin d) (AE F E))) →
    (∀ z ∈ GlobalTheory.InertSph.latAt W v, M *ᵥ z ∈ GlobalTheory.InertSph.latAt W v) →
    (∀ z ∈ GlobalTheory.InertSph.latAt W v, ∃ y ∈ GlobalTheory.InertSph.latAt W v, ∃ y' ∈ GlobalTheory.InertSph.latAt W v, z = M *ᵥ y + p • y') →
    ∃ M' : Matrix (Fin d) (Fin d) (AE F E), M * M' = 1 ∧ M' * M = 1 ∧
      ∀ z ∈ GlobalTheory.InertSph.latAt W v, M' *ᵥ z ∈ GlobalTheory.InertSph.latAt W v := by
  first | exact @GlobalTheory.InertSph.exists_inv_keeps_latAt | exact GlobalTheory.InertSph.exists_inv_keeps_latAt | (intros; apply GlobalTheory.InertSph.exists_inv_keeps_latAt <;> assumption)
