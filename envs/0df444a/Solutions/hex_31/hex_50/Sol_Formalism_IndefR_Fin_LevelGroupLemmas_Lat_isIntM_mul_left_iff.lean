-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.isIntM_mul_left_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:20:33.887834+00:00
-- url     : https://prove2.me/submissions/f181e649-10a1-493f-90ec-c1e000d2be74

import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct

theorem aux_dec {D : D7} (x : AE D) : x = liftI (infPart D x) + lift (finPart D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [liftI, lift]
  | tmul a e =>
    show a ⊗ₜ[D.host.F] e = (pairA D.host.F a.1 0) ⊗ₜ[D.host.F] e + (pairA D.host.F 0 a.2) ⊗ₜ[D.host.F] e
    rw [← TensorProduct.add_tmul]
    congr 1
    exact Prod.ext (by show a.1 = a.1 + 0; rw [add_zero]) (by show a.2 = 0 + a.2; rw [zero_add])
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, liftI, lift]
    abel

theorem aux_fin {D : D7} (w : Af D.host.F ⊗[D.host.F] D.host.E) : finPart D (lift w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp [lift]
  | tmul a e => rfl
  | add x y hx hy => rw [lift_add, map_add, hx, hy]

theorem aux_lmul {D : D7} (u w : Af D.host.F ⊗[D.host.F] D.host.E) : (lift u : AE D) * lift w = lift (u * w) := by
  induction u using TensorProduct.induction_on with
  | zero => rw [lift_zero, zero_mul, zero_mul, lift_zero]
  | add x y hx hy => rw [lift_add, add_mul, add_mul, lift_add, hx, hy]
  | tmul a e =>
    induction w using TensorProduct.induction_on with
    | zero => rw [lift_zero, mul_zero, mul_zero, lift_zero]
    | add x y hx hy => rw [lift_add, mul_add, mul_add, lift_add, hx, hy]
    | tmul b f =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      show (pairA D.host.F 0 a ⊗ₜ[D.host.F] e : AE D) * (pairA D.host.F 0 b ⊗ₜ[D.host.F] f) = pairA D.host.F 0 (a * b) ⊗ₜ[D.host.F] (e * f)
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      congr 1
      exact Prod.ext (by show (0 : Ainf D.host.F) * 0 = 0; rw [mul_zero]) rfl

theorem aux_comm {D : D7} (y : EAf D) :
    (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E) ((Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a e => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem aux_comm' {D : D7} (y : Af D.host.F ⊗[D.host.F] D.host.E) :
    (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) ((Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E) y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a e => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem aux_toLift {D : D7} (y : EAf D) : toEAf D (liftE y) = y := by
  show (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E) (finPart D (lift ((Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F)) y))) = y
  rw [aux_fin, aux_comm]

theorem aux_Emul {D : D7} (y y' : EAf D) : (liftE y : AE D) * liftE y' = liftE (y * y') := by
  unfold Formalism.IndefR.Fin.LevelGroupLemmas.Lat.liftE
  rw [aux_lmul, map_mul]

theorem aux_eqlift {D : D7} (x : AE D) (hx : infPart D x = 0) : x = lift (finPart D x) := by
  have h := aux_dec x
  rw [hx] at h
  have z : (liftI (0 : Ainf D.host.F ⊗[D.host.F] D.host.E) : AE D) = 0 := by simp [liftI]
  rw [z, zero_add] at h
  exact h
open Formalism.IndefR.Fin.LevelGroupLemmas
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem _root_.solution {a b : ℕ} (N : Matrix (Fin b) (Fin a) (EAf D))
    (y : GL (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) : IsIntM (intM y * N) ↔ IsIntM N  := by
  have close : ∀ {a b : ℕ} (z : GL (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) (M : Matrix (Fin b) (Fin a) (EAf D)), IsIntM M → IsIntM (intM (z : GL (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) * M) := by
    intro a b z M hM i j
    rw [Matrix.mul_apply]
    exact sum_mem (fun k _ => mul_mem (SetLike.coe_mem _) (hM k j))
  constructor
  · intro h
    have := close y⁻¹ _ h
    have e : intM (y⁻¹ : GL (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) * (intM y * N) = N := by
      rw [← Matrix.mul_assoc]
      have : intM (y⁻¹ : GL (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) * intM y = 1 := by
        have h2 : ((y⁻¹ : GL (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) : Matrix (Fin b) (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E))
            * (y : Matrix (Fin b) (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) = 1 := Units.inv_mul y
        have h3 := congrArg (fun M => M.map (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype) h2
        simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h3
        exact h3
      rw [this, Matrix.one_mul]
    rwa [e] at this
  · intro h
    exact close y N h

