-- Prove2me | Definitions.hex_55.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGCls
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGCls
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:21:19.485305+00:00
-- url     : https://prove2.me/theorems/55cdf9a5-5518-5472-8079-e0fd770da652
-- title:
--   Fin GCls
-- statement:
--   Definitions and structural lemmas for Fin GCls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGCls.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e5.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJClassFin
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
open scoped TensorProduct
def qm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : R} {b : S} (h : f a = b) : Lsq R a →+* Lsq S b where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp [h]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
section Ten
variable {F : Type} [Field F] (Δ : F) (R : Type) [CommRing R] [Algebra F R]
def rho : Lsq R (algebraMap F R Δ) →+* R ⊗[F] Lsq F Δ where
  toFun x := x.re ⊗ₜ[F] 1 + x.im ⊗ₜ[F] QuadraticAlgebra.omega
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, Algebra.TensorProduct.one_def]
  map_mul' x y := by
    have h : (QuadraticAlgebra.omega : Lsq F Δ) * QuadraticAlgebra.omega = Δ • 1 := by
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.add_tmul, h, mul_one, one_mul, zero_mul, TensorProduct.zero_tmul, add_zero, ← TensorProduct.smul_tmul]
    simp only [Algebra.smul_def, mul_assoc]
    abel
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, TensorProduct.add_tmul]; abel
def psi : R ⊗[F] Lsq F Δ →+* Lsq R (algebraMap F R Δ) :=
  (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom F R (Lsq R (algebraMap F R Δ)))
    { qm (algebraMap F R) rfl with
      commutes' := fun r => by ext <;> simp [qm, QuadraticAlgebra.algebraMap_eq, IsScalarTower.algebraMap_apply F R (Lsq R (algebraMap F R Δ))] }
    fun _ _ => Commute.all _ _).toRingHom
def sg : Lsq F Δ →ₐ[F] Lsq F Δ :=
  { starRingEnd (Lsq F Δ) with commutes' := fun r => by ext <;> simp [QuadraticAlgebra.algebraMap_eq, starRingEnd_apply] }
end Ten
section Adel
open PI.UJClassFin
variable {F : Type} [Field F] [NumberField F] (Δ : F)
def evf (v : Pl F) : Af F ⊗[F] Lsq F Δ →+* Lsq (Kv v) (cv v Δ) :=
  (qm (evalV F v).toRingHom ((evalV F v).commutes Δ)).comp (psi Δ (Af F))
def eva (v : Pl F) : Lsq (AF F) (algebraMap F (AF F) Δ) →+* Lsq (Kv v) (cv v Δ) :=
  qm ((evalV F v).comp (sndA F)).toRingHom (((evalV F v).comp (sndA F)).commutes Δ)
def ev (v : Pl F) : AF F ⊗[F] Lsq F Δ →+* Lsq (Kv v) (cv v Δ) := (eva Δ v).comp (psi Δ (AF F))
end Adel
section Main
open PI.UJClassFin
variable {F : Type} [Field F] [NumberField F] (Δ : F) [Fact (∀ r : F, r ^ 2 ≠ Δ + 0 * r)]
instance : NumberField (Lsq F Δ) := NumberField.of_module_finite F _
abbrev HH : Type := HA (AF F) (sg Δ) (1 : Matrix (Fin 3) (Fin 3) (Lsq F Δ))
def phi (v : Pl F) : HH Δ →* Matrix (Fin 3) (Fin 3) (Lsq (Kv v) (cv v Δ)) where
  toFun h := ((HA.mat (AF F) (sg Δ) 1 h : GL (Fin 3) _) : Matrix (Fin 3) (Fin 3) (AF F ⊗[F] Lsq F Δ)).map (ev Δ v)
  map_one' := by
    rw [HA_mat_one, Units.val_one]; exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' a b := by
    rw [HA_mat_mul, Units.val_mul]; exact Matrix.map_mul
end Main
end UpperTheory.V.Z.Sym.Glob


