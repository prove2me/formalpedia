-- Prove2me | Definitions.hex_3b.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveAdelic
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveAdelic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T21:18:37.310515+00:00
-- url     : https://prove2.me/theorems/3bba3ab6-ace3-5d8b-bacb-a8a66b9dc025
-- title:
--   Curve Adelic
-- statement:
--   Definitions and structural lemmas for Curve Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveAdelic.lean

import Mathlib
import Definitions.hex_1e.hex_9c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_QuotEqZeroOfNotPrimeDivisor
import Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def
import Theorems.hex_69.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_toPlace_valuation
import Theorems.hex_e0.hex_ef.Thm_GroundTheory_Arith_SchemeCoh_divisorEquiv_apply_toPlace
import Theorems.hex_44.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_mem_L_divisorEquiv
import Theorems.hex_51.hex_43.Thm_GroundTheory_Arith_SchemeCoh_mem_boundedRepartitions
import Theorems.hex_9f.hex_f3.Thm_GroundTheory_Arith_SchemeCoh_mem_globalL
import Theorems.hex_6a.hex_05.Thm_GroundTheory_Arith_SchemeCoh_placeEquiv_apply
import Theorems.hex_ae.hex_32.Thm_GroundTheory_FunctionField_Divisor_mem_A
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.divisorEquiv_apply_toPlace
attribute [local simp] GroundTheory.Arith.SchemeCoh.placeEquiv_apply
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology Module
universe w' u
namespace GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNoetherian X] [IsNormalScheme X] [IsProper (X ↘ Spec (.of k))]
  [IsFunctionField k X.functionField] (hX : topologicalKrullDim X ≤ 1)
noncomputable def toRepartition (a : repartitions k X) : Repartition k X.functionField :=
  Repartition.mk (fun v => a.1 ((placeEquiv (k := k) hX).symm v)) (by
    refine (a.2.image (placeEquiv (k := k) hX)).subset fun v hv => ?_
    refine ⟨(placeEquiv (k := k) hX).symm v, ?_, Equiv.apply_symm_apply _ _⟩
    intro h
    apply hv
    obtain ⟨Z, rfl⟩ := (placeEquiv (k := k) hX).surjective v
    rw [Equiv.symm_apply_apply] at h ⊢
    exact (Z.mem_toPlace_ring _).mpr h)
omit [IsFunctionField k X.functionField] in
lemma toRepartition_apply_toPlace (a : repartitions k X) (Z : PrimeDivisor X) :
    toRepartition (k := k) hX a Z.toPlace = a.1 Z := by
  rw [toRepartition, Repartition.mk_apply, ← placeEquiv_apply hX, Equiv.symm_apply_apply]
noncomputable def repartitionEquiv : repartitions k X ≃ₗ[k] Repartition k X.functionField where
  toFun := toRepartition hX
  invFun b := ⟨fun Z => b Z.toPlace, by
    refine ((Repartition.finite_not_mem b).preimage
      (PrimeDivisor.toPlace_injective (k := k)).injOn).subset fun Z hZ => ?_
    intro h
    exact hZ ((Z.mem_toPlace_ring _).mp h)⟩
  map_add' a b := Repartition.ext fun v => by
    simp only [toRepartition, Repartition.mk_apply, Repartition.add_apply]
    rfl
  map_smul' c a := Repartition.ext fun v => by
    simp only [toRepartition, Repartition.mk_apply, Repartition.smul_apply, RingHom.id_apply]
    change c • a.1 _ = _
    rw [Algebra.smul_def]
  left_inv a := Subtype.ext (funext fun Z => toRepartition_apply_toPlace hX a Z)
  right_inv b := Repartition.ext fun v => by
    obtain ⟨Z, rfl⟩ := PrimeDivisor.toPlace_surjective (k := k) hX v
    exact toRepartition_apply_toPlace hX _ Z
lemma map_boundedRepartitions (D : WeilDivisor X) :
    (boundedRepartitions k D).map (repartitionEquiv (k := k) hX).toLinearMap =
      Divisor.A (divisorEquiv (k := k) hX D) := by
  ext b
  rw [Submodule.mem_map_equiv, mem_boundedRepartitions, Divisor.mem_A]
  constructor
  · intro h v
    obtain ⟨Z, rfl⟩ := PrimeDivisor.toPlace_surjective (k := k) hX v
    have := (Z.mem_divisorSubgroup D _).mp (h Z)
    rw [PrimeDivisor.toPlace_valuation, divisorEquiv_apply_toPlace]
    exact this
  · intro h Z
    rw [PrimeDivisor.mem_divisorSubgroup]
    have := h Z.toPlace
    rwa [PrimeDivisor.toPlace_valuation, divisorEquiv_apply_toPlace] at this
lemma map_range_diagRepartition :
    (LinearMap.range (diagRepartition k X)).map (repartitionEquiv (k := k) hX).toLinearMap =
      Repartition.principal k X.functionField := by
  rw [← LinearMap.range_comp]
  congr 1
noncomputable def repartitionQuotientEquiv (D : WeilDivisor X) :
    (repartitions k X ⧸ (boundedRepartitions k D ⊔ LinearMap.range (diagRepartition k X))) ≃ₗ[k]
      (Repartition k X.functionField ⧸
        (Divisor.A (divisorEquiv (k := k) hX D) ⊔ Repartition.principal k X.functionField)) :=
  Submodule.Quotient.equiv _ _ (repartitionEquiv (k := k) hX) (by
    rw [Submodule.map_sup, map_boundedRepartitions, map_range_diagRepartition])
lemma globalL_eq (D : WeilDivisor X) :
    globalL k D = Divisor.L (divisorEquiv (k := k) hX D) := by
  ext f
  rw [mem_globalL, mem_L_divisorEquiv]
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
noncomputable def divisorH0EquivL (D : WeilDivisor X) :
    Sheaf.H.{w'} (modulesAb (divisorSheaf D)) 0 ≃ₗ[k] Divisor.L (divisorEquiv (k := k) hX D) :=
  (divisorH0Equiv k D).trans (LinearEquiv.ofEq _ _ (globalL_eq hX D))
noncomputable def divisorH1EquivAdelic (D : WeilDivisor X) :
    Sheaf.H.{w'} (modulesAb (divisorSheaf D)) 1 ≃ₗ[k]
      (Repartition k X.functionField ⧸
        (Divisor.A (divisorEquiv (k := k) hX D) ⊔ Repartition.principal k X.functionField)) :=
  (divisorH1Equiv k hX D).trans (repartitionQuotientEquiv hX D)
end GroundTheory.Arith.SchemeCoh


