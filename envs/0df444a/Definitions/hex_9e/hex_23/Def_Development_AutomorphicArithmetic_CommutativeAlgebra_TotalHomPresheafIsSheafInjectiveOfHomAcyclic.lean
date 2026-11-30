-- Prove2me | Definitions.hex_9e.hex_23.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomPresheafIsSheafInjectiveOfHomAcyclic
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomPresheafIsSheafInjectiveOfHomAcyclic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:47:59.792568+00:00
-- url     : https://prove2.me/theorems/9e2361c7-c295-55b6-ac11-2894f9400db0
-- title:
--   Total Hom Presheaf Is Sheaf Injective Of Hom Acyclic
-- statement:
--   Definitions and structural lemmas for Total Hom Presheaf Is Sheaf Injective Of Hom Acyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TotalHomPresheafIsSheafInjectiveOfHomAcyclic.lean

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
noncomputable section
variable {B : Scheme.{0}} {q : ℕ}
def prL (K I : Cx (ZMod q)) (n p : ℤ) :
    Cochain K I n →ₗ[ULift.{1} (ZMod q)] (K.X p ⟶ I.X (p + n)) where
  toFun α := α.v p (p + n) rfl
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
def mkC {K I : Cx (ZMod q)} {n : ℤ} (f : ∀ p, K.X p ⟶ I.X (p + n)) : Cochain K I n :=
  Cochain.mk fun p r h => f p ≫ eqToHom (by rw [h])
theorem mkC_v {K I : Cx (ZMod q)} {n : ℤ} (f : ∀ p, K.X p ⟶ I.X (p + n)) (p : ℤ) :
    (mkC f).v p (p + n) rfl = f p := by
  simp [mkC]
theorem coch_ext {K I : Cx (ZMod q)} {n : ℤ} {a b : Cochain K I n}
    (h : ∀ p, a.v p (p + n) rfl = b.v p (p + n) rfl) : a = b := by
  refine Cochain.ext _ _ fun p r hpr => ?_
  subst hpr
  exact h p
def asm {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M] {K I : Cx (ZMod q)} {n : ℤ}
    (f : ∀ p, M →ₗ[ULift.{1} (ZMod q)] (K.X p ⟶ I.X (p + n))) :
    M →ₗ[ULift.{1} (ZMod q)] Cochain K I n where
  toFun x := mkC fun p => f p x
  map_add' x y := coch_ext fun p => by
    rw [Cochain.add_v, mkC_v, mkC_v, mkC_v, map_add]
  map_smul' r x := coch_ext fun p => by
    rw [RingHom.id_apply, Cochain.smul_v, mkC_v, mkC_v, map_smul]
theorem asm_v {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M] {K I : Cx (ZMod q)} {n : ℤ}
    (f : ∀ p, M →ₗ[ULift.{1} (ZMod q)] (K.X p ⟶ I.X (p + n))) (x : M) (p : ℤ) :
    (asm f x).v p (p + n) rfl = f p x :=
  mkC_v (fun p => f p x) p
theorem preL_v {K K' I : Cx (ZMod q)} (f : K' ⟶ K) (n p : ℤ) (α : Cochain K I n) :
    (preL f I n α).v p (p + n) rfl = f.f p ≫ α.v p (p + n) rfl := by
  change ((Cochain.ofHom f).comp α (zero_add n)).v p (p + n) rfl = _
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
def fanTP (C : B.Etale ⥤ Cx (ZMod q)) (I : Cx (ZMod q)) (n : ℤ) :
    Fan (fun p : ℤ => HP (C ⋙ HomologicalComplex.eval _ _ p) (I.X (p + n))) :=
  Fan.mk (TP C I n) fun p =>
    { app := fun U => ModuleCat.ofHom (prL (C.obj U.unop) I n p)
      naturality := fun U V a => by
        refine ModuleCat.hom_ext (LinearMap.ext fun α => ?_)
        exact preL_v (C.map a.unop) n p α }
def fanLim (C : B.Etale ⥤ Cx (ZMod q)) (I : Cx (ZMod q)) (n : ℤ) : IsLimit (fanTP C I n) :=
  mkFanLimit _
    (fun s =>
      { app := fun U => ModuleCat.ofHom (asm (K := C.obj U.unop) (I := I) (n := n) fun p => ((s.proj p).app U).hom)
        naturality := fun U V a => by
          refine ModuleCat.hom_ext (LinearMap.ext fun x => coch_ext fun p => ?_)
          have h := congrArg (fun t => t.hom x) ((s.proj p).naturality a)
          exact (asm_v (K := C.obj V.unop) (I := I) (n := n) (fun p => ((s.proj p).app V).hom) _ p).trans
            (h.trans ((congrArg (fun t => (C.map a.unop).f p ≫ t)
              (asm_v (K := C.obj U.unop) (I := I) (n := n) (fun p => ((s.proj p).app U).hom) x p).symm).trans
              (preL_v (C.map a.unop) n p _).symm)) })
    (fun s p => by
      ext U x
      exact asm_v (K := C.obj U.unop) (I := I) (n := n) (fun p => ((s.proj p).app U).hom) x p)
    (fun s m hm => by
      ext U x
      refine coch_ext fun p => ?_
      refine Eq.trans ?_ (asm_v (K := C.obj U.unop) (I := I) (n := n) (fun p => ((s.proj p).app U).hom) x p).symm
      rw [← hm p]
      rfl)
end


