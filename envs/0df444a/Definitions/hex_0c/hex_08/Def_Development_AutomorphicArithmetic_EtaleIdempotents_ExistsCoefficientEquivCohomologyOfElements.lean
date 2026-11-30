-- Prove2me | Definitions.hex_0c.hex_08.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsCoefficientEquivCohomologyOfElements
-- name    : Development_AutomorphicArithmetic_EtaleIdempotents_ExistsCoefficientEquivCohomologyOfElements
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:48:53.666115+00:00
-- url     : https://prove2.me/theorems/0c085254-c2ac-52aa-81e9-28201537dbe3
-- title:
--   Exists Coefficient Equiv Cohomology Of Elements
-- statement:
--   Definitions and structural lemmas for Exists Coefficient Equiv Cohomology Of Elements, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/ExistsCoefficientEquivCohomologyOfElements.lean

import Definitions.hex_14.hex_32.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap
import Theorems.hex_28.hex_2e.Thm_CrystallineSemistableComparison_P_mapH_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
namespace UpperTheory.CmpR
variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R]
noncomputable def ulF (F : C ⥤ ModuleCat.{0} R) : Coef C where
  obj A := AddCommGrpCat.of (ULift.{1} (F.obj A))
  map φ := AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((F.map φ).hom.toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))
  map_id A := by
    ext x
    simp [AddEquiv.ulift]
  map_comp φ ψ := by
    ext x
    simp [AddEquiv.ulift]
noncomputable def cmp (P : C ⥤ Type) (F : C ⥤ ModuleCat.{0} R) :
    Mor (elF P (zm (ulF F))) (CategoryOfElements.π P ⋙ F) (Int.castRingHom R) where
  G := 𝟭 _
  τ T :=
    { toFun := fun x => ULift.down x
      map_add' := fun _ _ => rfl
      map_smul' := fun n x => by
        change ULift.down (n • (x : ULift.{1} (F.obj T.1))) = (n : R) • ULift.down x
        rw [ULift.smul_down, Int.cast_smul_eq_zsmul] }
  nat _ _ := rfl
theorem cmp_bij (P : C ⥤ Type) (F : C ⥤ ModuleCat.{0} R) (n : ℕ) :
    Function.Bijective ((cmp P F).hom.f n) := by
  constructor
  · intro a b hab
    funext s
    exact ULift.down_injective (congrFun hab s)
  · intro b
    exact ⟨fun s => ULift.up (b s), rfl⟩
theorem cmpH_bij (P : C ⥤ Type) (F : C ⥤ ModuleCat.{0} R) (j : ℕ) :
    Function.Bijective ((cmp P F).hom.mapH j) :=
  CrystallineSemistableComparison.P.mapH_bij _ (cmp_bij P F) j
noncomputable def cmpE (P : C ⥤ Type) (F : C ⥤ ModuleCat.{0} R) (j : ℕ) :
    TH P (ulF F) j ≃+ CH.H (CategoryOfElements.π P ⋙ F) j :=
  AddEquiv.ofBijective ((cmp P F).hom.mapH j).toAddMonoidHom (cmpH_bij P F j)
end UpperTheory.CmpR


