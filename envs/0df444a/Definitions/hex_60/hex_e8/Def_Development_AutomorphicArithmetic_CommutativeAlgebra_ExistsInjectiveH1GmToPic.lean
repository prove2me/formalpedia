-- Prove2me | Definitions.hex_60.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsInjectiveH1GmToPic
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsInjectiveH1GmToPic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T23:09:20.671875+00:00
-- url     : https://prove2.me/theorems/60e86130-a205-53f5-9cda-cd0e00f51123
-- title:
--   Exists Injective H1 Gm To Pic
-- statement:
--   Definitions and structural lemmas for Exists Injective H1 Gm To Pic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsInjectiveH1GmToPic.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicMain
import Definitions.hex_15.hex_72.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicUnit
import Definitions.hex_7a.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUniqueSectionOfEtaleFaithfullyFlatDescent
import Definitions.hex_7f.hex_57.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_UnitSectionsMultiplicativeGroupBijectiveAffine
import Definitions.hex_48.hex_3b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupOneCocycleEtaleLocallyCobound
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_T_chosenInjectiveResolutionEtaleSheaf_sections_exactness
import Theorems.hex_f3.hex_84.Thm_UpperTheory_PicD_Data_Rel_congr
import Theorems.hex_00.hex_7d.Thm_UpperTheory_PicD_unitSec_mul
import Theorems.hex_1e.hex_7b.Thm_UpperTheory_PicD_unitSec_res
import Theorems.hex_ef.hex_fc.Thm_UpperTheory_existsUnique_section_of_etale_faithfullyFlat_descent
import Theorems.hex_95.hex_4b.Thm_UpperTheory_unitSections_multiplicativeGroup_bijective_affine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace UpperTheory.PicD
def SF (F : Shv ℤ) : CommRingCat.{0} ⥤ AddCommGrpCat.{1} :=
  Scheme.Spec.rightOp ⋙ F.obj ⋙ forget₂ (ModuleCat.{1} (ULift.{1} ℤ)) AddCommGrpCat.{1}
def SFd {F G : Shv ℤ} (φ : F ⟶ G) : SF F ⟶ SF G :=
  Functor.whiskerLeft _ (Functor.whiskerRight φ.hom _)
theorem res_res (F : Shv ℤ) {R S T : CommRingCat.{0}} (f : R ⟶ S) (g : S ⟶ T) (x : Sec F (Spec R)) :
    (Sec.res (Spec.map g) (Sec.res (Spec.map f) x) : Sec F (Spec T)) = Sec.res (Spec.map (f ≫ g)) x := by
  show (F.obj.map (Spec.map g).op).hom ((F.obj.map (Spec.map f).op).hom x) =
    (F.obj.map (Spec.map (f ≫ g)).op).hom x
  rw [Spec.map_comp, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
def uS (R : CommRingCat.{0}) (u : Rˣ) : Sec Gm (Spec R) :=
  unitSec (Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom u)
theorem uS_mul (R : CommRingCat.{0}) (u v : Rˣ) : uS R (u * v) = uS R u + uS R v := by
  unfold uS
  rw [map_mul, unitSec_mul]
theorem uS_res {R S : CommRingCat.{0}} (f : R ⟶ S) (u : Rˣ) :
    Sec.res (Spec.map f) (uS R u) = uS S (Units.map f.hom.toMonoidHom u) := by
  unfold uS
  rw [unitSec_res]
  congr 1
  ext
  change ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom (u : R) =
    (f ≫ (Scheme.ΓSpecIso S).inv).hom (u : R)
  rw [Scheme.ΓSpecIso_inv_naturality]
theorem uS_bij (R : CommRingCat.{0}) : Function.Bijective (uS R) := by
  have h2 : Function.Bijective (Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom) := by
    let e : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
    exact (Units.mapEquiv e.toMulEquiv).bijective
  have h1 : Function.Bijective (unitSec (U := Spec R)) := UpperTheory.unitSections_multiplicativeGroup_bijective_affine R
  exact h1.comp h2
def PD : Data where
  S0 := SF ((res ℤ Gm).X 0)
  S1 := SF ((res ℤ Gm).X 1)
  d := SFd ((res ℤ Gm).d 0 1)
  ι R := AddMonoidHom.mk' (fun u => (Sec.map (resι ℤ Gm) (uS R u.toMul) : Sec ((res ℤ Gm).X 0) (Spec R)))
    (fun u v => by
      show (Sec.map (resι ℤ Gm) (uS R (u.toMul * v.toMul)) : Sec ((res ℤ Gm).X 0) (Spec R)) = _
      rw [uS_mul]
      exact map_add _ _ _)
  ι_nat {R R'} f u := by
    have h := congrArg (fun φ => φ.hom (uS R u)) ((resι ℤ Gm).hom.naturality (Spec.map f).op)
    refine Eq.trans h.symm ?_
    show (Sec.map (resι ℤ Gm) (Sec.res (Spec.map f) (uS R u)) : Sec ((res ℤ Gm).X 0) (Spec R')) = _
    rw [uS_res]
    rfl
  ι_inj R u v h := by
    have h1 := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness ℤ Gm (Spec R)).2.1 h
    exact Additive.toMul.injective ((uS_bij R).1 h1)
  d_eq_zero R w := by
    have h := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness ℤ Gm (Spec R)).1 w
    constructor
    · intro h0
      obtain ⟨a, ha⟩ := h.1 h0
      obtain ⟨u, rfl⟩ := (uS_bij R).2 a
      exact ⟨Additive.ofMul u, ha⟩
    · rintro ⟨u, hu⟩
      exact h.2 ⟨_, hu⟩
  glue A C _ _ _ _ _ w hw := (UpperTheory.existsUnique_section_of_etale_faithfullyFlat_descent ℤ ((res ℤ Gm).X 0) A C w hw).exists
  sep A C _ _ _ _ _ y y' hy := by
    refine (UpperTheory.existsUnique_section_of_etale_faithfullyFlat_descent ℤ ((res ℤ Gm).X 1) A C _ ?_).unique (y₁ := y) (y₂ := y') rfl hy.symm
    have hc : CommRingCat.ofHom (algebraMap A C) ≫ CommRingCat.ofHom (i1 A C).toRingHom =
        CommRingCat.ofHom (algebraMap A C) ≫ CommRingCat.ofHom (i2 A C).toRingHom := by
      ext a
      exact ((i1 A C).commutes a).trans ((i2 A C).commutes a).symm
    have hk : ∀ (y0 : Sec ((res ℤ Gm).X 1) (Spec (CommRingCat.of A))),
        (Sec.res (Spec.map (CommRingCat.ofHom (i1 A C).toRingHom))
          (Sec.res (Spec.map (CommRingCat.ofHom (algebraMap A C))) y0) :
            Sec ((res ℤ Gm).X 1) (Spec (CommRingCat.of (TensorProduct A C C)))) =
        Sec.res (Spec.map (CommRingCat.ofHom (i2 A C).toRingHom))
          (Sec.res (Spec.map (CommRingCat.ofHom (algebraMap A C))) y0) := fun y0 => by
      rw [res_res, res_res, hc]
    exact hk y
end UpperTheory.PicD


