-- Prove2me | Definitions.hex_74.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsoIffAt
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsoIffAt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:07.997243+00:00
-- url     : https://prove2.me/theorems/74db09bc-e2a1-4276-a739-6bac425f78bf
-- title:
--   Torsion Iso Iff At
-- statement:
--   Definitions and structural lemmas for Torsion Iso Iff At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionIsoIffAt.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_68.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_UniformTorsionIsomorphism
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCpOfGenericPolarisation
import Definitions.hex_ac.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotWeilIsGrpPullbackNoncomm
import Theorems.hex_ef.hex_c0.Thm_GlobalTheory_DegActCompare_psiW0_host_iff
import Theorems.hex_2b.hex_61.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformTorsionIsomorphism_toGen_fst
import Theorems.hex_30.hex_2f.Thm_GlobalTheory_SymExtend_surjective_cube_of_generic
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_59.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PelUnifCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped CategoryTheory.Obj
theorem cubical_eq {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
    (hs : Function.Surjective (G3 G).hom.appTop.hom) {M : RigLB G} (c c' : CubicalStr G M) : c = c' := by
  have h : LB.Gen.Corr M.L _ _ _ _ c.t c'.t :=
    AbLaw.Cube.corr_of_val_section M.isLB hs (lift 1 (lift 1 1))
      (φ := thφ G (x3 G)) (ε := thε) (φ' := thφ G (x3 G)) (ε' := thε) (fun _ _ _ => rfl) c.isGen c'.isGen
      fun _ _ hJ => ((isCub_cubV c hJ).face 1 1).trans ((isCub_cubV c' hJ).face 1 1).symm
  have e : c.t = c'.t := TorusExt.gen_ext_val M.isLB (φ := thφ G (x3 G)) (ε := thε) c.isGen c'.isGen
    fun _ _ hJ => val_corr hJ h _
  cases c
  cases c'
  cases e
  rfl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {t : SAB H (Sp R)}
theorem cubG_heq (P : PELUnif I t) : HEq P.U.cubG t.cub := by
  have := P.U.smooth
  have hs := SymExtend.surjective_cube_of_generic GlobalTheory.globalFns_holds t.G P.A.isAb P.U.gen
  have key : ∀ (M : RigLB t.G) (c : CubicalStr t.G M), M = t.PP → HEq c t.cub := by
    rintro M c rfl
    exact heq_of_eq (cubical_eq hs c t.cub)
  exact key _ _ P.bundle
def pelEquiv (I : Ideal R) (t : SAB H (Sp R)) : PELUnif I t ≃ UniformTorsionIsomorphism.PELUnif I t where
  toFun P :=
    { dat := { D := P.D, mod := P.mod, ac := P.oD, through := (DegActCompare.psiW0_host_iff H P.oD).1 P.w0 }
      unif := { A := P.A, actA := P.oA, U := P.U, LG_eq := P.bundle, cub_eq := cubG_heq P, lin := P.lin } }
  invFun Q :=
    { D := Q.dat.D, mod := Q.dat.mod, oD := Q.dat.ac, A := Q.unif.A, oA := Q.unif.actA, U := Q.unif.U
      bundle := Q.unif.LG_eq, lin := Q.unif.lin
      w0 := (DegActCompare.psiW0_host_iff H Q.dat.ac).2 Q.dat.through }
  left_inv _ := rfl
  right_inv _ := rfl
variable (P : PELUnif I t) (F : Type) [Field F] [Algebra (FractionRing R) F]
abbrev genMap : P.A.A.left ⟶ t.G.left := P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R)
theorem genMap_cart : IsGrpPullback P.A.A t.G (jK R) (genMap P) := by
  have := P.U.gen_hom
  have : IsMonHom P.U.gen.symm.hom := by show IsMonHom P.U.gen.inv; infer_instance
  exact ((isGrpPullback_of_iso P.U.gen.symm).comp (isGrpPullback_pullback t.G (jK R))).congr (Category.id_comp _) rfl
abbrev pt (x : TF (R := R) F ⟶ t.G) : TFK (R := R) F ⟶ P.A.A := (pelEquiv I t P).unif.ptA F x
theorem pt_left (x : TF (R := R) F ⟶ t.G) : (pt P F x).left ≫ genMap P = x.left := by
  have hi : P.U.gen.hom.left ≫ P.U.gen.inv.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  show ((UniformTorsionIsomorphism.toGen x).left ≫ P.U.gen.hom.left) ≫ P.U.gen.inv.left ≫ _ = _
  rw [Category.assoc, ← Category.assoc P.U.gen.hom.left, hi, Category.id_comp]
  exact UniformTorsionIsomorphism.toGen_fst x
theorem ext_genMap {x y : TFK (R := R) F ⟶ P.A.A} (h : x.left ≫ genMap P = y.left ≫ genMap P) : x = y :=
  Over.OverMorphism.ext ((genMap_cart P).1.hom_ext h (by rw [Over.w x, Over.w y]))
def ptEquiv : (TF (R := R) F ⟶ t.G) ≃* (TFK (R := R) F ⟶ P.A.A) :=
  MulEquiv.symm
    { pushHom (genMap_cart P) (TFK (R := R) F) with
      invFun := pt P F
      left_inv := fun _ => ext_genMap P F (pt_left P F _)
      right_inv := fun x => Over.OverMorphism.ext (pt_left P F x) }
def TorsionIsoAt (k : ℕ) : Prop :=
  letI := H.starRing
  ∃ f : QkPt P.D.toPre F k → (TFK (R := R) F ⟶ P.A.A),
    (∀ p x, P.ToA F k p x ↔ x = f p) ∧ (∀ x, x ^ k = 1 → ∃ p, f p = x) ∧
    (∀ p p', f p = f p' ↔ QkPt.Equiv P.D.toPre F p p') ∧
    (∀ p p' p'', Geo.Tor.QkAdd p p' p'' → f p'' = f p * f p') ∧
    (∀ a p p', QkAct P.oD a p p' → f p' = f p ≫ P.oA.act a) ∧
    ∀ p p' (z : Fˣ), WeilQkIs P.D.toPre F k p p' z ↔ WeilIs P.A.A P.A.L k (f p) (f p') (unitOn z)
end GlobalTheory.PelUnifCompare


