-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.lam_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:19.396561+00:00
-- url     : https://prove2.me/submissions/67da4dcc-1946-41f9-94a3-ae44550cdbb8

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_0e.hex_ac.Thm_GlobalTheory_MatrixBundle_form_subst_right
import Theorems.hex_e6.hex_76.Thm_GlobalTheory_MatrixBundle_form_subst_left
import Theorems.hex_96.hex_11.Thm_GlobalTheory_MatrixBundle_lam_matLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
variable (hb : IsSymBilin (cls P hP)) (hpr : ∀ u, IsMonHom (pr u))
include hb hpr
namespace GlobalTheory.MatrixBundle
theorem _root_.solution {L : LB G.left} (hL : L.IsLB) (hi : LBIso L (matLB P pr W)) {T : Over S} (x y : T ⟶ G)
    {f f' : G ⟶ G} {m m' : Matrix (Fin n) (Fin n) ℤ} (hf : ∀ u, f ≫ pr u = ∏ v, pr v ^ m u v)
    (hf' : ∀ u, f' ≫ pr u = ∏ v, pr v ^ m' u v) :
    lam (cls L hL) (x ≫ f) (y ≫ f') =
      form (pairCls (cls P hP)) (m.transpose * (W + W.transpose) * m') (coord pr x) (coord pr y) := by
  have h := LB.isLB_linComb hP (fun uv : Fin n × Fin n => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2)
  have e : ∀ (x : T ⟶ G) (f : G ⟶ G) (m : Matrix (Fin n) (Fin n) ℤ), (∀ u, f ≫ pr u = ∏ v, pr v ^ m u v) →
      coord pr (x ≫ f) = fun u => ∏ v, coord pr x v ^ m u v := fun x f m hf => funext fun u => by
    let F : (G ⟶ A) →* (T ⟶ A) := MonoidHom.mk' (fun z => x ≫ z) fun a b => MonObj.comp_mul _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg F (hf u)).trans ((map_prod F _ _).trans ?_))
    exact Finset.prod_congr rfl fun v _ => map_zpow F _ _
  rw [(cls_eq_iff hL h).2 hi, lam_matLB hP hb hpr, e x f m hf, e y f' m' hf', form_subst_left (hb.mul _) (hb.symm _),
    form_subst_right (hb.mul _) (hb.symm _)]
end GlobalTheory.MatrixBundle
