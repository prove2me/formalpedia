-- Prove2me | Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:00:33.582771+00:00
-- url     : https://prove2.me/theorems/7cba513c-cbcc-4bbc-8cd2-1934c219d2db
-- title:
--   Exists Is Fibre Iso
-- statement:
--   Definitions and structural lemmas for Exists Is Fibre Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsFibreIso.lean

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
structure IsFibreIso (κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left)
    (κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left) : Prop where
  fst : κ ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R') F) D'.P.A).left
  snd : (DegPre.prB D' F).left ≫ proj hD = κ ≫ (DegPre.prB D F).left
  inv_hom : κ' ≫ κ = 𝟙 _
  hom_inv : κ ≫ κ' = 𝟙 _
variable {hD} {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ
theorem IsFibreIso.tr {m' : TF (R := R') F ⟶ D'.P.A} {m : TF (R := R) F ⟶ D.P.A} (hm : m'.left ≫ proj hD = m.left) :
    (DegPre.trPt D' F m').left ≫ κ = κ ≫ (DegPre.trPt D F m).left := by
  have a := congrArg (fun q => q.left) (tr_fst D F m)
  have a' := congrArg (fun q => q.left) (tr_fst D' F m')
  have b := congrArg (fun q => q.left) (tr_pr D F m)
  have b' := congrArg (fun q => q.left) (tr_pr D' F m')
  have c : (CartesianMonoidalCategory.fst (TF (R := R') F) D'.P.A ≫ m').left ≫ proj hD =
      κ ≫ (CartesianMonoidalCategory.fst (TF (R := R) F) D.P.A ≫ m).left :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans ((congrArg (· ≫ m.left) hκ.fst.symm).trans
      (Category.assoc _ _ _)))
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hκ.fst).trans (a'.trans (hκ.fst.symm.trans
      ((congrArg (κ ≫ ·) a.symm).trans (Category.assoc _ _ _).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hκ.snd.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) b').trans ((mul_push (pull_grp hD) κ hκ.snd c).trans
        ((congrArg (κ ≫ ·) b.symm).trans (Category.assoc _ _ _).symm)))))
omit hκ in
variable (hD κ) in

def SecUp {k : ℕ} {α : D'.X} {β : D.X} (s' : LB.Sec (LB.LinComb D'.P.L (DegPre.famφ D' F α) (DegPre.famε k)))
    (s : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F β) (DegPre.famε k))) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D' F).left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
    sval s (r ≫ κ) z J = (∏ i, om hD.w z J J' (r ≫ DegPre.famφ D' F α i) ^ DegPre.famε k i).val * sval s' r z J'
end GlobalTheory.ArcPull


