-- Prove2me | Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThValAtAndNotIsThValue
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThValAtAndNotIsThValue
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:54:29.882251+00:00
-- url     : https://prove2.me/theorems/893a197f-717e-5e42-9dc2-4f2c135f7e8e
-- title:
--   Th Val At And Not Is Th Value
-- statement:
--   Definitions and structural lemmas for Th Val At And Not Is Th Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ThValAtAndNotIsThValue.lean

import Mathlib
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f5.hex_32.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ColumnSectionIdeal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_f0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsVtOverIsUUOverBaseChange
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_e0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatCoverLevelSections
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValueBaseChange
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_07.hex_34.Thm_GlobalTheory_TwistBaseChange_eq_pullS_of_isPullSec
import Theorems.hex_14.hex_f4.Thm_GlobalTheory_VVRank_isPullSec_pullS
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.VVRank (pullS isPullSec_pullS)
open GlobalTheory.TwistBaseChange (eq_pullS_of_isPullSec)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaRuleCompare
section Descent
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {a : ℤ}
end Descent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
section Auxiliary
variable (Xo : Moduli Dw l) (c : Coeff l)
def jetEquiv : NabV Xo c ≃ IndefiniteRowSideFullHecke.ColumnSectionIdeal.Jet Xo c where
  toFun nab := fun _ _ _ y k F m => nab y k F (Finsupp.equivFunOnFinite.symm m)
  invFun J := fun {S} _ _ y k F α => J S y k F α
  left_inv nab := by
    funext S _ _ y k F α
    exact congrArg (nab y k F) (Finsupp.equivFunOnFinite_symm_coe α)
  right_inv J := rfl
variable {Xo c}
end Auxiliary
section Translates
variable (Xo : Moduli Dw l)
def LocVt {T : Over Xo.X} (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L 1 T)) (t : T ⟶ Xo.univ.t.G)
    (F : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) T)) : Prop :=
  ∀ p : T.left, ∃ (T' : Over Xo.X) (π : T' ⟶ T), Etale π.left ∧ (∃ q : T'.left, π.left.base q = p) ∧
    IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) (pullS _ _ π s) (π ≫ t) (pullS _ _ π F)
variable {Xo}
end Translates
section Values
variable {Xo : Moduli Dw l} {c : Coeff l}
def ExprNatural (nab : NabV Xo c) {n : ℕ} (P : MvPolynomial (LtN Dw n) c.F) : Prop :=
  ∀ (S S' : Type) [CommRing S] [Algebra c.F S] [CommRing S'] [Algebra c.F S'] (ψ : S →ₐ[c.F] S')
    (y : FrPt Xo c S) (y' : FrPt Xo c S'), ψ.toRingHom.FaithfullyFlat → FrMap ψ y y' →
    ∀ h : ptO Xo y'.x ⟶ ptO Xo y.x, h.left = spMap ψ.toRingHom →
    ∀ F : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo y.x)),
      ψ (thExpr Xo c nab y P F) = thExpr Xo c nab y' P fun b => pullS _ _ h (F b)
def domainJump (Xo : Moduli Dw l) (c : Coeff l) : NabV Xo c :=
  fun {S} _ _ _ _ _ _ => open Classical in if IsDomain S then 0 else 1
end Values
end GlobalTheory.ThetaRuleCompare


