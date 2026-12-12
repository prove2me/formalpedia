-- Prove2me | Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsExt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:49:04.765849+00:00
-- url     : https://prove2.me/theorems/d5c1f9e7-7603-5344-a603-c185a726a73e
-- title:
--   Is Tors Ext
-- statement:
--   Definitions and structural lemmas for Is Tors Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsExt.lean

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.FibLat
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UPoinc.GFib
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {cf : Coeff l} {C : UCompact Xo cf}
def IsEndoExt (X : USetup C) (wi : UWit X) {Y : RatModel X.o₁ X.Ω₁} {U₀ : Y.Z.Opens} {EE : Y.Lat X.S.J}
    (FinalForm : ZHOut X.ρ Y U₀ EE) (f : 𝓞 E → (FinalForm.G ⟶ FinalForm.G)) : Prop :=
  ∀ a, IsMonHom (f a) ∧ ∀ (x₀ : Sp X.Ω₁ ⟶ U₀.toScheme) (_ : x₀ ≫ U₀.ι = Y.pt)
    (hw : wi.α ≫ X.ρ.P.A.hom = (wi.G.hom ≫ x₀) ≫ FinalForm.u₀) (e₀ : wi.G ⟶ wi.G),
    e₀.left ≫ wi.β = wi.β ≫ (Xo.univ.t.act.act a).left →
    e₀.left ≫ pullback.lift wi.α (wi.G.hom ≫ x₀) hw ≫ FinalForm.φ = pullback.lift wi.α (wi.G.hom ≫ x₀) hw ≫ FinalForm.φ ≫ (f a).left
def IsTorsExt (X : USetup C) (wi : UWit X) {Y : RatModel X.o₁ X.Ω₁} {U₀ : Y.Z.Opens} {EE : Y.Lat X.S.J}
    (FinalForm : ZHOut X.ρ Y U₀ EE) (q : Y.Z ⟶ X.M.Z) (z : X.M.Z) (gγ : X.S.TT X.M z → (Over.mk Y.pt ⟶ FinalForm.G)) : Prop :=
  ∀ t, gγ t ^ (X.S.r * X.S.N) = 1 ∧
    (∀ (x₀ : Sp X.Ω₁ ⟶ U₀.toScheme) (_ : x₀ ≫ U₀.ι = Y.pt) (hw : wi.α ≫ X.ρ.P.A.hom = (wi.G.hom ≫ x₀) ≫ FinalForm.u₀)
      (w : Sp X.Ω₁ ⟶ wi.G.left), w ≫ wi.G.hom = 𝟙 _ → w ≫ wi.α = spMap X.S.R.val.toRingHom ≫ (X.ρ.pt (t : X.S.Gam)).left →
      w ≫ pullback.lift wi.α (wi.G.hom ≫ x₀) hw ≫ FinalForm.φ = (gγ t).left) ∧
    ∀ w, q.base w = z → ExtNear (gγ t) w
end GlobalTheory.UPoinc.GFib


