-- Prove2me | Definitions.hex_0a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GDerivLin
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_GDerivLin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:06.678451+00:00
-- url     : https://prove2.me/theorems/0a2a65f6-1848-5b40-9d1b-e88fe71bd032
-- title:
--   GDeriv Lin
-- statement:
--   Definitions and structural lemmas for GDeriv Lin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean

import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)
instance : IsLocalHom (CommRingCat.Hom.hom (CommRingCat.ofHom q)) := inferInstanceAs (IsLocalHom q)
abbrev epsPart {Y : Scheme.{0}} (v : Sp (DualNumber ℂ) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ v ⁻¹ᵁ U) (f : Γ(Y, U)) : ℂ :=
  TrivSqZeroExt.snd (show DualNumber ℂ from
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom ((v.appLE U ⊤ h).hom f))
def rhoTy {E : Type} [Field E] [NumberField E] {g : ℕ} (ty : Fin g → (E →+* ℂ)) :
    𝓞 E →+* Module.End ℂ (Fin g → ℂ) where
  toFun a :=
    { toFun := fun w k => ty k (a : E) * w k
      map_add' := fun w w' => by funext k; simp [mul_add]
      map_smul' := fun c w => by funext k; simp; ring }
  map_one' := by ext w k; simp
  map_mul' a b := by ext w k; simp; push_cast; ring
  map_zero' := by ext w k; simp
  map_add' a b := by ext w k; simp [add_mul]
end PositivityTheory.Xgf.TwoTangentVectors
namespace PositivityTheory.Xgf
end PositivityTheory.Xgf


