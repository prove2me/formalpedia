-- Prove2me | Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ComplexUniformizationSigOne
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ComplexUniformizationSigOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:14:36.851707+00:00
-- url     : https://prove2.me/theorems/17b00197-7289-5815-ae46-3516e10ab15b
-- title:
--   Complex Uniformization Sig One
-- statement:
--   Definitions and structural lemmas for Complex Uniformization Sig One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/ComplexUniformizationSigOne.lean

import Mathlib
import Definitions.hex_56.hex_f1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointsNonemptyUnitaryGaussian
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix
open IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct Classical ComplexOrder
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ComplexUniformization
def ComplexUniformizationSigOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), D.a = 1 → D.Compact →
    ∀ (R : Type) [CommRing R] (b : Base D R) (σ : R →+* ℂ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ),
    b.Matches σ → b.IsType σ ρ → ∀ N : ℕ, 3 ≤ N → N.Coprime p → ∀ (M : Model b N) (v : InfinitePlace G.F),
    sigPosH (G.gram_herm v) = 1 →
    ∃ Φ : GlobalTheory.LKCx.CxPtsM M σ ≃ GlobalTheory.LKCx.AllPts G v (L.KN N) (GlobalTheory.LKCx.KpOne G),
      ∀ (y : GlobalTheory.LKCx.CxPtsM M σ) (o : Obj b N (spMap σ)), Classifies M y.1 o →
        ∀ (q : GlobalTheory.LKCx.FCls G) (a : GlobalTheory.LKCx.Dat G v (Quot.out q).β),
          Φ y = (⟨q, Quot.mk _ a⟩ : GlobalTheory.LKCx.AllPts G v (L.KN N) (GlobalTheory.LKCx.KpOne G)) →
          ∃ E : GlobalTheory.LKCx.QIsog L o ≃ GlobalTheory.LKCx.FixP v (Quot.out q) (GlobalTheory.LKCx.KpOne G) a,
            (∀ π : GlobalTheory.LKCx.QIsog L o, IsGamma L o π.1 (a.1.1⁻¹ * GlobalTheory.LKCx.Form.toAf (Quot.out q) (E π).1 * a.1.1)) ∧
            Nat.card {π : GlobalTheory.LKCx.QIsog L o // ∃ k ∈ L.KN N, IsGamma L o π.1 k} =
              Nat.card (GlobalTheory.LKCx.Form.Stab v (Quot.out q) (L.KN N) (GlobalTheory.LKCx.KpOne G) a)
end GlobalTheory.ComplexUniformization


