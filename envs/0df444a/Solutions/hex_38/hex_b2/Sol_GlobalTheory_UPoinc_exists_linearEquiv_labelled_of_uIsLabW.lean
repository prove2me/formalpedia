-- Prove2me | solution 1 for GlobalTheory.UPoinc.exists_linearEquiv_labelled_of_uIsLabW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:33:39.422783+00:00
-- url     : https://prove2.me/submissions/a848bc9f-e584-4a9c-9de3-15d368ff89bf

import Mathlib
import Definitions.hex_f8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelledUnitaryTraitsLatticesEquivConnectedFibreStatement
import Definitions.hex_0f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZhModelProperOverUSetup
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_54.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEquivLabelledLatticesUnitaryTraits
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_8a.hex_1d.Thm_GlobalTheory_T_labelledUnitaryTraits_lattices_equiv_connectedFibre
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_UPoinc_exists_zhModel_proper_over_uSetup
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace _root_.GlobalTheory.UPoinc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (cf : Coeff l) (C : UCompact Xo cf), ∀ (X : USetup C) (wi : UWit X), IsProjOver X.M.s → ∀ (p : ℕ) [Fact p.Prime] (z : X.M.Z) (ct ct' : UCTrait X p z) (yy : X.S.Gam →+ ModN (X.S.r * X.S.N) ct.T.P.D.toPre.X) (yy' : X.S.Gam →+ ModN (X.S.r * X.S.N) ct'.T.P.D.toPre.X), UIsLabW X wi ct yy → UIsLabW X wi ct' yy' → ∃ e : ct.T.P.D.toPre.X ≃ₗ[𝓞 E] ct'.T.P.D.toPre.X, ∀ a μ, yy a = QuotientAddGroup.mk μ → yy' a = QuotientAddGroup.mk (e μ) := by
  intro E _ _ _ H Dw hpq l Xo cf C X wi hproj p _ z ct ct' yy yy' hl hl'
  obtain ⟨Y, U₀, EE, G, q, hO, hE, hqp, hpt, hconn, hlift⟩ :=
    GlobalTheory.UPoinc.exists_zhModel_proper_over_uSetup E H Dw hpq l Xo cf C X hproj
  obtain ⟨y, hy⟩ := hlift p z ct
  obtain ⟨y', hy'⟩ := hlift p z ct'
  obtain ⟨θ, hθ, hsm⟩ := GlobalTheory.T.labelledUnitaryTraits_lattices_equiv_connectedFibre E H Dw hpq l Xo cf C X wi Y U₀ EE G q hO hE hqp hpt p z (hconn z)
    ct ct' y y' hy hy' yy yy' hl hl'
  exact ⟨θ.toLinearEquiv hsm, hθ⟩
end _root_.GlobalTheory.UPoinc
