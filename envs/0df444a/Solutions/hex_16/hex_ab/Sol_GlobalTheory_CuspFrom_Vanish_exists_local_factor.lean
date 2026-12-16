-- Prove2me | solution 1 for GlobalTheory.CuspFrom.Vanish.exists_local_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:48:18.097484+00:00
-- url     : https://prove2.me/submissions/925656b5-201b-4029-94f8-bf68c5f95ef1

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_66.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalHomOfAlgebraic
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Definitions.hex_8d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeBaseChangeLocalRings
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcCM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.CuspFrom
open scoped LaurentSeries
open GlobalTheory GlobalTheory.CuspFrom GlobalTheory.CuspFrom.Vanish
open GlobalTheory.ShFam.Descent GlobalTheory.FlagTan GlobalTheory.AllWt GlobalTheory.Cartier
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}
variable {C : FlagCpt Z e}
namespace GlobalTheory.CuspFrom.Vanish
theorem _root_.solution {T : Type} [CommRing T] [IsLocalRing T] [Algebra c.F T] (q : Sp T ⟶ C.Y.X)
    (hq : q ≫ C.π ≫ genStr Z = spMap (algebraMap c.F T)) :
    ∃ (y : C.Y.X) (ψ : St C y →ₐ[c.F] T), IsLocalHom ψ.toRingHom ∧ spMap ψ.toRingHom ≫ pt C y = q ∧
      q (IsLocalRing.closedPoint T) = y :=
  have h : spMap (R := St C _) (Scheme.stalkClosedPointTo q).hom ≫ pt C _ = q :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk q
  ⟨_, algOf _ h hq, inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo q).hom), h, rfl⟩
end GlobalTheory.CuspFrom.Vanish
