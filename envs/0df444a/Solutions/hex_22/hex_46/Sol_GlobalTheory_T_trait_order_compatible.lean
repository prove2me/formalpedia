-- Prove2me | solution 1 for GlobalTheory.T.trait_order_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:06:21.368625+00:00
-- url     : https://prove2.me/submissions/577a3142-a909-439a-8774-0b2e729243a6

import Mathlib
import Definitions.hex_20.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatible
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatibleStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_4c.hex_fb.Thm_GlobalTheory_TorRef_Overlap_associated_germ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (Cn : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ), (Fin m → LinearMap.BilinForm ℤ X) → Prop) (φ : InvFun (𝓞 E)), HasCones Cn Z → ∀ (U U' : Z.X.Opens) (f : Γ(Z.X, U)) (f' : Γ(Z.X, U')), IsRegularFn f → IsRegularFn f' → TraitOrd φ Z U f → TraitOrd φ Z U' f' → ∀ (x : Z.X) (hx : x ∈ U) (hx' : x ∈ U'), Associated ((Z.X.presheaf.germ U x hx).hom f) ((Z.X.presheaf.germ U' x hx').hom f') := by
  first | exact @GlobalTheory.TorRef.Overlap.associated_germ | exact GlobalTheory.TorRef.Overlap.associated_germ | (intros; apply GlobalTheory.TorRef.Overlap.associated_germ <;> assumption)
end _root_.GlobalTheory.T
