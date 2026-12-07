-- Prove2me | solution 1 for GlobalTheory.AmpleAcyclicModel.ell_exactAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:31:14.23297+00:00
-- url     : https://prove2.me/submissions/e0643077-d307-4445-b6c9-cca0dfcb0f08

import Mathlib
import Definitions.hex_72.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianAmpleAcyclic_f14d41647592b328
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleLineBundleRelativelyAcyclic
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_64.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
import Theorems.hex_66.hex_d6.Thm_GlobalTheory_AmpleAcyclicModel_hyp_ell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxForm (IsRelAcyclic)
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.RelAcyclicAmple
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleAcyclicModel
namespace GlobalTheory.AmpleAcyclicModel
theorem _root_.solution (H : GlobalTheory.Published.AbelianAmpleAcyclic) {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] (D : Fin 2 → (WeierstrassCurve.ellPolAV W).A.left.Opens)
    (hD : ∀ i, IsAffineOpen (D i)) (hc : ⨆ i, D i = ⊤) :
    (cechLB (WeierstrassCurve.ellPolAV W).A.hom (WeierstrassCurve.ellPolAV W).L D).ExactAt 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, h₆⟩ := hyp_ell W
  have h := H R (Sp R) (𝟙 _) _ h₃ _ h₅ h₆ ⊤ (isAffineOpen_top _) (Fin 2) D hD (by rw [hc]; rfl) 0
  rwa [Category.comp_id] at h
end GlobalTheory.AmpleAcyclicModel
