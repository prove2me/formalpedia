-- Prove2me | solution 1 for GlobalTheory.PullLinear.char_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:25:18.220491+00:00
-- url     : https://prove2.me/submissions/55755ac1-2460-42b2-98d5-9240bf9f40ab

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_PullLinear_prod_torus
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d1.hex_42.Thm_GlobalTheory_TorusCoord_val_torus_point_and_translate
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PullLinear
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoord
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R}
  {I' : Ideal R'} {D : DegPre R} {D' : DegPre R'} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I' D' e G') {F : D'.P.A.left ⟶ D.P.A.left}
  {h : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left}
namespace GlobalTheory.PullLinear
theorem _root_.solution (w : LB.Iso D'.P.L (D.P.L.pull F)) {x' : D'.X} {x : D.X}
    (hψ : ∀ κ : Fin 4, D'.Oφ g'.pG x' κ ≫ F = h ≫ D.Oφ g.pG x κ)
    (hm : PMaps w (D'.Oφ g'.pG x') (D.Oφ g.pG x) Oinvε (g'.t x') (g.t x) h)
    {Z' : Over (Spec (CommRingCat.of (R' ⧸ I' ^ (e + 1))))}
    {s : Z'.left ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))}
    (τ' : Z' ⟶ WeightPf.Te D' I' e) (τ : Over.mk s ⟶ WeightPf.Te D I e)
    (hτ : (τ ≫ g.i).left = (τ' ≫ g'.i).left ≫ h) (z : Z'.left) :
    gm (Y := Z'.left) τ.left z ⊤ (charUnit _ D.X x) = gm τ'.left z ⊤ (charUnit _ D'.X x') := by
  obtain ⟨J, hJ⟩ := TLinPf.idx_exists D.P.L D.P.isLB z
  obtain ⟨J', hJ'⟩ := TLinPf.idx_exists D'.P.L D'.P.isLB z
  have h₁ := (val_torus_point_and_translate R I D e G g (Over.mk s) τ 1 z J hJ x).1
  have h₂ := (val_torus_point_and_translate R' I' D' e G' g' Z' τ' 1 z J' hJ' x').1
  have h₃ := hm Z'.left (τ' ≫ g'.i).left z
    (fun k => J (((τ' ≫ g'.i).left ≫ D'.Oφ g'.pG x' k) ≫ F))
    (fun k => J' ((τ' ≫ g'.i).left ≫ D'.Oφ g'.pG x' k))
    (fun k => hJ (((τ' ≫ g'.i).left ≫ D'.Oφ g'.pG x' k) ≫ F))
    (fun k => hJ' ((τ' ≫ g'.i).left ≫ D'.Oφ g'.pG x' k))
  rw [prod_torus g' τ' x' (fun ψ => gw w ψ z (J (ψ ≫ F)) (J' ψ)), _root_.one_mul] at h₃
  refine h₁.symm.trans (Eq.trans ?_ (h₃.trans h₂))
  rw [hτ]
  exact val_of (g.t x) ((τ' ≫ g'.i).left ≫ h) z J _ (fun k => by
    rw [Category.assoc, Category.assoc, hψ k])
end GlobalTheory.PullLinear
