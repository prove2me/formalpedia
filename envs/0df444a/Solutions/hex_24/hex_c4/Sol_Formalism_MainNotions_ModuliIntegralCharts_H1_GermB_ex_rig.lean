-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.GermB.ex_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:27.113042+00:00
-- url     : https://prove2.me/submissions/30e69215-473c-4dca-84e9-7ad8890bf915

import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Theorems.hex_b9.hex_5e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pt_sub
import Theorems.hex_d5.hex_01.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pt_X
import Theorems.hex_83.hex_4c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_frame_origin_jet_one
import Theorems.hex_28.hex_a5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_fr_one
import Theorems.hex_5a.hex_df.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_rigT
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
variable {S : Type} [CommRing S] [IsLocalRing S] {x0 : Sp S ⟶ X0} {d : ℕ} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t.G.left)} {uvec : κ → Fin d → S}
set_option maxHeartbeats 4000000
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
theorem _root_.solution (hch : IsChartG t x0 d F act tg uvec x) (i0 : t.PP.L.ι) (hi0 : (e0 t x0) ⁻¹ᵁ t.PP.L.U i0 = ⊤) (wP : PrimTyG t) (hwP : IsPrimG t wP) : Rig0G t x0 d x act (fr hch i0 hi0) wP := by
  have hL := t.PP.isLB
  have hx0 : x 0 = 1 := frame_origin_jet_one hch
  have hj0 : ∀ {n : ℕ} (i : Fin n), jptG t x0 d x 0 i = 1 := fun i => by
    rw [jptG, hx0]
    exact map_one (preHom _)
  have hrig : Rig0G t x0 d x act (fr hch i0 hi0) wP := corr_of_val hL fun y J hJ => by
    refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (val_rigT t.G t.PP.L t.PP.rig _ _ y J hJ).symm)
    refine (val_mul hJ _ _ _).trans ?_
    have h2 : val (peG t x0 d x (fr hch i0 hi0) 0
        ![fun j => MvPolynomial.X ((0 : Fin 1), j), fun j => psIn d 0 ![0] (act H.w0 j)])
        (𝟙 _ ≫ (homAt x0 (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S)).left) y J = 1 := by
      refine (val_pull hJ _ _ _).trans ((congrArg (fun r => val (fr hch i0 hi0 0) r y J)
        (by rw [Category.id_comp, ← Over.comp_left])).trans ?_)
      refine val_fr_one hch i0 hi0 0 (homAt x0 (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S) ≫ homAt x0 (sL 0 (act H.w0)))
        1 _ ?_ rfl (Or.inl rfl) y J hJ
      rw [Category.assoc, pt_sub]
      simp only [Matrix.cons_val_zero]
      rw [pt_X, hj0]
      exact map_one (preHom _)
    have hpt : (𝟙 _ ≫ (homAt x0 (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S)).left) ≫ (x 0).left =
        (𝟙 _ ≫ (overAt x0 S).hom) ≫ eSec t.G := by
      rw [Category.id_comp, Category.id_comp, ← Over.comp_left, hch.zero 0]
      rfl
    rw [val_pull hJ, h2, _root_.mul_one, hpt]
    exact (val_pull hJ wP _ _).symm.trans (val_corr hJ hwP.2 _)
  exact hrig
end Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
