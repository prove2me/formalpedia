-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.GermB.ex_sy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:27.860507+00:00
-- url     : https://prove2.me/submissions/159db140-04fa-4520-9460-bcc37f1174bb

import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Theorems.hex_b9.hex_5e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pt_sub
import Theorems.hex_d5.hex_01.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pt_X
import Theorems.hex_30.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pe_pt
import Theorems.hex_5d.hex_9f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_ofMul_eq
import Theorems.hex_79.hex_18.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_prod_cube2_swap
import Theorems.hex_eb.hex_55.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_cgen_isGen
import Theorems.hex_10.hex_a3.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_series
import Theorems.hex_9a.hex_f0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_fr_trunc
import Theorems.hex_b3.hex_c2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pe_trunc
import Theorems.hex_cf.hex_f9.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_prod_cube2
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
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
theorem _root_.solution (hch : IsChartG t x0 d F act tg uvec x) (i0 : t.PP.L.ι) (hi0 : (e0 t x0) ⁻¹ᵁ t.PP.L.U i0 = ⊤) :
    ∃ sy : MvPowerSeries (Fin 2 × Fin d) S, ∀ m, ∃ u : (Jet S (Fin 2 × Fin d) m)ˣ,
      (u : Jet S (Fin 2 × Fin d) m) = psJet m sy ∧ LB.Gen.Corr t.PP.L _ _ _ _ (fr hch i0 hi0 m)
        (scaleGenG t _ _ (unitΓ u⁻¹) (peG t x0 d x (fr hch i0 hi0) m ![fun j => MvPolynomial.X ((1 : Fin 2), j), fun j => MvPolynomial.X ((0 : Fin 2), j)])) := by
  have hL := t.PP.isLB
  have heg : ∀ m, (fr hch i0 hi0 m).IsGen := fun m => cgen_isGen t.PP.L hL _ _ _ _
  have htr := fr_trunc hch i0 hi0
  have hpe : ∀ m {n : ℕ} (φ : Fin 2 → Fin d → MvPolynomial (Fin n × Fin d) S),
      (peG t x0 d x (fr hch i0 hi0) m φ).IsGen :=
    fun m n φ => ReciprocityTheory.ChartRestriction.G.DVR.pullGen_isGen _ _ _ _ (heg m) _
  have hXX : ∀ (m : ℕ) {n : ℕ} (k : Fin n) (j : Fin d),
      (MvPolynomial.X (k, j) : MvPolynomial (Fin n × Fin d) S) - MvPolynomial.X (k, j) ∈
        orig S (Fin n × Fin d) ^ (m + 1) := fun m n k j => by simp
  obtain ⟨sy, hsy⟩ := exists_series t x0 d (n := 2) _ _ _ _
    (fun m => peG t x0 d x (fr hch i0 hi0) m
      ![fun j => MvPolynomial.X ((1 : Fin 2), j), fun j => MvPolynomial.X ((0 : Fin 2), j)])
    (fun m => hpe m _) (fun m => fr hch i0 hi0 m) heg
    (fun m U _ h => by
      try simp only [pe_pt, pt_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, pt_X]
      try simp only [cφG]
      rw [prod_cube2_swap (fun p : jOG x0 d m 2 ⟶ t.G => h p.left)]
      erw [prod_cube2 t.G (fun p : jOG x0 d m 2 ⟶ t.G => h p.left)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      apply ofMul_eq
      simp only [ofMul_mul, ofMul_inv, _root_.mul_one]
      abel!)
    (fun m y J hJ => pe_trunc t x0 d htr
      (fun _ => ![fun j => MvPolynomial.X ((1 : Fin 2), j), fun j => MvPolynomial.X ((0 : Fin 2), j)])
      (fun m i j => by fin_cases i <;> exact hXX m _ j) m y J hJ)
    (fun m y J hJ => (congrArg (fun r => val (fr hch i0 hi0 (m + 1)) r y J) (Category.id_comp _).symm).trans
      ((val_pull hJ _ _ _).symm.trans (val_corr hJ (htr m) _)))
  have uinv : ∀ {m : ℕ} (u : (Jet S (Fin 2 × Fin d) m)ˣ), unitΓ u⁻¹ = (unitΓ u)⁻¹ := fun u => map_inv _ u
  have hsy' : ∀ m, ∃ u : (Jet S (Fin 2 × Fin d) m)ˣ, (u : Jet S (Fin 2 × Fin d) m) = psJet m sy ∧
      LB.Gen.Corr t.PP.L _ _ _ _ (fr hch i0 hi0 m) (scaleGenG t _ _ (unitΓ u⁻¹) (peG t x0 d x (fr hch i0 hi0) m
        ![fun j => MvPolynomial.X ((1 : Fin 2), j), fun j => MvPolynomial.X ((0 : Fin 2), j)])) := by
    intro m
    obtain ⟨u, hu, hc⟩ := hsy m
    refine ⟨u, hu, corr_of_val hL fun y J hJ => ?_⟩
    have e1 := (val_corr hJ hc (𝟙 _)).trans (val_scale t _ _ _ _ _ y J hJ)
    refine Eq.trans ?_ (val_scale t _ _ _ _ _ y J hJ).symm
    rw [e1, uinv, map_inv, inv_mul_cancel_left]
  exact ⟨sy, hsy'⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
