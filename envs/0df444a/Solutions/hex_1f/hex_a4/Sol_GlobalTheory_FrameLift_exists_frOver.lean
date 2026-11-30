-- Prove2me | solution 1 for GlobalTheory.FrameLift.exists_frOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:18.633886+00:00
-- url     : https://prove2.me/submissions/57e4782c-b497-4c99-a8b1-1e8097995b48

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_55.hex_6c.Thm_GlobalTheory_FrameLift_exists_down
import Theorems.hex_ec.hex_4a.Thm_GlobalTheory_FrameLift_exists_up
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_FrameLift_scal_iff
import Theorems.hex_40.hex_ca.Thm_GlobalTheory_FrameLift_rel_scal_iff
import Theorems.hex_17.hex_1a.Thm_GlobalTheory_FrameLift_tan_iff
import Theorems.hex_25.hex_ba.Thm_GlobalTheory_FrameLift_eig_iff
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_FrameLift_comb_iff
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_FrameLift_exists_lift
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_FrameLift_exists_pm_iso
import Theorems.hex_97.hex_59.Thm_GlobalTheory_FrameLift_frOver_iff
import Theorems.hex_e4.hex_c4.Thm_GlobalTheory_FrameLift_embK_eF
import Theorems.hex_77.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_eig_iff
import Theorems.hex_f6.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Level H}
  {Xo : Moduli Dw l} {Xo₂ : Moduli Dw l₂} {r : Xo₂.X ⟶ Xo.X} (m : SABMap Xo₂.univ.t Xo.univ.t r)
  {S : Type} [CommRing S] {x₂ : Sp S ⟶ Xo₂.X} {x : Sp S ⟶ Xo.X}
variable {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)
namespace GlobalTheory.FrameLift
theorem _root_.solution [Algebra c.F S] [Algebra d.c₂.F S]
    (hc : ∀ a : c.F, algebraMap d.c₂.F S (d.eF a) = algebraMap c.F S a) (y : FrPt Xo c S) (x₂ : Sp S ⟶ d.Xo₂.X)
    (e : x₂ ≫ d.r = y.x) (hx : x₂ ≫ d.Xo₂.s = sOf d.c₂ S) : ∃ y₂ : FrPt d.Xo₂ d.c₂ S, y₂.x = x₂ ∧ FrOver d y₂ y := by
  have hc' : ∀ τ a, algebraMap d.c₂.F S (embK d.c₂ τ a) = algebraMap c.F S (embK c τ a) := fun τ a => by
    rw [← embK_eF, hc]
  choose u hu hu' using fun τ i => exists_lift d.m e (y.tan τ i).1
  obtain ⟨w, hw, hw', -⟩ := d.m.lin
  obtain ⟨p, k, p₁, p₂, hk, hk'⟩ := exists_pm_iso d.m e
  have hL := Xo.univ.t.PP.isLB
  have hL₂ := d.Xo₂.univ.t.PP.isLB
  obtain ⟨s₂, hs⟩ := exists_down hL hL₂ hw p₁ y.s
  refine ⟨⟨x₂, hx, u, fun τ i => (tan_iff d.m e (hu' τ i)).2 (hu τ i ▸ y.tan τ i),
    fun τ i => (eig_iff d.m τ (hc' τ) (hu' τ i)).2 (hu τ i ▸ y.eig τ i), fun τ v hv hv' => ?_, s₂, fun s₂' => ?_⟩,
    rfl, (frOver_iff d _ _).2 ⟨e, hu, w, p, ⟨hw, hw'⟩, p₁, p₂, hs⟩⟩
  · refine (existsUnique_congr fun a => ?_).1
      (y.basis τ (v ≫ d.m.φ) ((tan_iff d.m e hv.1).1 hv) ((eig_iff d.m τ (hc' τ) hv.1).1 hv'))
    rw [comb_iff d.m e (hu' τ) a hv.1, funext (hu τ)]
  · obtain ⟨s', hs'⟩ := exists_up hL hL₂ hw p₁ hk hk' s₂'
    refine (existsUnique_congr fun a => ?_).1 (y.gen s')
    exact (scal_iff (fst (Over.mk y.x) Xo.univ.t.G).left (toΓ S a) y.s s').trans
      ((rel_scal_iff hL hL₂ p₁ hk p₂ (toΓ S a) hs hs').symm.trans
        (scal_iff (fst (Over.mk x₂) d.Xo₂.univ.t.G).left (toΓ S a) s₂ s₂').symm)
end GlobalTheory.FrameLift
