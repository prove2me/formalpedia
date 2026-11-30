-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.jet_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:14.776388+00:00
-- url     : https://prove2.me/submissions/b5cc8755-609c-45a2-aabf-10c111ed6f42

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_fst_dualLift
import Theorems.hex_2d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_le_preimage_jet
import Theorems.hex_ec.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_snd_val_jet
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_fa.hex_3a.Thm_GlobalTheory_HolHom_point_ext
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
variable {g : ℕ}
variable {X : Scheme.{0}} {x : Sp ℂ ⟶ X} {V : X.Opens} {ξ : Sp (J1 g) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
theorem _root_.solution (h : spMap (Chart.jetAug ℂ (Fin g) 1 : J1 g →+* ℂ) ≫ ξ = x) (hV : IsAffineOpen V) (hx : ⊤ ≤ x ⁻¹ᵁ V)
    {c c' : Fin g → ℂ}
    (e : ∀ f : Γ(X, V), ∑ a, c a * TrivSqZeroExt.snd (valR (spMap (dl (Pi.single a 1)) ≫ ξ) V f) =
      ∑ a, c' a * TrivSqZeroExt.snd (valR (spMap (dl (Pi.single a 1)) ≫ ξ) V f)) :
    spMap (dl c) ≫ ξ = spMap (dl c') ≫ ξ := by
  have hξ := le_preimage_jet h hx
  have hin : ∀ b : Fin g → ℂ, ⊤ ≤ (spMap (dl b) ≫ ξ) ⁻¹ᵁ V :=
    fun b p _ => hξ (x := spMap _ p) trivial
  refine point_ext hV (hin c) (hin c') fun f => TrivSqZeroExt.ext ?_ ?_
  · simp only [valR_spMap _ ξ V hξ]
    exact (fst_dualLift c _).trans (fst_dualLift c' _).symm
  · rw [snd_val_jet h hx, snd_val_jet h hx, e f]
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
