-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.MonodromyBij.monodromy_preserves_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:58.31141+00:00
-- url     : https://prove2.me/submissions/7d6a9f98-73b6-45f7-bcf5-8e77839b5fc5

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_cc.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TBijective
import Theorems.hex_3d.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Flat_MonodromyBij_basePoint_mem
import Theorems.hex_12.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Flat_MonodromyBij_shift_mem
import Theorems.hex_94.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Flat_MonodromyBij_expCover_shift
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.MonodromyBij
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.Regular
open scoped Matrix ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Flat.MonodromyBij
theorem _root_.solution {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ) (i : Fin a) (x y : Λ) :
    L.E (L.T i x) (L.T i y) = L.E x y := by
  have hw := basePoint_mem L.a_le
  have h1 := L.im _ (shift_mem L.a_le i) x y
  rw [expCover_shift, L.mono i _ hw x, L.mono i _ hw y] at h1
  have h2 := L.im _ hw (L.T i x) (L.T i y)
  exact_mod_cast h2.symm.trans h1
end GlobalTheory.CompanionTheory.Ar.Flat.MonodromyBij
