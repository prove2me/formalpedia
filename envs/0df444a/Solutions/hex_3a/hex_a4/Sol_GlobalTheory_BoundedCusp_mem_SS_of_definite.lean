-- Prove2me | solution 1 for GlobalTheory.BoundedCusp.mem_SS_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:53:28.293658+00:00
-- url     : https://prove2.me/submissions/ea61ed39-4edd-4b51-906f-5b6e8c1d3357

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CuspAndSupCLeOfBounded
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
import Theorems.hex_2c.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_hG_of
import Theorems.hex_0b.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_hsg_of
import Theorems.hex_8d.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveMinorUnits_mN_pos
import Theorems.hex_63.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveMinorUnits_mN_top
import Theorems.hex_79.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveMinorUnits_mN_zero
import Theorems.hex_02.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_ne_zero
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoundedCusp
namespace GlobalTheory.BoundedCusp
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (la : FD.Wt X.Ψ r) (τ0 : X.Ψ) (h : X.p0 = 0 ∨ X.p0 = r) (P : Frame X.Ψ r → ℂ) (hP : X.IsBddSec la P) :
    P ∈ X.SS la := by
  refine ⟨hP, fun ξ hξ x hx => ?_⟩
  exfalso
  have hiso : X.IsIsoV (X.embV ξ) := fun τ =>
    ⟨by rw [show X.embV ξ τ = Data.emb τ.1 ξ from rfl, hermC_emb, hξ.2.1, map_zero],
      emb_ne_zero τ.1 hξ.2.2⟩
  have hmpos := PositiveMinorUnits.mN_pos (MajorantFamilyNorms.hG_of X τ0) X.p0 X.p0_le (mat x τ0) (hx τ0).1
    (MajorantFamilyNorms.hsg_of X hx τ0) (X.embV ξ τ0) (hiso τ0).1 (hiso τ0).2
  have htop := PositiveMinorUnits.mN_top (MajorantFamilyNorms.hG_of X τ0) X.p0 (mat x τ0) (hx τ0).1
    (MajorantFamilyNorms.hsg_of X hx τ0) (X.embV ξ τ0) (hiso τ0).1
  rcases h with h | h
  · rw [h, PositiveMinorUnits.mN_zero] at hmpos
    exact lt_irrefl _ hmpos
  · rw [h, htop] at hmpos
    exact lt_irrefl _ hmpos
end GlobalTheory.BoundedCusp
