-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_chart_inf_7f9e0d72d3e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:08.73919+00:00
-- url     : https://prove2.me/submissions/34e5a550-2fd8-47ea-b744-7a54a89fce72

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_d0.hex_ca.Thm_P2M_FubiniStudyChowHeightFormula__Adr_fe_of_etale_64cca03b2ebd
import Theorems.hex_d1.hex_9c.Thm_P2M_FubiniStudyChowHeightFormula__Adr_res_etale_64672b11a784
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (hs : IsSeparated s) (U V : Chart s) : ∃ W : Chart s, W.1.1 = U.1.1 ⊓ V.1.1 := by
  have ha : IsAffineOpen (U.1.1 ⊓ V.1.1) :=
    isAffineHom_diagonal_iff.1 (inferInstance : IsAffineHom (Limits.pullback.diagonal s)) ⊤ (isAffineOpen_top _)
      _ le_top _ le_top U.1.2 V.1.2
  let W : X.affineOpens := ⟨_, ha⟩
  have hW : W.1 ≤ U.1.1 := inf_le_left
  have he := res_etale (s := s) hW
  obtain ⟨hf, d, t, ht⟩ := U.2
  refine ⟨⟨W, ?_, d, (Sec.res s hW).comp t, ht.comp (fe_of_etale he)⟩, rfl⟩
  have k := (RingHom.flat_algebraMap_iff.2 hf).comp (RingHom.Etale.iff_flat_and_formallyUnramified.1 he).1
  rw [AlgHom.comp_algebraMap] at k
  exact RingHom.flat_algebraMap_iff.1 k
end FubiniStudyChowHeightFormula₂.Adr
