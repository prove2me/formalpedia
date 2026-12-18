-- Prove2me | solution 1 for GlobalTheory.T.cusp_form_rank_le_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:37:00.746905+00:00
-- url     : https://prove2.me/submissions/b331199b-10a7-4266-8534-ee5d66f09ad2

import Mathlib
import Definitions.hex_38.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSections
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSectionsStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a2.hex_74.Thm_GlobalTheory_ArcInTest_rank_le
import Theorems.hex_e4.hex_af.Thm_GlobalTheory_CovHt_RankInj_rank_le
import Theorems.hex_20.hex_0f.Thm_GlobalTheory_MatchParts_rank_le
import Theorems.hex_15.hex_77.Thm_GlobalTheory_PointLawsEdge_rank_le
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (Z : Comp s.Xo κ.c), Over Φ k Z → ∀ la : AllWt.Weight S.Dw, (∀ τ, Antitone (la τ)) → Cardinal.toENat (Module.rank κ.c.F (cuspOn (unf s) Z (wtOf S.Dw la 0))) ≤ Cardinal.toENat (Module.rank D.what₂.LL ((Φ.C k).Y.H0 ((Φ.C k).Lw la))) := by
  first | exact @GlobalTheory.CovHt.RankInj.rank_le | exact GlobalTheory.CovHt.RankInj.rank_le | (intros; apply GlobalTheory.CovHt.RankInj.rank_le <;> assumption)
end _root_.GlobalTheory.T
