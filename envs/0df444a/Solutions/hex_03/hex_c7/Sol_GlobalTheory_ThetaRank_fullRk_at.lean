-- Prove2me | solution 1 for GlobalTheory.ThetaRank.fullRk_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:44.789746+00:00
-- url     : https://prove2.me/submissions/85bbf570-196d-4c36-979a-141737393a7b

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
import Theorems.hex_0a.hex_1e.Thm_GlobalTheory_ThetaRank_map_baseChange
import Theorems.hex_b4.hex_1d.Thm_GlobalTheory_ThetaRank_exists_smul_mem_cut
import Theorems.hex_9e.hex_2f.Thm_GlobalTheory_FullRankTest_descent
import Theorems.hex_a3.hex_89.Thm_GlobalTheory_FullRankTest_fullRk_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace GlobalTheory.ThetaRank
theorem _root_.solution (E : ExpDat Y) (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (C : ClassAt Y i j b k ∅ 1)
    (Z : CxAt Y i j b k ∅ 1) (h0 : C.ClassSum (Y.MtLat i j b k ∅ 1) (Y.thP i j b k ∅ 1))
    (hR : SeriesRational Y E i j b k C) (h1 : Z.OrthSum (allK Y i j b k))
    (h2 : Z.PosScalar (Y.thP i j b k ∅ 1)) (h3 : Z.GoodProj (allK Y i j b k) (eK Y i j b k)) :
    FullRk Y E i j b (SgJ Y E i j b) := by
  rw [GlobalTheory.FullRankTest.fullRk_iff]
  intro x hx
  have hT : C.thetaReps ≤ (ThJ Y E i j b).baseChange (X.Ok i k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, hh, P, hP, rfl⟩
    exact hR h hh P hP
  obtain ⟨c, hc, h⟩ := exists_smul_mem_cut Y i j b k ∅ 1 C Z h0 h1 h2 h3 _ hT _
    (Submodule.tmul_mem_baseChange_of_mem 1 hx)
  rw [eK, map_baseChange] at h
  exact GlobalTheory.FullRankTest.descent (X.Ok_inj i k) _ x c hc h
end GlobalTheory.ThetaRank
