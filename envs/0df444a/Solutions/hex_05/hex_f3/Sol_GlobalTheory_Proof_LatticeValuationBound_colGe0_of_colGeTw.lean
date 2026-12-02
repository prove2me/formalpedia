-- Prove2me | solution 1 for GlobalTheory.Proof.LatticeValuationBound.colGe0_of_colGeTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:24.224181+00:00
-- url     : https://prove2.me/submissions/79c40a95-1d58-40e2-9dec-6977a75a6dba

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_8b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeValuationBound
import Theorems.hex_6c.hex_26.Thm_GlobalTheory_Proof_LatticeValuationBound_col_heq
import Theorems.hex_ac.hex_36.Thm_GlobalTheory_Proof_LatticeValuationBound_VGe_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeValuationBound
variable {D : D7}
namespace GlobalTheory.Proof.LatticeValuationBound
theorem _root_.solution (T : TwForms D) (h0 : StepZeroRef D) {u : D.what₂.Word} {w : D.what₂.places.Pl}
    {x : ((D.fm u).lat 0).V} {s : ℝ} (h : ColGeTw T u D.what₂.mu0 w x s) : ColGe0 D u w x s := by
  obtain ⟨y, hy, hv⟩ := h
  refine ⟨(T.eMu0 u D.R.m le_rfl).symm y, ?_, VGe_symm _ _ _ (T.eMu0_lat u D.R.m le_rfl) hv⟩
  have h1 := T.eMu0_emb u D.R.m le_rfl ((T.eMu0 u D.R.m le_rfl).symm y)
  rw [LinearEquiv.apply_symm_apply, hy] at h1
  exact eq_of_heq (h1.symm.trans (col_heq (D.memberColumns_twistedChain_base u) (h0 u _)))
end GlobalTheory.Proof.LatticeValuationBound
