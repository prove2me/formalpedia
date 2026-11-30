-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.FamilyAtPlace.perpD_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:54:18.666563+00:00
-- url     : https://prove2.me/submissions/6d6298ab-0b61-4aa8-9bbb-09fc3720e47d

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_18.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PFamAt
import Theorems.hex_fe.hex_90.Thm_PositivityTheory_Rg_BcB_CV_FamilyAtPlace_perp_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.FamilyAtPlace
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
namespace PositivityTheory.Rg.BcB.CV.FamilyAtPlace
theorem _root_.solution {K : Type} [Field K] (σ : K →+* K) {n : ℕ} (d : GL (Fin n) K) {W W' : Submodule K (Fin n → K)}
    (h : W ≤ W') : perpD σ d W' ≤ perpD σ d W :=
  Submodule.map_mono (perp_anti σ h)
end PositivityTheory.Rg.BcB.CV.FamilyAtPlace
