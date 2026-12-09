-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairDom.isMulRightInvariant_GA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:37:17.82384+00:00
-- url     : https://prove2.me/submissions/7fb5bb2a-26bd-4b99-b124-f4232b9d5b3d

import Mathlib
import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_f1.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasure
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1d.hex_68.Thm_GlobalTheory_CompanionTheory_AdelicHaar_exists_haar_rightInvariant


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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairDom
namespace GlobalTheory.CompanionTheory.PairDom
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    [m : MeasurableSpace (GA E a)] [hm : BorelSpace (GA E a)] (μ : Measure (GA E a)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  obtain ⟨ν, h1, h2⟩ := GlobalTheory.CompanionTheory.AdelicHaar.exists_haar_rightInvariant E a
  have e : m = CuspidalL2GL.measurableSpace_GA E a := hm.measurable_eq
  subst e
  haveI := CuspidalL2GL.t2Space_GA E a
  haveI := CuspidalL2GL.locallyCompactSpace_GA E a
  haveI := CuspidalL2GL.secondCountableTopology_GA E a
  rw [Measure.isMulLeftInvariant_eq_smul μ ν]
  infer_instance
end GlobalTheory.CompanionTheory.PairDom
