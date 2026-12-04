-- Prove2me | solution 1 for Formalism.L2.Col.upN_upN_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:43:41.042344+00:00
-- url     : https://prove2.me/submissions/6f04b962-0968-4df0-93cb-472fb3058795

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_72.hex_e5.Thm_Formalism_L2_Col_SameAt_sup
import Theorems.hex_7e.hex_e8.Thm_Formalism_L2_Col_conjP_conjP_eq
import Theorems.hex_74.hex_bb.Thm_Formalism_L2_Col_isUnimodular_eq_of_sameAt
import Theorems.hex_1c.hex_50.Thm_Formalism_L2_Col_sameAt_upA_upN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hlat : Submodule.IsLattice E N)
    (huni : IsUnimodular (hStd E n) N) {P P' : HeightOneSpectrum (𝓞 E)} (hne : conjPrime₂ P ≠ P)
    (hne' : conjPrime₂ P' ≠ P') (hPP : P ≠ P') (hPc : P ≠ conjPrime₂ P') (hPc' : P' ≠ conjPrime₂ P) {x x' : Sp E n}
    (hx : x ∈ N) (hx' : x' ∈ N) (hx1 : x ∈ upN P'.asIdeal N x') (hx1' : x' ∈ upN P.asIdeal N x) :
    upN P'.asIdeal (upN P.asIdeal N x) x' = upN P.asIdeal (upN P'.asIdeal N x') x := by
  obtain ⟨l1, u1, s1, -, -⟩ := upN_spec hlat huni P hne hx
  obtain ⟨l1', u1', s1', -, -⟩ := upN_spec hlat huni P' hne' hx'
  obtain ⟨l2, u2, s2, -, -⟩ := upN_spec l1 u1 P' hne' hx1'
  obtain ⟨l2', u2', s2', -, -⟩ := upN_spec l1' u1' P hne hx1
  have good : ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ conjPrime₂ P → Q ≠ conjPrime₂ P' →
      SameAt Q (upN P'.asIdeal (upN P.asIdeal N x) x') (upN P.asIdeal (upN P'.asIdeal N x') x) := by
    intro Q hQ hQ'
    by_cases h1 : Q = P
    · subst h1
      have a1 := (s2 Q hPP hQ').symm
      have a2 := (sameAt_upA_upN hlat huni Q hne hx).symm
      have a3 : SameAt Q (upA Q.asIdeal N x) (upA Q.asIdeal (upN P'.asIdeal N x') x) := (s1' Q hPP hQ').sup _
      have a4 := sameAt_upA_upN l1' u1' Q hne hx1
      exact ((a1.trans a2).trans a3).trans a4
    · by_cases h2 : Q = P'
      · subst h2
        have a1 := (sameAt_upA_upN l1 u1 Q hne' hx1').symm
        have a2 : SameAt Q (upA Q.asIdeal (upN P.asIdeal N x) x') (upA Q.asIdeal N x') := ((s1 Q h1 hQ).symm).sup _
        have a3 := sameAt_upA_upN hlat huni Q hne' hx'
        have a4 := s2' Q h1 hQ
        exact ((a1.trans a2).trans a3).trans a4
      · exact (((s2 Q h2 hQ').symm.trans (s1 Q h1 hQ).symm).trans (s1' Q h2 hQ')).trans (s2' Q h1 hQ)
  refine isUnimodular_eq_of_sameAt u2 u2' fun Q => ?_
  by_cases h1 : Q = conjPrime₂ P
  · right
    rw [h1, conjP_conjP_eq]
    exact good P hne.symm hPc
  · by_cases h2 : Q = conjPrime₂ P'
    · right
      rw [h2, conjP_conjP_eq]
      exact good P' hPc' hne'.symm
    · exact Or.inl (good Q h1 h2)
end Formalism.L2.Col
