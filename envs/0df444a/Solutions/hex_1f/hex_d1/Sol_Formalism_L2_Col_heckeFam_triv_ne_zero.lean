-- Prove2me | solution 1 for Formalism.L2.Col.heckeFam_triv_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:31:35.164973+00:00
-- url     : https://prove2.me/submissions/d61750bf-1770-4e30-9b83-6ed1fd923799

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_87.hex_64.Thm_Formalism_L2_Col_DecoSet_heckeSet_base_nonempty
import Theorems.hex_58.hex_71.Thm_Formalism_L2_Col_DecoPts_mem_nb_iff
import Theorems.hex_a9.hex_e1.Thm_Formalism_L2_Col_heckeD_trivOne
import Theorems.hex_cf.hex_ae.Thm_Formalism_L2_Col_SplitOff_conjP_ne
import Theorems.hex_f5.hex_eb.Thm_Formalism_L2_Col_SplitOff_ne_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution [NeZero n] (S0 : Set (HeightOneSpectrum (𝓞 E))) (P : LevOff ST SG S0) {i : ℕ}
    (hi : i ≤ n) :
    heckeFam (trivPts K E n ST SG) S0 (P, i) ≠ 0 := by
  intro h
  have h1 := heckeD_trivOne K E n ST SG P.1.asIdeal i (DecoSet.base E n ST SG)
  have h2 : (heckeD (trivPts K E n ST SG) P.1.asIdeal i).op = 0 := h
  rw [h2] at h1
  obtain ⟨e, he⟩ := DecoSet.heckeSet_base_nonempty (ST := ST) (SG := SG) (n := n) P.1 P.conjP_ne
    (fun Q => P.ne_of_mem (Or.inl (Or.inr Q.2))) (fun w => P.ne_of_mem (Or.inr w.2)) hi
  have h3 : e ∈ (trivPts K E n ST SG).nb P.1.asIdeal i (DecoSet.base E n ST SG) :=
    ((trivPts K E n ST SG).mem_nb_iff P.1 i _ e).2 he
  have h4 : (((trivPts K E n ST SG).nb P.1.asIdeal i (DecoSet.base E n ST SG)).card : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h3)
  exact h4 h1.symm
end Formalism.L2.Col
