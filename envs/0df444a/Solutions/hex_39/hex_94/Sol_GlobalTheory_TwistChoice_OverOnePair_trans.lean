-- Prove2me | solution 1 for GlobalTheory.TwistChoice.OverOnePair.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:08:18.189022+00:00
-- url     : https://prove2.me/submissions/a36b8175-d489-418e-b254-554848d0fc06

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivMapLattice
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
namespace GlobalTheory.TwistChoice
namespace OverOnePair
theorem _root_.solution (hG : IsGalois ℚ ↥D.LL0) {w w' w'' : D.what₂.places.Pl} (h : OverOnePair D w w')
    (h' : OverOnePair D w' w'') : OverOnePair D w w'' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl fun x => (h x).trans (h' x)
  · exact Or.inr fun x => (h.conj hG x).trans (h' x)
  · exact Or.inr fun x => (h x).trans (h' x)
  · have h1 := h.conj hG
    rw [D.what₂.places.conj_conj] at h1
    exact Or.inl fun x => (h1 x).trans (h' x)
end OverOnePair
end GlobalTheory.TwistChoice
