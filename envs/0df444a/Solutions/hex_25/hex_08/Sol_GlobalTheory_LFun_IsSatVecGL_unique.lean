-- Prove2me | solution 1 for GlobalTheory.LFun.IsSatVecGL.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:17:54.880636+00:00
-- url     : https://prove2.me/submissions/79570754-71ee-4332-9316-e4df2d0822cb

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_95.hex_d5.Thm_GlobalTheory_LFun_eq_of_satEig_eq
import Theorems.hex_25.hex_90.Thm_GlobalTheory_LFun_exists_isUnifV
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LFun_qV_ne_zero
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {w}
variable {ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {x : V} {B B' : Multiset ℂˣ}
namespace GlobalTheory.LFun
namespace IsSatVecGL
theorem _root_.solution (h : IsSatVecGL w ρ x B) (h' : IsSatVecGL w ρ x B') : B = B' := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUnifV w
  exact eq_of_satEig_eq (qV_ne_zero w) h.2.2.1 h'.2.2.1 fun j hj =>
    smul_left_injective ℂ h.1 ((h.2.2.2 ϖ hϖ j hj).symm.trans (h'.2.2.2 ϖ hϖ j hj))
end IsSatVecGL
end GlobalTheory.LFun
