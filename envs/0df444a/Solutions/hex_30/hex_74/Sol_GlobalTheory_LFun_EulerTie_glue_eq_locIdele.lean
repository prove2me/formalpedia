-- Prove2me | solution 1 for GlobalTheory.LFun.EulerTie.glue_eq_locIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:14:27.573458+00:00
-- url     : https://prove2.me/submissions/fc19ef00-1422-4d47-98d7-6a7629911190

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_LFun_EulerTie_comp_finComp
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_LFun_EulerTie_parts_locIdele
import Theorems.hex_cf.hex_ea.Thm_GlobalTheory_LFun_EulerTie_comp_glue
import Theorems.hex_8a.hex_a3.Thm_GlobalTheory_LFun_EulerTie_finComp_locIdele_self
import Theorems.hex_2c.hex_4c.Thm_GlobalTheory_LFun_EulerTie_finComp_locIdele_ne
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_57.hex_45.Thm_P2M_GlobalTheory_CMPrimeIdele_Comp_ext__3b99daa443cc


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
open scoped TensorProduct
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.LFun.EulerTie
namespace GlobalTheory.LFun.EulerTie
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {e : AE F E} (he : IsDelta (finComp F E) P e) {a : AE F E}
    {u : (P.adicCompletion E)ˣ} (h : finComp F E a P = u) : e * a + (1 - e) = (locIdele F P u : AE F E) := by
  obtain ⟨h1, h2, h3⟩ := comp_glue he a
  refine comp_finComp.ext' (h1.trans (parts_locIdele P u).1.symm) fun Q => ?_
  by_cases hQ : Q = P
  · subst hQ; rw [h2, h, finComp_locIdele_self]
  · rw [h3 Q hQ, finComp_locIdele_ne hQ]
end GlobalTheory.LFun.EulerTie
