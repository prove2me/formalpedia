-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:10:43.824155+00:00
-- url     : https://prove2.me/submissions/259786c7-5feb-4c6b-8052-2fb2237f3331

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e8.hex_4f.Thm_Formalism_UG_P_levelv_denom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution (a : E ⊗[F] v.adicCompletion F) :
    ∃ r : 𝓞 F, r ≠ 0 ∧ inclE (F := F) (E := E) (v.adicCompletion F) (algebraMap F E (r : F)) * a ∈
      tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring := by
  obtain ⟨N, hN, hmem⟩ := levelv_denom v a
  refine ⟨(N : 𝓞 F), Nat.cast_ne_zero.2 hN, ?_⟩
  have : inclE (F := F) (E := E) (v.adicCompletion F) (algebraMap F E (((N : 𝓞 F)) : F)) * a =
      N • a := by
    rw [nsmul_eq_mul]
    congr 1
    have h0 : (((N : 𝓞 F)) : F) = (N : F) := map_natCast (algebraMap (𝓞 F) F) N
    rw [h0, map_natCast, map_natCast]
  rw [this]
  exact hmem
end Formalism.MainNotions.Gaps.CC.WA
