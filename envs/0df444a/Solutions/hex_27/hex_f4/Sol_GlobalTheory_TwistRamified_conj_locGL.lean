-- Prove2me | solution 1 for GlobalTheory.TwistRamified.conj_locGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:59.928247+00:00
-- url     : https://prove2.me/submissions/aae7577d-f1eb-48ae-9909-d541b4930556

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_ff.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationDivZpowOrd
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_CuspRep_pLoc_locGL
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.TwistRamified
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TwistRamified
theorem _root_.solution {a : ℕ} (v : HeightOneSpectrum (𝓞 E)) (g : GL (Fin a) (Af E))
    (h : GL (Fin a) (v.adicCompletion E)) :
    g⁻¹ * locGL E a v h * g = locGL E a v ((GeneralLinearGroup.map (pLoc E v) g)⁻¹ * h *
      GeneralLinearGroup.map (pLoc E v) g) := by
  have key : ∀ w, GeneralLinearGroup.map (pLoc E w) (g⁻¹ * locGL E a v h * g) =
      GeneralLinearGroup.map (pLoc E w) (locGL E a v ((GeneralLinearGroup.map (pLoc E v) g)⁻¹ * h *
        GeneralLinearGroup.map (pLoc E v) g)) := by
    intro w
    by_cases hw : w = v
    · subst hw
      rw [pLoc_locGL, map_mul, map_mul, map_inv, pLoc_locGL]
    · rw [pLoc_locGL_of_ne hw, map_mul, map_mul, pLoc_locGL_of_ne hw, mul_one, map_inv, inv_mul_cancel]
  refine Units.ext (Matrix.ext fun i j => FiniteAdeleRing.ext (R := 𝓞 E) E fun w => ?_)
  exact congrArg (fun M : GL (Fin a) (w.adicCompletion E) => (M : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j)
    (key w)
end GlobalTheory.TwistRamified
