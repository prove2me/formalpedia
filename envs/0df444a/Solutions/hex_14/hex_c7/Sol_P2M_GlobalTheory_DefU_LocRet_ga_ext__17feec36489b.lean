-- Prove2me | solution 1 for P2M_GlobalTheory_DefU_LocRet_ga_ext__17feec36489b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:19.375482+00:00
-- url     : https://prove2.me/submissions/154ccccc-d54f-4e1c-aa59-905123b3bde5

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
noncomputable section
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.LocRet
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : HeightOneSpectrum (𝓞 E))
variable {w} {n : ℕ}
namespace GlobalTheory.DefU.LocRet
theorem _root_.solution {g h : GA E n} (h1 : GeneralLinearGroup.map (pInf E) g = GeneralLinearGroup.map (pInf E) h)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 E), GeneralLinearGroup.map ((pLoc E v).comp (pFin E)) g =
      GeneralLinearGroup.map ((pLoc E v).comp (pFin E)) h) : g = h := by
  refine ga_ext h1 (Units.ext (Matrix.ext fun i j => FiniteAdeleRing.ext E fun v => ?_))
  exact congrArg (fun x : GL (Fin n) (v.adicCompletion E) => x.val i j) (h2 v)
end GlobalTheory.DefU.LocRet
