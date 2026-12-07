-- Prove2me | solution 1 for UpperTheory.KN.iTot_eisensteinPow_eq_iD_eisensteinHatPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:53.504498+00:00
-- url     : https://prove2.me/submissions/5de57fc4-d533-445a-bbc5-4fc6d5acbe4a

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ITotEisensteinPowEqIDEisensteinHatPow
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_BKReal_PiSys_iD_ofA
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
namespace _root_.UpperTheory.KN
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (β : ℕ), toOD l ↥(OL LL) (ϖ.iTot (thetaW a LL) ↥LL.1 (fun _ => ⟨E ↥LL.1 l e ^ β, pow_mem (E_mem l e _) β⟩)) = ϖ.iD (thetaW a LL) ↥LL.1 (fun _ => Ehat ↥(OL LL) ↥LL.1 l e) ^ β := by
  intro l _ a e _ _ ϖ LL _ _ β
  refine (ϖ.iD_ofA (thetaW a LL) ↥LL.1 _).symm.trans ?_
  refine Eq.trans ?_ (map_pow (ϖ.iD (thetaW a LL) ↥LL.1) _ β)
  refine congrArg (ϖ.iD (thetaW a LL) ↥LL.1) ?_
  funext τ
  exact map_pow (ofA ↥(OL LL) ↥LL.1 l e) ⟨E ↥LL.1 l e, E_mem l e _⟩ β
end _root_.UpperTheory.KN
