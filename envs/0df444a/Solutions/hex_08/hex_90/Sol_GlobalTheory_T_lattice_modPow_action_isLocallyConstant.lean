-- Prove2me | solution 1 for GlobalTheory.T.lattice_modPow_action_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:14:25.792051+00:00
-- url     : https://prove2.me/submissions/e7f1f372-b56d-4ff9-a769-5ef3d28eb162

import Mathlib
import Definitions.hex_67.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeModPowActionIsLocallyConstant
import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_cd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeModPowActionIsLocallyConstantStatement
import Theorems.hex_7f.hex_73.Thm_GlobalTheory_InertiaEigenvalues_actQ_pow_isLocallyConstant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A : GRep G ℚ_[l] LL O) (LA : Lattice (O := O) A.ρ) (r : ℕ) (hI : StableSub LA (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)) (x : ↥LA.T ⧸ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)), IsLocallyConstant fun g : G => actQ LA _ hI g x := by
  first | exact @GlobalTheory.InertiaEigenvalues.actQ_pow_isLocallyConstant | exact GlobalTheory.InertiaEigenvalues.actQ_pow_isLocallyConstant | (intros; apply GlobalTheory.InertiaEigenvalues.actQ_pow_isLocallyConstant <;> assumption)
end _root_.GlobalTheory.T
