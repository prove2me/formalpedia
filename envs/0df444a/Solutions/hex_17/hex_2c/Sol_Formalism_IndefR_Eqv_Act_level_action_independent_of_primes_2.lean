-- Prove2me | solution 2 for Formalism.IndefR.Eqv.Act.level_action_independent_of_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:23:26.353662+00:00
-- url     : https://prove2.me/submissions/63f58f6b-47b2-46dc-961e-fd24df861c02

import Definitions.hex_14.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PrincipalLevelAction
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
import Theorems.hex_db.hex_49.Thm_Formalism_IndefR_Eqv_Act_level_action_congr
import Theorems.hex_1f.hex_a8.Thm_Formalism_IndefR_Eqv_Act_mem_parLev_datY_noQ
import Theorems.hex_c2.hex_d2.Thm_Formalism_IndefR_Eqv_Act_levFn_datY_noQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)}
variable {n r : ℕ} {κF : Type} [CommRing κF]
namespace Formalism.IndefR.Eqv.Act
theorem _root_.solution (hn : V.rank ≤ r) (hr : r ≤ V.rank) (t j : ℕ) (Pg Q : Finset (Pl D.host.E))
    (P : LevelP Pg r ℂ) (χ : ℕ → ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (ξ ξ' : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (fr : Formalism.IndefR.Lev.Frm)
    (g0 : G0 Pg r) :
    actG0 V β (datY V.rank r t j hr Pg Q P χ ξ fr) g0 = actG0 V β (datY V.rank r t j hr Pg ∅ P χ ξ' fr) g0 := by
  refine level_action_congr (L1 := datY V.rank r t j hr Pg Q P χ ξ fr) (L2 := datY V.rank r t j hr Pg ∅ P χ ξ' fr) g0 g0
    (fun κ => ?_) (fun κ => ?_)
  · unfold IsLevelLift
    rw [mem_parLev_datY_noQ hn hr t j Pg Q P χ ξ ξ' fr]
    rfl
  · unfold levChi
    rw [levFn_datY_noQ hn hr t j Pg Q P χ ξ ξ' fr]
end Formalism.IndefR.Eqv.Act
