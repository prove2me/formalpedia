-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.ROset_countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:55:04.462147+00:00
-- url     : https://prove2.me/submissions/4bb5c2fe-e63f-4ebf-94d1-5aac1863f55a

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Theorems.hex_91.hex_61.Thm_Formalism_L2_SG_TermOp_Vanish_countable_nf
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) :
    (ROset X F0 F0' Λ Λ' γ).Countable := by
  haveI : Countable X.B.I.E := countable_nf X.B.I.E
  haveI : Countable (Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) := inferInstanceAs (Countable (Fin _ → Fin _ → _))
  have hsub : ROset X F0 F0' Λ Λ' γ ⊆ ⋃ M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E,
      {s : X.B.I.Ginf | ∀ v, uMat (s v) = (X.B.I.P v)⁻¹ * M.map (X.B.I.φ v) * X.B.I.P v} := by
    intro y hy
    obtain ⟨x, n, hx, hyx, -, -⟩ := hy
    obtain ⟨M, -, h1, -, -⟩ := hx
    rw [Set.mem_iUnion]
    refine ⟨(M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E), ?_⟩
    rw [Set.mem_setOf_eq, hyx]
    exact h1
  refine Set.Countable.mono hsub (Set.countable_iUnion fun M => Set.Subsingleton.countable ?_)
  intro s hs s' hs'
  funext v
  apply Subtype.ext
  apply Units.ext
  show uMat (s v) = uMat (s' v)
  rw [hs v, hs' v]
end Formalism.L2.SG.TermOp.Vanish
