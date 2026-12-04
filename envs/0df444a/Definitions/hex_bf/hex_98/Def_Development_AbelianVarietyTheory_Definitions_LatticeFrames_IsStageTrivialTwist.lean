-- Prove2me | Definitions.hex_bf.hex_98.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsStageTrivialTwist
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsStageTrivialTwist
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:14:34.75117+00:00
-- url     : https://prove2.me/theorems/bf98c716-41ef-56e8-80b6-5dd6a3e1c8bc
-- title:
--   Is Stage Trivial Twist
-- statement:
--   Definitions and structural lemmas for Is Stage Trivial Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsStageTrivialTwist.lean

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
namespace GlobalTheory.ChainTw.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def tw0 (c : Com D) (ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) : Twist D := ⟨c.Pg, ∅, c.chi, ξ⟩
open Classical in

def comQ (c : Com D) (Q : Finset (Pl D.host.E)) (ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) : Com D :=
  { c with
    P := ⟨⨅ PP : {PP : c.Pg // PP.1 ∉ Q}, (Pi.evalMonoidHom (fun PP : c.Pg => GL (Fin D.R.r) (kP PP.1)) PP.1).ker, 1⟩
    chi := fun j PP => if PP ∈ Q then (ξ PP)⁻¹ else c.chi j PP }
def twStage (w : Twist D) (j : ℕ) (s : PiLocalization₂ D) (hr : D.R.r ≤ s.V.rank) : PiLocalization₂ D :=
  { s with L := Lev.datY s.V.rank D.R.r D.R.t j hr w.Pg w.Q (LevelP.triv _ _ _) w.chi w.ξ Lev.Frm.B }
end GlobalTheory.ChainTw.Check
end


