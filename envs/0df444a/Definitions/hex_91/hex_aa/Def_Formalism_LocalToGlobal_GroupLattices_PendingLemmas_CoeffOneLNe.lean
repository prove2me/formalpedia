-- Prove2me | Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:03:27.232646+00:00
-- url     : https://prove2.me/theorems/91aa0b1a-5e6c-5caf-80fa-4c9ae3b8dcd1
-- title:
--   Coeff One LNe
-- statement:
--   Definitions and structural lemmas for Coeff One LNe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean

import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Pend
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p : ℕ} [Fact p.Prime] (g : G1 p)
def LTIso : Prop :=
  ∃ (ep : (WW p)ˣ) (th : PowerSeries (WW p)), PowerSeries.constantCoeff th = 0 ∧ IsUnit (PowerSeries.coeff 1 th) ∧
    PowerSeries.subst (PowerSeries.map (wToC p) th) (PowerSeries.map (k0ToC p) (Formalism.MainNotions.FormalGroupSystem.logF p)) =
      PowerSeries.C (wToC p (ep : WW p)) * g.l
variable {g}
def epOf (h : LTIso g) : (WW p)ˣ := h.choose
def thOf (h : LTIso g) : PowerSeries (WW p) := h.choose_spec.choose
variable (g)
def beC (ep : ℂ_[p]) : MvPowerSeries (Fin 2) ℂ_[p] :=
  g.be (g.pt (C ep⁻¹ * X (0 : Fin 2))) (g.pt (C ep⁻¹ * X (1 : Fin 2)))
def BeRat (ep : ℂ_[p]) : Prop := ∃ b : MvPowerSeries (Fin 2) (K0 p), map (k0ToC p) b = beC g ep
def beOf (ep : ℂ_[p]) : MvPowerSeries (Fin 2) (K0 p) :=
  open Classical in if h : BeRat g ep then h.choose else 0
variable {g}
def beLT (h : LTIso g) : MvPowerSeries (Fin 2) (K0 p) := beOf g (wToC p (epOf h : WW p))
end Formalism.L2.G.Pend


