-- Prove2me | Definitions.hex_22.hex_dc.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCoefficients
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCoefficients
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:45:40.470717+00:00
-- url     : https://prove2.me/theorems/22dc5dd0-aafd-5832-9878-a73770f6dc7f
-- title:
--   Witt Fraction To Coefficients
-- statement:
--   Definitions and structural lemmas for Witt Fraction To Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittFractionToCoefficients.lean

import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
abbrev pendG (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    {g : Formalism.MainNotions.GL3Theta.G1 p} (hLT : LTIso g) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p]) :
    Pend X :=
  pendC X E hfin hst (beLT hLT) (thFOf X pos F)
def wittFractionToCoefficients {X : Sys p} (Y : Pend X) : K0 p →+* Y.Kc := algebraMap (K0 p) Y.Kc
section Ties
variable (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    {g : Formalism.MainNotions.GL3Theta.G1 p} (hLT : LTIso g) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p])
end Ties
end Formalism.L2.G.Pend


