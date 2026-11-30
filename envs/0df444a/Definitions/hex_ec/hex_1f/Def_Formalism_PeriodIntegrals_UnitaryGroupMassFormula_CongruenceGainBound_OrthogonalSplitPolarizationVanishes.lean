-- Prove2me | Definitions.hex_ec.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_OrthogonalSplitPolarizationVanishes
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_OrthogonalSplitPolarizationVanishes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:57.76858+00:00
-- url     : https://prove2.me/theorems/ec1f3067-2d5e-5718-b33c-3ec82e1c3d20
-- title:
--   Orthogonal Split Polarization Vanishes
-- statement:
--   Definitions and structural lemmas for Orthogonal Split Polarization Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/OrthogonalSplitPolarizationVanishes.lean

import Definitions.hex_f3.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_OneOfConstantCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset PI.PadicCongruence
open Formalism.MainNotions.G hiding al g0 gam lg rho
namespace PI.UnitaryGroupMassFormula.PadicGainBound
section Cong
variable (Sh : Shape) {Kc : Type} [Field Kc] (Oc : Subring Kc)
def Wt (p : ℕ) (TT : ∀ v, Finset (Fin (Sh.n' v))) (v : Fin Sh.nV) (e : Fin (Sh.n' v)) (a : Fin Sh.r0) (b : Fin Sh.r1)
    (D : ℕ) (j : ℕ → ℕ) : MvPowerSeries (AV Sh) (MvPolynomial Sh.FrV Kc) :=
  ∑ l ∈ range (D + 1), MvPowerSeries.C (MvPolynomial.C ((-1 : Kc) ^ l)) *
    (zt p Sh Kc v (FormalGroupSystem.posSub e (2 * l)) (j l) a b + ut p Sh Kc TT v (FormalGroupSystem.posSub e (2 * l)) (j l) a b)
end Cong
section Expand
variable (Sh : Shape) {Kc : Type} [Field Kc]
end Expand
end PI.UnitaryGroupMassFormula.PadicGainBound


