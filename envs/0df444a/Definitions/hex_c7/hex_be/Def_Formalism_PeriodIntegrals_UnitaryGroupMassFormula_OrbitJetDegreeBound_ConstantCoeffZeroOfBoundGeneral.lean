-- Prove2me | Definitions.hex_c7.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ConstantCoeffZeroOfBoundGeneral
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ConstantCoeffZeroOfBoundGeneral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:08:39.610087+00:00
-- url     : https://prove2.me/theorems/c7bedc0e-2832-50e4-aa2a-c63b23ff4c3e
-- title:
--   Constant Coeff Zero Of Bound General
-- statement:
--   Definitions and structural lemmas for Constant Coeff Zero Of Bound General, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ConstantCoeffZeroOfBoundGeneral.lean

import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ
section Lin
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} {l : ℕ} [Fact l.Prime]
end Lin
variable (D : D7) (p : ℕ) [Fact p.Prime]
def Fk (N0 N1 : ℕ) (ep sg : ℂ_[p]) (be : MvPowerSeries (ZMod (nP D p)) ℂ_[p])
    (k : ZMod (nP D p) × Fin N0 × Fin N1 →₀ ℕ) : MvPowerSeries (ZMod (nP D p) × Fin N0 × Fin N1) ℂ_[p] :=
  Tri.sol ep (fun w => C ep * jetLogG p (nP D p) w) (monomial k 1 * Eorb D p (N0 := N0) (N1 := N1) sg be)
def Pm (N0 N1 : ℕ) (ep : ℂ_[p]) (R : Finset (Pl D)) (sg : Pl D → ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]) (m : Pl D × Fin N0 × Fin N1 →₀ ℕ) :
    MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p] :=
  ∏ r ∈ R, rename (pE D p r (Fin N0 × Fin N1)) (Fk D p N0 N1 ep (sg r) (be r) (resM D p r m))
end PI.OrbJet.AU
end


