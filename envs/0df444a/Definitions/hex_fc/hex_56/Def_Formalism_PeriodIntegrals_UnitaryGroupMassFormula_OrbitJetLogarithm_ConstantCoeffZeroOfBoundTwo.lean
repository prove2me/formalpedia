-- Prove2me | Definitions.hex_fc.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ConstantCoeffZeroOfBoundTwo
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ConstantCoeffZeroOfBoundTwo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:55:32.620118+00:00
-- url     : https://prove2.me/theorems/fc5684a6-ae28-41dd-80cc-c773d794d4dd
-- title:
--   Constant Coeff Zero Of Bound Two
-- statement:
--   Definitions and structural lemmas for Constant Coeff Zero Of Bound Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean

import Definitions.hex_a8.hex_b9.Def_Formalism_PeriodIntegrals_OrbAddOne
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
import Definitions.hex_6f.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdMonomialOne
import Definitions.hex_fc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ApplyAt0EqZeroOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace PI.OrbJet.AO
open MvPowerSeries Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet.OJ
variable {p : ℕ} [Fact p.Prime]
def ptE (D : D7) (z : Pl D) : ZMod 1 ↪ Pl D := ⟨fun _ => z, fun a b _ => Subsingleton.elim a b⟩
def gSub {τ : Type*} (ep : ℂ_[p]) (v : τ) : ZMod 2 → MvPowerSeries τ ℂ_[p] :=
  fun s => if s = 0 then (X v : MvPowerSeries τ ℂ_[p]) else C ep * X v
def f1 (N0 N1 : ℕ) (ep sg : ℂ_[p]) (be : MvPowerSeries (ZMod 2) ℂ_[p]) :
    MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p] :=
  (sg / 2) • ∑ a : Fin N0, ∑ b : Fin N1, subst (gSub ep ((0 : ZMod 1), a, b)) be
def fAll (D : D7) (N0 N1 : ℕ) (ep sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod 2) ℂ_[p]) :
    MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p] :=
  ∑ z : Pl D, (sg z / 2) • ∑ a : Fin N0, ∑ b : Fin N1, subst (gSub (ep z) (z, a, b)) (be z)
def Y1 (N0 N1 : ℕ) (ep sg : ℂ_[p]) (be : MvPowerSeries (ZMod 2) ℂ_[p]) :
    MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p] :=
  subst (jetLogG p 1 (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (f1 N0 N1 ep sg be))
def T1 (N0 N1 : ℕ) (c ep sg : ℂ_[p]) (be : MvPowerSeries (ZMod 2) ℂ_[p]) (j : ZMod 1 × Fin N0 × Fin N1 →₀ ℕ) :
    MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p] :=
  subst (psiA p c) (monomial j 1 * Y1 N0 N1 ep sg be)
end PI.OrbJet.AO
end


