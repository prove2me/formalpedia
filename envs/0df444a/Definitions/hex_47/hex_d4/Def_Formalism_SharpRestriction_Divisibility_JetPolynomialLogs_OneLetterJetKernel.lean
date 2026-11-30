-- Prove2me | Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
-- name    : Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:09:09.474459+00:00
-- url     : https://prove2.me/theorems/47d4088f-8472-40ce-98ec-968b2a078b4a
-- title:
--   One Letter Jet Kernel
-- statement:
--   Definitions and structural lemmas for One Letter Jet Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
abbrev V1 (N0 N1 : ℕ) := ZMod 1 × Fin N0 × Fin N1
def prEquiv (N0 N1 : ℕ) : V1 N0 N1 ≃ Fin N0 × Fin N1 where
  toFun w := w.2
  invFun x := (0, x)
  left_inv w := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv x := rfl
def KernelTwistOneLetterVanishing : Prop :=
  ∀ (L : product_zeroth_first_parts.Loc1) (ep0 : ℂ_[L.l]) (be : MvPowerSeries (ZMod 2) ℂ_[L.l]), ‖ep0‖ = 1 → product_zeroth_first_parts.B3 L.l 2 be →
    L.B0 ep0 be →
    ∃ (g : Fin L.N0 × Fin L.N1 → MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l])
      (U : MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l]) (sgn ep : ℂ_[L.l]), ‖ep‖ = 1 ∧
      (∀ y, MvPowerSeries.constantCoeff (g y) = 0) ∧
      (∀ y, MvPowerSeries.subst g (oneLog (K := ℂ_[L.l]) L.l y) = MvPowerSeries.X y) ∧
      Integral U ∧ (sgn = 1 ∨ sgn = -1) ∧
      MvPowerSeries.subst (fun v : ZMod 1 × Fin L.N0 × Fin L.N1 =>
        MvPowerSeries.C ep0 * (MvPowerSeries.X v.2 : MvPowerSeries (Fin L.N0 × Fin L.N1) ℂ_[L.l])) L.Th =
        thetaOne g U sgn ep be
section Apply
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]
def psi : MvPolynomial (product_zeroth_first_parts.XZ Lt N0 N1) ℤ →+*
    MvPolynomial (Lt × Fin N0 × Fin N1) (MvPolynomial (Lt × ℕ × Fin N0) ℂ_[l]) :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C).comp ((MvPolynomial.C).comp (Int.castRingHom ℂ_[l])))
    (Sum.elim (fun v => MvPolynomial.C (MvPolynomial.X v)) MvPolynomial.X)
end Apply
def frIdx {Lt : Type} {N0 : ℕ} : Lt × Fin N0 × Fin N0 → Lt × ℕ × Fin N0 := fun v => (v.1, (v.2.1 : ℕ), v.2.2)
section One
variable (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]
def psi1 : MvPolynomial (product_zeroth_first_parts.XZ (ZMod 1) N0 N1) ℤ →+*
    MvPolynomial (Fin N0 × Fin N1) (MvPolynomial (ZMod 1 × ℕ × Fin N0) ℂ_[l]) :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C).comp ((MvPolynomial.C).comp (Int.castRingHom ℂ_[l])))
    (Sum.elim (fun v => MvPolynomial.C (MvPolynomial.X v)) (fun z => MvPolynomial.X z.2))
def frIdx1 : Fin N0 × Fin N0 → ZMod 1 × ℕ × Fin N0 := fun v => (default, (v.1 : ℕ), v.2)
end One
section Unr
variable (l : ℕ) [Fact l.Prime]
def iZ : ℤ_[l] →+* ℂ_[l] := (algebraMap ℚ_[l] ℂ_[l]).comp (PadicInt.Coe.ringHom)
def muN (N : ℕ) : Set ℂ_[l] := {w | w ^ N = 1}
def RN (N : ℕ) : Subring ℂ_[l] := Subring.closure (muN l N ∪ Set.range (iZ l))
end Unr
section Unr2
variable (l : ℕ) [Fact l.Prime]
end Unr2
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel


