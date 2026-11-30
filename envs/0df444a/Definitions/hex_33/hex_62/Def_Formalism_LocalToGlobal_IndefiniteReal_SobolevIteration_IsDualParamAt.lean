-- Prove2me | Definitions.hex_33.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsDualParamAt
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsDualParamAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T19:12:51.24696+00:00
-- url     : https://prove2.me/theorems/336266fd-f409-5d53-b92b-1b48c5eff564
-- title:
--   Is Dual Param At
-- statement:
--   Definitions and structural lemmas for Is Dual Param At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/IsDualParamAt.lean

import Definitions.hex_f0.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsLowPairZero
import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory IsDedekindDomain NumberField
namespace Formalism.IndefR.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def IsDualParamAt {S : HSp D} {Ss : D.what₂.Tau → SPar} (M : DSModel S Ss) (τ : D.what₂.Tau) (α : ℚ) {r s : ℕ}
    (lam' : Ix r s → ℚ) : Prop :=
  ∃ e : Fin S.rank ≃ Ix r s, ∀ a, (M.ε τ a = true ↔ (e a).isLeft = true) ∧ M.lam τ a = (α : ℝ) + (lam' (e a) : ℝ)
open Classical in

def ARvO (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T' : HSp D)
    (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T'.rank) (Fin T'.rank) ℂ)
    (BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (BT : D.what₂.Tau → Matrix (Fin T'.rank) (Fin T'.rank) ℂ)
    (pS pT : D.what₂.Tau → ℕ) (χS χT : (AE D)ˣ →* Circle)
    (om' : GA D S × GA D T' →* Module.End ℂ (WO S T' → ℂ)),
    Formalism.IndefR.Fock.Sk.PairSetup ψ θ S T' sS sT BS BT pS pT → IsWeilDatumO ψ S T' χS χT om' →
    ∀ (τ : D.what₂.Tau) (αT : ℚ), HasInfExp D χT τ αT →
    ∀ {Ss : D.what₂.Tau → SPar} (M : DSModel S Ss) (t i : ℕ) (al be ga de : List ℚ),
      ((HypA t al be ga de ∧ HypG t al be ga de ∧ IsDualParamAt M τ αT (lamA' t al be ga de)) ∨
        (HypA t al be ga de ∧ HypGm t al be ga de ∧ IsDualParamAt M τ αT (lamM' t al be ga de))) →
      1 ≤ i → i ≤ al.length + be.length → i ≤ ga.length + de.length → T'.SigOK →
      T'.sig (tauE D τ) = (al.length + be.length - i, ga.length + de.length - i) →
      (¬ (∃ a, lamA al be ga de a = ((t : ℚ) + 1) / 2) ∨ ¬ (∃ a, lamA al be ga de a = -(((t : ℚ) + 1) / 2))) →
      ∀ f₀ : WO S T' → ℂ, IsThetaFunO ψ S T' f₀ →
        (∀ τ', IsFockVacAt (heisO ψ S T') θ τ' (cplxO (sS τ') (sT τ')) f₀) →
      ∀ B : MvPolynomial (FVar D T'.rank S.rank) ℂ → M.Vec → (GA D T' → ℂ),
        IsLowPair θ M om' (pureTensorO ψ θ S T' sS sT BS BT f₀) B →
        (∀ v, IsLinearMap ℂ (fun φ => B φ v)) →
        (∀ φ τ' (v : M.Vec) (w w' : M.sm τ') (c : ℂ),
          B φ (Function.update v τ' (c • w + w')) = c • B φ (Function.update v τ' w) + B φ (Function.update v τ' w')) →
        (∀ φ τ' (v : M.Vec) (g' : GA D T'), ∃ ℓ : M.H τ' →ₗ[ℂ] ℂ, Sobolev₂ (lieAt S τ') (M.rep τ') ℓ ∧
          ∀ w : M.sm τ', ℓ w = B φ (Function.update v τ' w) g') →
        B = 0
end Formalism.IndefR.Tow
end


