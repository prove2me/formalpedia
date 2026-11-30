-- Prove2me | solution 1 for Formalism.IndefR.Fock.CCR.aMinusAll_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:47:14.932257+00:00
-- url     : https://prove2.me/submissions/de8bc191-03a7-4800-ad49-3438a66c98cb

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.CCR
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fock.CCR
theorem _root_.solution {m n : ℕ} (hs : Mx D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)) (θ : InfFam D)
    (J : D.what₂.Tau → Matrix (Fin m) (Fin n) ℂ → Matrix (Fin m) (Fin n) ℂ)
    (B : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) (B' : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (k : FVar D m n)
    (f : Mx D m n → ℂ) :
    aMinusAll hs θ J B B' k f =
      (-((fockScale D k.1 : ℂ)⁻¹)) • dRho hs θ k.1 (unitMap (B k.1) (B' k.1) k.2.1 k.2.2) f +
        (-((fockScale D k.1 : ℂ)⁻¹) * Complex.I) • dRho hs θ k.1 (J k.1 (unitMap (B k.1) (B' k.1) k.2.1 k.2.2)) f := by

  unfold aMinusAll annih
  first
  | module
  | rw [smul_add, smul_smul]
end Formalism.IndefR.Fock.CCR
