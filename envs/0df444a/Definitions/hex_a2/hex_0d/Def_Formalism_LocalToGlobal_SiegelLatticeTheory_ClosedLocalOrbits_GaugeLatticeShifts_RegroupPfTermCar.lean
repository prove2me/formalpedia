-- Prove2me | Definitions.hex_a2.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfTermCar
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfTermCar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:58:02.241653+00:00
-- url     : https://prove2.me/theorems/a20deb03-d0a9-5a9e-b4e5-038e76d13c8b
-- title:
--   Regroup Pf Term Car
-- statement:
--   Definitions and structural lemmas for Regroup Pf Term Car, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfTermCar.lean

import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_e1.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_TermStableHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
namespace Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
open Formalism.L2.SG.HidaSetting Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
section TermCarSec
def RatIsoC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (γ : X.B.I.GA), γ ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I →
    ∃ σ : (VS D).V ≃ₗ[D.host.E] (VS D).V, RatLink X γ σ ∧ σ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT
def ModGOfAtC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (g1 : X.B.I.Gf) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    (∀ y, y ∈ Λ ↔ X.B.I.fmat g1⁻¹ *ᵥ incl X.B.I (X.crd y) ∈ X.B.I.Lf) →
    ∀ v, InAt X.B.I X.B.g X.B.g (X.B.I.fmat g1⁻¹ *ᵥ incl X.B.I (X.crd v)) → ModG (VS D) Λ (gS D) v
def FrameCongC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (ρ : (Y.cs u).Cl) (ρ' : (Y.cs u').Cl) (γ : X.B.I.GA) (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V),
    RatLink X γ σ → kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) γ ∈ X.K2 →
    ∃ ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E),
      (∀ a b, b < a → ξ a b = 0) ∧ (∀ a, ξ a a = 1) ∧
      ∀ b, InAt X.B.I X.B.g X.B.g (X.B.I.fmat (aC (Y.cs u) ρ)⁻¹ *ᵥ
        incl X.B.I (X.crd (σ (frame (lf D (X.Fu u')) b) - frameAct (frame (lf D (X.Fu u))) ξ b)))
section Tr2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  {γ : S.V ≃ₗ[E] S.V} {T' : E} {x F₂ : LFlag S r T'}
end Tr2
section Main
variable {D : D7}
end Main
end TermCarSec
end Formalism.L2.SG.Pf.RegroupPf


