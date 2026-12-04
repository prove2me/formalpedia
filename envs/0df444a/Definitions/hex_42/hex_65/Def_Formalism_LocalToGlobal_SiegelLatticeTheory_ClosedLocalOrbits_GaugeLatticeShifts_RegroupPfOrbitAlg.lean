-- Prove2me | Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:47:40.550548+00:00
-- url     : https://prove2.me/theorems/426561f2-2950-54a9-baac-b9ae7dc4e7ce
-- title:
--   Regroup Pf Orbit Alg
-- statement:
--   Definitions and structural lemmas for Regroup Pf Orbit Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfOrbitAlg.lean

import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
section OrbitAlgSec
def TermCarC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Hyps X Y u u' →
    ∀ (ρ : (Y.cs u).Cl) (ρ' : (Y.cs u').Cl) (γ : X.B.I.GA), γ ∈ GamCol (Y.cs u) (Y.cs u') ρ ρ' →
      ∃ p : GCar X u u' (X.Fu u) (X.Fu u') ((Y.cs u).lamOf ρ) ((Y.cs u').lamOf ρ'), p.1.1 = γ
def StabNC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Hyps X Y u u' →
    ∀ (ρ' : (Y.cs u').Cl) (s : X.B.I.GA) (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V), RatLink X s σ →
      σ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → s ∈ Srat X u' →
      (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * s.2 * (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u') ∈ X.K2 →
      σ ∈ NLam ((Y.cs u').lamOf ρ') (lf D (X.Fu u'))
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
def ptL (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) : X.B.I.GA :=
  if h : ∃ x : X.B.I.GA, RatLink X x n then h.choose else 1
variable (Y : Full X) (u : D.what₂.Word)
def NOgrp (ρ : (Y.cs u).Cl) : Subgroup X.B.I.Ginf where
  carrier := NOcol (X.Fu u) (Y.cs u) ρ
  one_mem' := ⟨1, 1, ratLink_one X, rfl, Formalism.L2.SG.Pf.nlam_one _ _⟩
  mul_mem' := by
    rintro a b ⟨x, m, hx, rfl, hm⟩ ⟨y, n, hy, rfl, hn⟩
    exact ⟨x * y, m * n, Formalism.L2.SG.TermOp.Vanish.ratLink_mul X hx hy, rfl, Formalism.L2.SG.Pf.nlam_mul hm hn⟩
  inv_mem' := by
    rintro a ⟨x, m, hx, rfl, hm⟩
    exact ⟨x⁻¹, m⁻¹, Formalism.L2.SG.TermOp.Vanish.ratLink_inv X hx, rfl, Formalism.L2.SG.Pf.nlam_inv hm⟩
def liftN (ρ : (Y.cs u).Cl) (y : X.B.I.Ginf) : X.B.I.GA :=
  if h : y ∈ NOcol (X.Fu u) (Y.cs u) ρ then h.choose else 1
end OrbitAlgSec
end Formalism.L2.SG.Pf.RegroupPf


