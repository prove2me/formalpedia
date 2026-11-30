-- Prove2me | Definitions.hex_b9.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsHWSmooth
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsHWSmooth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T14:28:15.872775+00:00
-- url     : https://prove2.me/theorems/b93c6193-0bba-5cee-9892-bc62e29b6d81
-- title:
--   Is HWSmooth
-- statement:
--   Definitions and structural lemmas for Is HWSmooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/IsHWSmooth.lean

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_7c.hex_01.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_LowerStepStatement
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
def dNode (k r : ℕ) : Fin (2 * r + k + 1) → ℝ :=
  fun a => if a.val < k then 0 else -((a.val + 1 - k : ℕ) : ℝ)
def dMat (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun a => ((d a : ℝ) : ℂ)
def stJ (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Jm ε * Xᴴ * Jm ε
def InLL (ε : Fin n → Bool) (d : Fin n → ℝ) (a b : Fin n) : Prop := ε a = ε b ∧ d a = d b
def InNP (ε : Fin n → Bool) (d : Fin n → ℝ) (a b : Fin n) : Prop :=
  (a < b ∧ ε a = ε b ∧ d a ≠ d b) ∨ (b < a ∧ ε a ≠ ε b)
def InNM (ε : Fin n → Bool) (d : Fin n → ℝ) (a b : Fin n) : Prop := InNP ε d b a
open Classical in

def partNM (ε : Fin n → Bool) (d : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => if InNM ε d a b then X a b else 0
def qForm (ε : Fin n → Bool) (d : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  -(trace (dMat d * (Y * partNM ε d Y - partNM ε d Y * Y)))
def l1 (X : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ a, ∑ b, ‖X a b‖
section Datum
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
def IsHWDatum (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (lam : Fin n → ℝ) (w : M) : Prop :=
  IsGlRep E ∧ IsInfUnitary ε E ∧ ‖w‖ = 1 ∧ IsKHWVec ε E (lowK ε lam) w ∧
    casimir E w = ((casVal lam : ℝ) : ℂ) • w
end Datum
section Smooth
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def IsHWSmooth (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (lam : Fin n → ℝ)
    (w : H) : Prop :=
  IsURepOn (UJset ε) σ ∧ ∃ hw : w ∈ smD ε σ, ‖w‖ = 1 ∧
    IsKHWVec ε (smE ε σ) (lowK ε lam) (⟨w, hw⟩ : smD ε σ) ∧
    casimir (smE ε σ) (⟨w, hw⟩ : smD ε σ) = ((casVal lam : ℝ) : ℂ) • (⟨w, hw⟩ : smD ε σ)
open Classical in

def phiW (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (w : H)
    (X : Matrix (Fin n) (Fin n) ℂ) : H :=
  if hw : w ∈ smD ε σ then ((actM (smE ε σ) X (⟨w, hw⟩ : smD ε σ) : smD ε σ) : H) else 0
end Smooth
def z0 (k r : ℕ) : Fin (2 * r + k + 1) → ℂ := Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.wI k r (Fin.last k))
def cBase (r : ℕ) (t : ℝ) : Fin r → ℂ := fun _ => -2 * Complex.I * (t : ℂ)
def WCols (k r : ℕ) (P : Mat k r) : Prop :=
  ∀ j : Fin k, P *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.wI k r j.castSucc) =
    Formalism.QuantumDeterminants.bvec (⟨j.val, by omega⟩ : Fin (2 * r + k + 1))
end ReciprocityTheory.ChartRestriction.DS.Lap.Base


