-- Prove2me | Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:27:42.858904+00:00
-- url     : https://prove2.me/theorems/dc72eec1-a386-55ef-b4a3-e8377824dc5b
-- title:
--   PHodge Flag Minor Trdeg
-- statement:
--   Definitions and structural lemmas for PHodge Flag Minor Trdeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagMinorTrdeg.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace HodgeFlagMinorTrdeg
section Blocks
variable {R : Type} [CommRing R]
def topLeft {n j : ℕ} (h : j ≤ n) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin j) (Fin j) R :=
  M.submatrix (Fin.castLE h) (Fin.castLE h)
def botRight {n j : ℕ} (h : j ≤ n) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n - j)) (Fin (n - j)) R :=
  M.submatrix (fun r => ⟨j + r, by have := r.2; omega⟩) (fun r => ⟨j + r, by have := r.2; omega⟩)
end Blocks
section Generic
variable (F : Type) [Field F] (Ψ : Type)
theorem renFr_inj {α β : Type} (e : α → β) (he : Function.Injective e) :
    Function.Injective ((IsScalarTower.toAlgHom F (MvPolynomial β F) (FractionRing (MvPolynomial β F))).comp
      (rename e)) := fun _ _ h =>
  rename_injective _ he (IsFractionRing.injective (MvPolynomial β F) (FractionRing (MvPolynomial β F)) h)
def renFr {α β : Type} (e : α → β) (he : Function.Injective e) :
    FractionRing (MvPolynomial α F) →ₐ[F] FractionRing (MvPolynomial β F) :=
  IsFractionRing.liftAlgHom (renFr_inj F e he)
variable {n j : ℕ} (h : j ≤ n)
def eA : Ψ × Fin j × Fin j → Ψ × Fin n × Fin n := fun p => (p.1, Fin.castLE h p.2.1, Fin.castLE h p.2.2)
def eD : Ψ × Fin (n - j) × Fin (n - j) → Ψ × Fin n × Fin n :=
  fun p => (p.1, ⟨j + p.2.1, by have := p.2.1.2; omega⟩, ⟨j + p.2.2, by have := p.2.2.2; omega⟩)
theorem eA_inj : Function.Injective (eA Ψ h) := by
  rintro ⟨τ, a, b⟩ ⟨τ', a', b'⟩ e
  simp only [eA, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at e
  obtain ⟨h0, h1, h2⟩ := e
  subst h0
  rw [Fin.ext h1, Fin.ext h2]
theorem eD_inj : Function.Injective (eD Ψ h) := by
  rintro ⟨τ, a, b⟩ ⟨τ', a', b'⟩ e
  simp only [eD, Prod.mk.injEq, Fin.ext_iff] at e
  obtain ⟨h0, h1, h2⟩ := e
  subst h0
  rw [Fin.ext (by omega : (a : ℕ) = a'), Fin.ext (by omega : (b : ℕ) = b')]
def φA : GenFrac F Ψ j →ₐ[F] GenFrac F Ψ n := renFr F (eA Ψ h) (eA_inj Ψ h)
def φD : GenFrac F Ψ (n - j) →ₐ[F] GenFrac F Ψ n := renFr F (eD Ψ h) (eD_inj Ψ h)
end Generic
section Indep
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)
abbrev IdxLe (Ψ : Type) (n j : ℕ) : Type := FlagRatioTrdeg.PivotIdxLe Ψ j ⊕ FlagRatioTrdeg.PivotIdxLe Ψ (n - j)
def wpol : IdxLe Ψ n j → MvPolynomial (Ψ × Fin n × Fin n) F :=
  Sum.elim (fun q => rename (eA Ψ h) (pivotMinor (FlagRatioTrdeg.genMatPol F Ψ j q.1) q.2.1 q.2.2.1))
    (fun q => rename (eD Ψ h) (pivotMinor (FlagRatioTrdeg.genMatPol F Ψ (n - j) q.1) q.2.1 q.2.2.1))
def sp (v : Ψ × Fin n × Fin n) : GenFrac F Ψ n :=
  if hv : (v.2.1 : ℕ) < j ∧ (v.2.2 : ℕ) < j then
    φA F Ψ h (FlagRatioTrdeg.specAll F Ψ j (v.1, ⟨v.2.1, hv.1⟩, ⟨v.2.2, hv.2⟩))
  else if hv' : j ≤ (v.2.1 : ℕ) ∧ j ≤ (v.2.2 : ℕ) then
    φD F Ψ h (FlagRatioTrdeg.specAll F Ψ (n - j)
      (v.1, ⟨v.2.1 - j, by have := v.2.1.2; omega⟩, ⟨v.2.2 - j, by have := v.2.2.2; omega⟩))
  else 0
def idx : IdxLe Ψ n j → Ψ × Fin n × Fin n :=
  Sum.elim (fun q => eA Ψ h (q.1, Fin.castLE (Nat.sub_le j 1) q.2.1, q.2.2.1))
    (fun q => eD Ψ h (q.1, Fin.castLE (Nat.sub_le (n - j) 1) q.2.1, q.2.2.1))
def w : IdxLe Ψ n j → GenFrac F Ψ n :=
  Sum.elim (fun q => φA F Ψ h (pivotMinor (genMatFr F Ψ j q.1) q.2.1 q.2.2.1))
    (fun q => φD F Ψ h (pivotMinor (genMatFr F Ψ (n - j) q.1) q.2.1 q.2.2.1))
def z : PivotIdx Ψ j ⊕ PivotIdx Ψ (n - j) → GenFrac F Ψ n :=
  Sum.elim (fun q => φA F Ψ h (pivotRatio F Ψ j q)) (fun q => φD F Ψ h (pivotRatio F Ψ (n - j) q))
def diagIdx (m : ℕ) (q : FlagRatioTrdeg.PivotIdxLe Ψ m) : FlagRatioTrdeg.PivotIdxLe Ψ m :=
  (q.1, ⟨q.2.1, ⟨Fin.castLE (Nat.sub_le m 1) q.2.1, by simp⟩⟩)
def inclIdx (m : ℕ) (q : PivotIdx Ψ m) : FlagRatioTrdeg.PivotIdxLe Ψ m := (q.1, ⟨q.2.1, ⟨q.2.2.1, q.2.2.2.le⟩⟩)
end Indep
end HodgeFlagMinorTrdeg
end GroundTheory.Heights₂.Heights.LowerBoundFree


