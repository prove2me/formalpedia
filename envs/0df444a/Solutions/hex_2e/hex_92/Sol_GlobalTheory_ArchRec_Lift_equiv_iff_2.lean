-- Prove2me | solution 2 for GlobalTheory.ArchRec.Lift.equiv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:46:16.214319+00:00
-- url     : https://prove2.me/submissions/59ed89cf-fb2d-4dc6-8d38-1c3a6e608c14

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlace
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.Lift
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {τ : D.what₂.Tau} {p q : ℕ} {T : GrpData p q}
  {R : DSRep T} {l : Ix p q → ℚ} {c : ℚ} {b : Bool} {e : Ix p q ≃ Fin V.rank} {u : kfin M τ → R.HK.V}
variable {ι σ Z : Type} {A : Mn V.rank → (Z → ℂ) → (Z → ℂ)} {pt : MvPolynomial ι ℂ → (Z → ℂ)}
  (κ : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ) {a : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
  {U : Type} [AddCommGroup U] [Module ℂ U]
variable {κ}
namespace GlobalTheory.ArchRec.Lift
theorem _root_.solution (h : KTie R M τ l c b true e u) {r s n : ℕ} {A' : Mn n → (Z → ℂ) → (Z → ℂ)} {φ : Mat r s → Mn n}
    {c' : ℚ} {a' : Mat r s →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)} (hs : Side A' pt κ φ c' a') {L : Set (Mn n)}
    (hL : φ '' upq r s = L) {U' : Type} (Rel : Mn n → U' → U' → Prop) (w : U' → U) (β : Mat r s → Module.End ℂ U)
    (hR : ∀ Y ∈ upq r s, ∀ x y, Rel (φ Y) x y ↔ w y = β Y (w x) + ((c' : ℂ) * Y.trace) • w x)
    {f : MvPolynomial ι ℂ → kfin M τ → U'} {B : MvPolynomial σ ℂ →ₗ[ℂ] R.HK.V →ₛₗ[starRingEnd ℂ] U}
    (hB : ∀ P v, B (κ P) (u v) = w (f P v)) :
    (∀ Y ∈ L, ∀ P P', PolDer A' pt Y P P' → ∀ v, Rel Y (f P v) (f P' v)) ↔
      ∀ Y ∈ upq r s, ∀ P v, B (a' Y P) v = β Y (B P v) := by
  constructor
  · intro hi Y hY P v
    obtain ⟨P, rfl⟩ := κ.surjective P
    obtain ⟨v, rfl⟩ := h.bij.2 v
    obtain ⟨P', hP'⟩ := κ.surjective (a' Y (κ P) + ((c' : ℂ) * Y.trace) • κ P)
    have := (hR Y hY _ _).1 (hi _ (hL ▸ Set.mem_image_of_mem _ hY) P P' ((hs.der Y hY P P').2 hP') v)
    rw [← hB, ← hB, hP', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at this
    exact add_right_cancel this
  · intro hi X hX P P' hP v
    rw [← hL] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    rw [hR Y hY, ← hB, ← hB, (hs.der Y hY P P').1 hP, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hi Y hY]
end GlobalTheory.ArchRec.Lift
