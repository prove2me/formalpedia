-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.mem_per_famExpOfConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:40.938798+00:00
-- url     : https://prove2.me/submissions/3cb72510-98c8-499c-94eb-7ae0e16866ca

import Mathlib
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_62.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExponentialConjugate
import Theorems.hex_40.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ConjExp_conjFwd_conjBack
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ConjExp
open Filter Topology GlobalTheory.CompanionTheory.Ar.Flat.Conj
local notation "κ" => spMap (starRingEnd ℂ)
local notation "δ" => spMap (dualMap (starRingEnd ℂ))
variable {R : Type} [CommRing R] {n : ℕ}
variable {G : Over (Sp R)} [GrpObj G] {g : ℕ} {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {ρ : ℝ}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)}
variable (e' : Flat.FamExp G M (Metric.ball 0 ρ) (conjPts ψ))
namespace GlobalTheory.CompanionTheory.Ar.Flat.ConjExp
theorem _root_.solution (b : Fin n → ℂ) (p : Fin g → ℂ) :
    p ∈ (famExpOfConj e').per b ↔ star p ∈ e'.per (star b) := by
  have hone : ∀ {A A' : Over (Sp R)} (c : A ⟶ A'), c ≫ (1 : A' ⟶ G) = 1 := fun c => by
    rw [Hom.one_def, Hom.one_def, ← Category.assoc, toUnit_unique (c ≫ toUnit _) (toUnit _)]
  constructor
  · intro h
    have h1 : conjBack ψ b ≫ e'.ex (star b) (star p) = 1 := h
    show e'.ex (star b) (star p) = 1
    have h2 := congrArg (fun y => conjFwd ψ b ≫ y) h1
    simp only [hone, ← Category.assoc, conjFwd_conjBack, Category.id_comp] at h2
    exact h2
  · intro h
    have h1 : e'.ex (star b) (star p) = 1 := h
    show conjBack ψ b ≫ e'.ex (star b) (star p) = 1
    rw [h1, hone]
end GlobalTheory.CompanionTheory.Ar.Flat.ConjExp
