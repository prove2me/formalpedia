-- Prove2me | solution 1 for GlobalTheory.LamTie.exists_th_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:00:23.104393+00:00
-- url     : https://prove2.me/submissions/fb4a509d-545e-49e1-97c4-bab167a87cb3

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_1e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCMValueHeckeCharacterAuxiliarySetOfEmpty
import Definitions.hex_60.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricCharacterIsCMHostValueDatumStatement
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_e1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LambdaDataAtSide
import Theorems.hex_f4.hex_54.Thm_GlobalTheory_ToricDenom_placesBelow_splitCoprimeConductor_of_admissible
import Theorems.hex_f1.hex_af.Thm_GlobalTheory_ToricDistribution_host_unramFin
import Theorems.hex_7a.hex_a7.Thm_GlobalTheory_ToricRational_exists_classTerms
import Theorems.hex_d2.hex_86.Thm_GlobalTheory_ToricRational_exists_isRecMap
import Theorems.hex_dc.hex_d7.Thm_GlobalTheory_ToricRational_exists_toricSum_ne_zero
import Theorems.hex_7c.hex_a9.Thm_GlobalTheory_ToricRational_partialSum_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie GlobalTheory.ToricRational GlobalTheory.ToricDistribution
open GlobalTheory GlobalTheory.LamTie
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
theorem solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) (hG : RatioConj) (hL : ToricSumFormula) {i : X.Tw} {ι : ℂ →+* Kbar X i}
    (hE : ∀ (σ : D.host.E →+* ℂ) (x : D.host.E), ι (σ x) ∈ (algebraMap (FractionRing (X.O i)) (Kbar X i)).range)
    {lam : X.abelian₂ i} {I : Type} [Fintype I] {φ : I → D.host.E →+* ℂ} {s : ℕ} {κ : I → ℕ} {𝔣 : Ideal (OF D.host.E)} {χ : HChar D.host.E}
    (hD : IsHostDatum D.host φ s κ 𝔣 χ) (h𝔣 : ∀ P, (below P).asIdeal ∣ 𝔣 → P ∈ X.S0 i)
    (hX : ∀ P, P ∉ X.S0 i → algebraMap (X.O i) (Kbar X i) (X.Xv i lam P) * ι (χ.val P : ℂ) = 1) :
    ∃ t : ∀ Q, X.RCG i Q → FractionRing (X.O i), ∀ th : ∀ i Q, X.abelian₂ i → X.RCG i Q → FractionRing (X.O i),
      (∀ Q, th i Q lam = t Q) → IsThOf (setTh X th) i ι lam φ s κ 𝔣 χ := by
  obtain ⟨T₀, hT₀, h0⟩ := exists_toricSum_ne_zero hL host_unramFin hD
  have := X.O_complete i
  have key : ∀ Q, ∃ t : X.RCG i Q → FractionRing (X.O i), BlochKatoReduction.Gen.QOk X i Q → Finite (PicO (condQ 𝔣 (belowSet Q))) ∧
      ∃ (π : PicO (condQ 𝔣 (belowSet Q)) →* X.RCG i Q) (T : PicO (condQ 𝔣 (belowSet Q)) → ℂ),
        IsRecMap X i Q π ∧ (∀ q, IsClassTerm φ s κ (condQ 𝔣 (belowSet Q)) χ q.out (T q)) ∧
        ∀ δ, algebraMap (FractionRing (X.O i)) (Kbar X i) (t δ) = (ι T₀)⁻¹ * ι (∑ᶠ q ∈ {q | π q⁻¹ = δ}, T q) := fun Q => by
    by_cases hQ : BlochKatoReduction.Gen.QOk X i Q
    · obtain ⟨hfin, T, hT⟩ := exists_classTerms hL host_unramFin hD (placesBelow_splitCoprimeConductor_of_admissible hQ h𝔣).1
      obtain ⟨π, hπ, hπl⟩ := exists_isRecMap hA hQ 𝔣
      choose t ht using partialSum_mem hA hG host_unramFin hD (X.resO_ac i) (X.lPrime i).out.ne_zero (X.O_l i) ι hE (X.S0 i)
        (fun P hP => ⟨(algebraMap (X.O i) _ (X.Xv i lam P))⁻¹, by
          rw [map_inv₀, ← IsScalarTower.algebraMap_apply]
          exact (eq_inv_of_mul_eq_one_right (hX P hP)).symm⟩) hT₀ h0 (placesBelow_splitCoprimeConductor_of_admissible hQ h𝔣).1 hT π hπl
      exact ⟨t, fun _ => ⟨hfin, π, T, hπ, hT, ht⟩⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose t ht using key
  refine ⟨t, fun th e => ⟨(ι T₀)⁻¹, inv_ne_zero ((map_ne_zero ι).2 h0), fun Q hQ => ?_⟩⟩
  obtain ⟨h1, π, T, h2, h3, h4⟩ := ht Q hQ
  exact ⟨h1, π, T, h2, h3, fun δ => (congrArg _ (congrFun (e Q) δ)).trans (h4 δ)⟩
