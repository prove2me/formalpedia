-- Prove2me | solution 1 for GlobalTheory.StrictHensUnion.isStrictHenselisation_of_directed_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:37.290706+00:00
-- url     : https://prove2.me/submissions/7daf330a-d754-4f05-acd2-c6404672b593

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Theorems.hex_1a.hex_78.Thm_GlobalTheory_StrictHensUnion_indEtale_of_directed_union
import Theorems.hex_a3.hex_a6.Thm_GlobalTheory_StrictHensUnion_indEtale_localization_of_etale
import Theorems.hex_d6.hex_73.Thm_GlobalTheory_StrictHensUnion_indEtale_over_localization
import Theorems.hex_ff.hex_c9.Thm_GlobalTheory_StrictHensUnion_indEtale_of_algEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.StrictHensUnion
namespace GlobalTheory.StrictHensUnion
theorem _root_.solution : ∀ (T O : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [CommRing O] [Algebra T O]
    [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O] [HenselianLocalRing O]
    [IsSepClosed (IsLocalRing.ResidueField O)],
    (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (Si : ι → Subalgebra (Polynomial T) O), Monotone Si ∧ (∀ s : O, ∃ i, s ∈ Si i) ∧
      ∀ i, ∃ (A : Type) (_ : CommRing A) (_ : Algebra (Polynomial T) A) (_ : Algebra.Etale (Polynomial T) A)
        (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[(Polynomial T)] Si i)) →
    ∃ (P : Ideal (Polynomial T)) (_ : P.IsPrime) (φ : Localization.AtPrime P →+* O),
      φ.comp (algebraMap (Polynomial T) _) = algebraMap (Polynomial T) O ∧
      GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsStrictHenselisation φ := by
  intro T O _ _ _ _ _ _ _ _ _ hS
  obtain ⟨ι, _, _, _, Si, hmono, hcov, hA⟩ := hS
  set P : Ideal (Polynomial T) := (maximalIdeal O).comap (algebraMap (Polynomial T) O) with hP
  haveI hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hu : ∀ y : P.primeCompl, IsUnit (algebraMap (Polynomial T) O y) := by
    intro y
    have := y.2
    by_contra hy
    exact this ((IsLocalRing.mem_maximalIdeal _).2 hy)
  let φ : Localization.AtPrime P →+* O := IsLocalization.lift hu
  have hφ : φ.comp (algebraMap (Polynomial T) _) = algebraMap (Polynomial T) O :=
    IsLocalization.lift_comp hu
  refine ⟨P, hPp, φ, hφ, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨fun x hx => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    intro ha
    have h1 : algebraMap (Polynomial T) O a =
        algebraMap (Polynomial T) O s * φ (IsLocalization.mk' _ a s) :=
      (IsLocalization.lift_mk'_spec _ _ _ _).1 rfl
    have h2 : IsUnit (algebraMap (Polynomial T) O a) := by
      rw [h1]; exact (hu s).mul hx
    exact (IsLocalRing.mem_maximalIdeal _).1 ha h2
  · letI : Algebra (Localization.AtPrime P) O := φ.toAlgebra
    haveI : IsScalarTower (Polynomial T) (Localization.AtPrime P) O :=
      IsScalarTower.of_algebraMap_eq fun x => (congrArg (fun f => f x) hφ).symm
    have hR : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap (Polynomial T) O) := by
      refine indEtale_of_directed_union (Polynomial T) O ι Si hmono hcov fun i => ?_
      obtain ⟨A, _, _, _, q, _, ⟨e⟩⟩ := hA i
      exact indEtale_of_algEquiv e (indEtale_localization_of_etale (Polynomial T) A q.primeCompl)
    exact indEtale_over_localization (Polynomial T) (Localization.AtPrime P) O P.primeCompl hR
end GlobalTheory.StrictHensUnion
