-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.prd_nbhd_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:55.413114+00:00
-- url     : https://prove2.me/submissions/d0699ae8-1af4-4ea6-b726-89981b6c40a9

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
import Theorems.hex_f5.hex_cc.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_sub_C_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (I : Ideal A) (φ : A →+* B)
    (ψ : MvPolynomial (Fin d) (A ⧸ I) →+* B) (hφ : Nbhd φ I) (hψ : ψ.Etale)
    (hIB : I.map φ = Ideal.span (Set.range fun j => ψ (MvPolynomial.X j)))
    (hl : ∀ a : A, φ a - ψ (MvPolynomial.C (Ideal.Quotient.mk I a)) ∈ I.map φ) :
    Nbhd ψ (Ideal.span (Set.range MvPolynomial.X)) := by
  refine ⟨hψ, ?_⟩
  have hQ : (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (A ⧸ I)))).map ψ = I.map φ := by
    rw [Ideal.map_span, hIB, ← Set.range_comp]; rfl
  have key : ∀ a : A, ψ (MvPolynomial.C (Ideal.Quotient.mk I a)) - φ a ∈
      (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (A ⧸ I)))).map ψ := by
    intro a; rw [hQ, ← neg_sub]; exact (Ideal.neg_mem_iff _).2 (hl a)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (MvPolynomial.constantCoeff p)
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    have h1 := prd_sub_C_mem p
    have h2 : ψ p - ψ (MvPolynomial.C (MvPolynomial.constantCoeff p)) ∈
        (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (A ⧸ I)))).map ψ := by
      rw [← map_sub]; exact Ideal.mem_map_of_mem _ h1
    have h3 : φ a ∈ I.map φ := by
      rw [← hQ]
      have h5 := Ideal.sub_mem _ hx h2
      rw [sub_sub_cancel, ← ha] at h5
      have h6 := Ideal.sub_mem _ h5 (key a)
      rwa [sub_sub_cancel] at h6
    have h4 : Ideal.Quotient.mk I a = 0 := by
      apply hφ.2.1
      rw [map_zero, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]; exact h3
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [← ha, h4, map_zero, sub_zero] at h1
    exact h1
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := hφ.2.2 (Ideal.Quotient.mk (I.map φ) b)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hx
    refine ⟨Ideal.Quotient.mk _ (MvPolynomial.C (Ideal.Quotient.mk I a)), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    have hx' : φ a - b ∈ (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (A ⧸ I)))).map ψ := by
      rw [hQ]; exact hx
    have h7 := Ideal.add_mem _ (key a) hx'
    rwa [sub_add_sub_cancel] at h7
end LateralTheory.CohomologicalPurity.TubeCut
