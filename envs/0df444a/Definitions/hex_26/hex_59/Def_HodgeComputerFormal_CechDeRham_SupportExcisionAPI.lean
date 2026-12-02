-- Prove2me | Definitions.hex_26.hex_59.Def_HodgeComputerFormal_CechDeRham_SupportExcisionAPI
-- name    : HodgeComputerFormal_CechDeRham_SupportExcisionAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:23:39.328424+00:00
-- url     : https://prove2.me/theorems/26593d04-58a6-5b09-bdf0-e0a041ff89a3
-- title:
--   HodgeComputer definitions: CechDeRham SupportExcisionAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_SupportExcisionAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_92.hex_33.Def_HodgeComputerFormal_CechDeRham_SupportExcision
import Theorems.hex_51.hex_71.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_excision_qi

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [CommRing K]

theorem ExcisionCoverQuad.isQuasiIso_of_sup_eq_top {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_qi sX hUV Q

def H_dR_support_excision {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (n : ℤ) :
    H_dR_support (j := U.ι) (sX := sX) rfl hX hU n ≃ₗ[K]
      H_dR_support (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov n :=
  let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
  let hq := ExcisionCoverQuad.isQuasiIso_of_sup_eq_top sX hUV Q
  (H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n).symm.trans
    ((hq.equiv n).trans
      (H_dR_support_equiv (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov Q.CovV Q.CovUV Q.ρV Q.hρV n))

/-- Bundled supported Mayer–Vietoris and local-to-global vanishing theorems. -/
structure SupportVanishBundle : Prop where
  H_dR_support_mayer_vietoris_vanish :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      (sX : X ⟶ Spec (CommRingCat.of K)) {W V₁ V₂ : X.Opens} (hcov : W ⊔ V₁ ⊔ V₂ = ⊤)
      (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
      (hV₁ : Nonempty (FinAffineCover V₁.toScheme)) (hV₂ : Nonempty (FinAffineCover V₂.toScheme))
      (n : ℤ),
      (∀ hWV₁ : Nonempty (FinAffineCover (W ⊓ V₁).toScheme),
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ V₁ ≤ V₁))
          (sX := V₁.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₁ hWV₁ n)) →
      (∀ hWV₂ : Nonempty (FinAffineCover (W ⊓ V₂).toScheme),
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ V₂ ≤ V₂))
          (sX := V₂.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₂ hWV₂ n)) →
      (∀ (hV₁₂ : Nonempty (FinAffineCover (V₁ ⊓ V₂).toScheme))
          (hWV₁₂ : Nonempty (FinAffineCover (W ⊓ (V₁ ⊓ V₂)).toScheme)),
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ (V₁ ⊓ V₂) ≤ V₁ ⊓ V₂))
          (sX := (V₁ ⊓ V₂).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₁₂ hWV₁₂ (n - 1))) →
      Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n)
  H_dR_support_vanish_of_cover :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
      (hcov : W ⊔ ⨆ i, V i = ⊤)
      (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
      (hV : ∀ i, Nonempty (FinAffineCover (V i).toScheme)) (N : ℤ),
      (∀ (s : Finset (Fin m)), s.Nonempty →
        let O := s.inf V
        ∀ (hO : Nonempty (FinAffineCover O.toScheme))
          (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
            (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n)) →
      ∀ (n : ℤ), n < N → Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n)
  H_dR_support_vanish_of_affine_cover :
    ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
      (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
      (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤)
      (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (N : ℤ),
      (∀ (O : X.Opens) (hOaff : IsAffineOpen O) (_ : ∃ i, O ≤ V i)
          (hO : Nonempty (FinAffineCover O.toScheme))
          (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
            (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n)) →
      ∀ (n : ℤ), n < N → Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n)

end HodgeComputer.CechDeRham


