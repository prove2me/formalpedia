-- Prove2me | Definitions.hex_e9.hex_ef.Def_HodgeComputerFormal_CechDeRham_SupportAPI
-- name    : HodgeComputerFormal_CechDeRham_SupportAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:25:09.910734+00:00
-- url     : https://prove2.me/theorems/e9ef257f-6c53-5f44-9167-4605a402adfb
-- title:
--   HodgeComputer definitions: CechDeRham SupportAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_SupportAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_26.hex_59.Def_HodgeComputerFormal_CechDeRham_SupportExcisionAPI
import Theorems.hex_8a.hex_e5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_vanish

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [CommRing K]

theorem H_dR_support_mayer_vietoris_vanish {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W V₁ V₂ : X.Opens} (hcov : W ⊔ V₁ ⊔ V₂ = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hV₁ : Nonempty (FinAffineCover V₁.toScheme)) (hV₂ : Nonempty (FinAffineCover V₂.toScheme))
    (n : ℤ)
    (h1 : ∀ hWV₁ : Nonempty (FinAffineCover (W ⊓ V₁).toScheme),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ V₁ ≤ V₁))
        (sX := V₁.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₁ hWV₁ n))
    (h2 : ∀ hWV₂ : Nonempty (FinAffineCover (W ⊓ V₂).toScheme),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ V₂ ≤ V₂))
        (sX := V₂.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₂ hWV₂ n))
    (h12 : ∀ (hV₁₂ : Nonempty (FinAffineCover (V₁ ⊓ V₂).toScheme))
        (hWV₁₂ : Nonempty (FinAffineCover (W ⊓ (V₁ ⊓ V₂)).toScheme)),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ (V₁ ⊓ V₂) ≤ V₁ ⊓ V₂))
        (sX := (V₁ ⊓ V₂).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₁₂ hWV₁₂ (n - 1))) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_vanish.H_dR_support_mayer_vietoris_vanish sX hcov hX hW hV₁ hV₂ n h1 h2 h12

theorem H_dR_support_vanish_of_cover {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hV : ∀ i, Nonempty (FinAffineCover (V i).toScheme)) (N : ℤ)
    (hloc : ∀ (s : Finset (Fin m)), s.Nonempty →
      let O := s.inf V
      ∀ (hO : Nonempty (FinAffineCover O.toScheme))
        (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
          (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_vanish.H_dR_support_vanish_of_cover sX V hcov hX hW hV N hloc n hn

theorem H_dR_support_vanish_of_affine_cover {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (N : ℤ)
    (hloc : ∀ (O : X.Opens) (hOaff : IsAffineOpen O) (_ : ∃ i, O ≤ V i)
        (hO : Nonempty (FinAffineCover O.toScheme))
        (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
          (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_vanish.H_dR_support_vanish_of_affine_cover sX V hVaff hcov hX hW N hloc n hn

end HodgeComputer.CechDeRham


