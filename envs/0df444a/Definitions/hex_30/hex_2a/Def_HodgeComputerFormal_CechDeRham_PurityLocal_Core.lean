-- Prove2me | Definitions.hex_30.hex_2a.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Core
-- name    : HodgeComputerFormal_CechDeRham_PurityLocal_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:25:36.758646+00:00
-- url     : https://prove2.me/theorems/302abae7-051b-52df-a3a9-029bcb683620
-- title:
--   HodgeComputer definitions: CechDeRham PurityLocal Core
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PurityLocal_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityLocal.lean

import Definitions.hex_e9.hex_ef.Def_HodgeComputerFormal_CechDeRham_SupportAPI
import Definitions.hex_43.hex_14.Def_HodgeComputerFormal_CechDeRham_PermRegular_Core

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

section PurityLocalCore

variable {K : Type u} [CommRing K]

theorem KChainMap.isQuasiIso_of_bijective {A B : KComplex.{u, v} K}
    (φ : KChainMap A B) (hbij : ∀ n : ℤ, Function.Bijective (φ.f n)) :
    φ.IsQuasiIso := by
  intro n
  constructor
  · intro x₁ x₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set x0 := x₁ - x₂
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (A.boundariesInCycles n) x0
    rw [← hx] at hEq ⊢
    change Submodule.Quotient.mk _ = 0 at hEq
    rw [Submodule.Quotient.mk_eq_zero] at hEq
    obtain ⟨y₂, hy₂⟩ : φ.f n x.1 ∈ B.boundaries n := hEq
    obtain ⟨y₁, hy₁⟩ := (hbij (n - 1)).2 y₂
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨y₁, (hbij n).1 ?_⟩
    exact (φ.comm_dEq (sub_add_cancel n 1) y₁).symm.trans (by rw [hy₁, hy₂]; rfl)
  · intro zcls
    induction zcls using Submodule.Quotient.induction_on with | H z₂ =>
    obtain ⟨z₁, hz₁⟩ := (hbij n).2 z₂.1
    have hcyc : A.d n z₁ = 0 := (hbij (n + 1)).1 (by
      rw [← φ.comm_apply n z₁, hz₁, z₂.2, map_zero])
    refine ⟨A.mkH n z₁ hcyc, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext hz₁

lemma deRhamMap_algEquiv_apply_symm {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) (ω : deRhamModule K B p) :
    deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p ω) = ω := by
  rw [← deRhamMap_comp_apply, AlgEquiv.comp_symm, deRhamMap_id, LinearMap.id_apply]

lemma deRhamMap_algEquiv_symm_apply {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p ω) = ω := by
  rw [← deRhamMap_comp_apply, AlgEquiv.symm_comp, deRhamMap_id, LinearMap.id_apply]

end PurityLocalCore

/-- Bundled local and finite-chart algebraic de Rham purity vanishing theorems. -/
structure PurityLocalBundle : Prop where
  H_dR_support_vanish_of_permRegular_open :
    ∀ {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
      (sX : X ⟶ Spec (CommRingCat.of K)) {W V : X.Opens} (hV : IsAffineOpen V)
      {c : ℕ} (t : Fin c → Sec sX V), IsPermRegular (Sec sX V) t →
      ∀ {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
        (b : Module.Basis (Fin c ⊕ ι) (Sec sX V) (KaehlerDifferential K (Sec sX V))),
        (∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX V) (t i)) →
        (W ⊓ V = ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i))) →
        ∀ {O : X.Opens} (hOaff : IsAffineOpen O) (hOV : O ≤ V)
          (hO : Nonempty (FinAffineCover O.toScheme))
          (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme))
          (n : ℤ), n < 2 * (c : ℤ) →
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
            (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n)
  H_dR_support_vanish_of_permRegular_cover :
    ∀ {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
      (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m c : ℕ} (V : Fin m → X.Opens),
      (∀ i, IsAffineOpen (V i)) → (W ⊔ ⨆ i, V i = ⊤) →
      ∀ (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)),
        (∀ i : Fin m, ∃ (t : Fin c → Sec sX (V i)),
          IsPermRegular (Sec sX (V i)) t ∧
          (W ⊓ V i = ⨆ j : Fin c, X.basicOpen (secToΓ sX (V i) (t j))) ∧
          ∃ (r : ℕ) (b : Module.Basis (Fin c ⊕ Fin r) (Sec sX (V i)) (KaehlerDifferential K (Sec sX (V i)))),
            ∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K (Sec sX (V i)) (t j)) →
        ∀ (n : ℤ), n < 2 * (c : ℤ) →
          Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n)

end HodgeComputer.CechDeRham


