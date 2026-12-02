-- Prove2me | Definitions.hex_ac.hex_a4.Def_HodgeComputerFormal_CechDeRham_PermRegularAPI
-- name    : HodgeComputerFormal_CechDeRham_PermRegularAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:07:56.593778+00:00
-- url     : https://prove2.me/theorems/aca407c2-415c-59a2-a27b-0453cdd261ec
-- title:
--   HodgeComputer definitions: CechDeRham PermRegularAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PermRegularAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PermRegular.lean

import Definitions.hex_43.hex_14.Def_HodgeComputerFormal_CechDeRham_PermRegular_Core
import Theorems.hex_c7.hex_2d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_permRegular_basics
import Theorems.hex_b1.hex_0b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_permRegular_acyclic

set_option autoImplicit false

noncomputable section

namespace HodgeComputer.CechDeRham

universe u v

lemma IsPermRegular.pow_mul_mem_powIdeal {A : Type u} [CommRing A] {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) (S : Finset (Fin c)) (i : Fin c) (hi : i ∉ S)
    (n : Fin c → ℕ) (k : ℕ) (x : A) (hx : t i ^ k * x ∈ powIdeal t S n) :
    x ∈ powIdeal t S n :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_basics.pow_mul_mem_powIdeal hreg S i hi n k x hx

lemma IsPermRegular.localization_away {A : Type u} [CommRing A] {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) (x : A) (B : Type u) [CommRing B] [Algebra A B]
    [IsLocalization.Away x B] :
    IsPermRegular B (algebraMap A B ∘ t) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_basics.localization_away hreg x B

lemma IsPermRegular.comp_emb {A : Type u} [CommRing A] {c d : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) (f : Fin d ↪ Fin c) :
    IsPermRegular A (t ∘ f) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_basics.comp_emb hreg f

theorem mkMod_eq_zero_iff {A : Type u} [CommRing A] {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) (a : A) (α : Fin c → ℕ) :
    mkMod t a α = 0 ↔ a ∈ powIdeal t Finset.univ (fun i => α i + 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_basics.mkMod_eq_zero_iff hreg a α

theorem localDeRhamComplex_H_subsingleton {K : Type u} [Field K] [CharZero K]
    {A : Type u} [CommRing A] [Algebra K A]
    {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (p : ℕ) (hp : p < c) :
    Subsingleton ((localDeRhamComplex K A t).H (Int.ofNat p)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_acyclic hreg b hb p hp

end HodgeComputer.CechDeRham


