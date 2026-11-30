-- Prove2me | Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:41:59.383154+00:00
-- url     : https://prove2.me/theorems/f4d1e39e-d7d2-5286-8e5c-b9690413d60b
-- title:
--   Inst Preorder
-- statement:
--   Definitions and structural lemmas for Inst Preorder, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InstPreorder.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace GlobalTheory.Henselisation
variable (R : Type) [CommRing R] [IsLocalRing R]
structure EtNbhd where

  n : ℕ

  I : Ideal (MvPolynomial (Fin n) R)

  etale : Algebra.Etale R (MvPolynomial (Fin n) R ⧸ I)

  pt : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] ResidueField R
namespace EtNbhd
variable {R}
abbrev A (i : EtNbhd R) : Type := MvPolynomial (Fin i.n) R ⧸ i.I
instance (i : EtNbhd R) : Algebra.Etale R i.A := i.etale
def q (i : EtNbhd R) : Ideal i.A := RingHom.ker i.pt
instance (i : EtNbhd R) : i.q.IsPrime := RingHom.ker_isPrime _
abbrev B (i : EtNbhd R) : Type := Localization.AtPrime i.q
instance : Preorder (EtNbhd R) where
  le i j := ∃ f : i.A →ₐ[R] j.A, j.pt.comp f = i.pt
  le_refl i := ⟨AlgHom.id R i.A, AlgHom.comp_id _⟩
  le_trans i j k := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨g.comp f, by rw [← AlgHom.comp_assoc, hg, hf]⟩
theorem q_eq_comap {i j : EtNbhd R} (f : i.A →ₐ[R] j.A) (hf : j.pt.comp f = i.pt) :
    i.q = j.q.comap (f : i.A →+* j.A) := by
  ext a
  simp only [q, RingHom.mem_ker, Ideal.mem_comap]
  rw [← hf]
  rfl
noncomputable def trans {i j : EtNbhd R} (h : i ≤ j) : i.B →+* j.B :=
  Localization.localRingHom i.q j.q (h.choose : i.A →+* j.A) (q_eq_comap _ h.choose_spec)
noncomputable def base : EtNbhd R where
  n := 0
  I := RingHom.ker (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toAlgHom
  etale := Algebra.Etale.of_equiv (Ideal.quotientKerAlgEquivOfSurjective
    (f := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toAlgHom)
    (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).surjective).symm
  pt := (IsScalarTower.toAlgHom R R (ResidueField R)).comp
    (Ideal.quotientKerAlgEquivOfSurjective (f := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toAlgHom)
      (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).surjective).toAlgHom
instance : Nonempty (EtNbhd R) := ⟨base⟩
end EtNbhd
def Hens : Type :=
  Ring.DirectLimit (fun i : EtNbhd R => i.B) (fun _ _ h => ⇑(EtNbhd.trans h))
noncomputable instance : CommRing (Hens R) :=
  inferInstanceAs (CommRing (Ring.DirectLimit (fun i : EtNbhd R => i.B) (fun _ _ h => ⇑(EtNbhd.trans h))))
variable {R}
noncomputable def Hens.of (i : EtNbhd R) : i.B →+* Hens R :=
  Ring.DirectLimit.of (fun i : EtNbhd R => i.B) (fun _ _ h => ⇑(EtNbhd.trans h)) i
variable (R) in

noncomputable instance : Algebra R (Hens R) :=
  ((Hens.of (EtNbhd.base (R := R))).comp (algebraMap R (EtNbhd.base (R := R)).B)).toAlgebra
end GlobalTheory.Henselisation
end


