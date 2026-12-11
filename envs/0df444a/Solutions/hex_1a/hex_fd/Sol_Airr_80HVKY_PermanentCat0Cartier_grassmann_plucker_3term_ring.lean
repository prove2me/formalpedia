-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.grassmann_plucker_3term_ring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:14:37.935971+00:00
-- url     : https://prove2.me/submissions/7ec75a84-5d97-451a-ba59-5b4ac01deb94

import Mathlib
import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : Airr_80HVKY.PermanentCat0Cartier.CommRing R) {n : Nat}
    (M : Fin 2 → Fin n → R) (i j k l : Fin n) :
    let minor := fun u v => K.sub (K.mul (M 0 u) (M 1 v)) (K.mul (M 0 v) (M 1 u))
    K.add (K.sub (K.mul (minor i j) (minor k l)) (K.mul (minor i k) (minor j l)))
          (K.mul (minor i l) (minor j k)) = K.zero := by
  intro minor
  letI : Add R := ⟨K.add⟩
  letI : Zero R := ⟨K.zero⟩
  letI : Neg R := ⟨K.neg⟩
  letI : Mul R := ⟨K.mul⟩
  letI : One R := ⟨K.one⟩
  letI : _root_.CommRing R :=
    _root_.CommRing.ofMinimalAxioms
      K.add_assoc K.zero_add (fun a => by
        show K.add (K.neg a) a = K.zero
        rw [K.add_comm]; exact K.add_neg a)
      K.mul_assoc K.mul_comm K.one_mul K.mul_add
  have hs : ∀ a b : R, K.sub a b = a - b := fun a b => rfl
  have hm : ∀ a b : R, K.mul a b = a * b := fun a b => rfl
  have ha : ∀ a b : R, K.add a b = a + b := fun a b => rfl
  have hz : K.zero = (0 : R) := rfl
  simp only [minor, hs, hm, ha, hz]
  ring
