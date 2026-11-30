-- Prove2me | solution 1 for NUS.MinimalNUS.quotient_collision_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:47:06.523146+00:00
-- url     : https://prove2.me/submissions/cc155ca6-21ea-4158-be9b-3d174ecc0cff

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_92.hex_20.Thm_NUS_MinimalNUS_finrank_colLat
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
namespace MinimalNUS
theorem _root_.solution {p n K : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) (Q : Submodule ℤ (Fin n → ℤ)) (hQ : Q ≤ S.colLat P)
    (hQr : Module.finrank ℤ Q = n - K)
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q)) :
    Module.finrank ℤ (Submodule.span ℤ
      (Set.range fun t => Submodule.Quotient.mk (S.rho P t) :
        Set ((Fin n → ℤ) ⧸ Q))) = K - 1 := by
  classical
  let f := Q.mkQ.domRestrict (S.colLat P)
  have hker : f.ker = Submodule.comap (S.colLat P).subtype Q := by
    simp [f, LinearMap.ker_domRestrict, Submodule.ker_mkQ]
  have hkerrank : Module.finrank ℤ f.ker = Module.finrank ℤ Q := by
    rw [hker]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hQ)
  have hrange : f.range = Submodule.span ℤ
      (Set.range fun t => Submodule.Quotient.mk (S.rho P t) :
        Set ((Fin n → ℤ) ⧸ Q)) := by
    rw [LinearMap.range_domRestrict, MinimalNUS.colLat, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨S.rho P t, ⟨t, rfl⟩, rfl⟩
  have hequiv := LinearEquiv.finrank_eq f.quotKerEquivRange
  rw [hrange] at hequiv
  have hsum := f.ker.finrank_quotient_add_finrank
  rw [hequiv, hkerrank, hQr, S.finrank_colLat P] at hsum
  have hambient := Q.finrank_quotient_add_finrank
  have hbfin : Module.finrank ℤ ((Fin n → ℤ) ⧸ Q) = K := by
    simpa using Module.finrank_eq_card_basis b
  have hamb : Module.finrank ℤ (Fin n → ℤ) = n := by
    simp
  have hsumQ : K + (n - K) = n := by
    calc
      K + (n - K) = Module.finrank ℤ ((Fin n → ℤ) ⧸ Q) +
          Module.finrank ℤ Q := by rw [hbfin, hQr]
      _ = Module.finrank ℤ (Fin n → ℤ) := hambient
      _ = n := hamb
  have hKn : K ≤ n := by omega
  have hn := S.two_le
  have hK1 : 1 ≤ K := by omega
  have hleft := hsum
  rw [Nat.add_comm] at hleft
  have hright : (n - K) + (K - 1) = n - 1 := by omega
  apply Nat.add_left_cancel (n := n - K)
  exact hleft.trans hright.symm
end MinimalNUS
end NUS
