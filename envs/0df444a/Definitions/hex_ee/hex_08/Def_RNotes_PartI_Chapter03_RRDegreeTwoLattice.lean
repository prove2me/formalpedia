-- Prove2me | Definitions.hex_ee.hex_08.Def_RNotes_PartI_Chapter03_RRDegreeTwoLattice
-- name    : RNotes_PartI_Chapter03_RRDegreeTwoLattice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:01.009647+00:00
-- url     : https://prove2.me/theorems/ee0817aa-d15e-5452-b050-c9890919e3a5
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRDegreeTwoLattice
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRDegreeTwoLattice` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRDegreeTwoLattice of the rnote repository at 70aab5fc.

import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Degree-two theta lattice reindexing for Entry 3.2.10 (Q16930)

This file provides the theta lattice reindexing machinery that proves the
product certificate for Entry 3.2.10.

The key bijection is between (Fin 2 × ℤ × ℤ) and (ℤ × ℤ):
  (r, s, t) ↔ (m, n) where m = s + t + r, n = s - t

This reindexing transforms the product T_5^σ(1) T_5^(-σ)(2) into a sum over
T_10^-(3) T_10^-(4) and T_10^-(8) T_10^-(9), giving the lattice identity (L).
-/

namespace RNotes.PartI.Chapter03.RRDegreeTwoLattice

open RNotes

/-! The parity bijection. -/

/-- The residue class of m+n mod 2. -/
def residue (m n : ℤ) : Fin 2 :=
  ⟨Int.toNat ((m+n)%2), by
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have h2 : (m+n)%2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    omega⟩

/-- Bijection between (Fin 2 × ℤ × ℤ) and (ℤ × ℤ). -/
def parityEquiv : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1+p.2.2+(p.1.val : ℤ), p.2.1-p.2.2)
  invFun p :=
    (residue p.1 p.2, (p.1+p.2)/2, (p.1+p.2)/2-p.2)
  left_inv p := by
    rcases p with ⟨r,s,t⟩
    have hr0 : 0 ≤ (r.val : ℤ) := by positivity
    have hr2 : (r.val : ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (s+t+(r.val : ℤ)+(s-t))%2 = (r.val : ℤ) := by omega
    have hd : (s+t+(r.val : ℤ)+(s-t))/2 = s := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((s+t+(r.val : ℤ)+(s-t))%2) = r.val
      rw [hm]
      simp
    · change ((s+t+(r.val : ℤ)+(s-t))/2,
          (s+t+(r.val : ℤ)+(s-t))/2-(s-t)) = (s,t)
      rw [hd]
      congr 1
      ring
  right_inv p := by
    rcases p with ⟨m,n⟩
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change ((m+n)/2+((m+n)/2-n)+
        (Int.toNat ((m+n)%2) : ℤ),
        (m+n)/2-((m+n)/2-n)) = (m,n)
    rw [hc]
    apply Prod.ext <;> dsimp <;> omega

/-! Exponent identities. -/

/-- The exponent function for theta series. -/
def expo (N j n : ℤ) : ℤ :=
  j * thetaForwardInteger n + (N-j) * thetaBackwardInteger n

/-- 2 * expo = N*n² + (2j-N)*n. -/
theorem twice_expo (N j n : ℤ) :
    2 * expo N j n = N*n^2+(2*j-N)*n := by
  unfold expo
  calc
    2 * (j * thetaForwardInteger n + (N-j)*thetaBackwardInteger n) =
        j*(2*thetaForwardInteger n) + (N-j)*(2*thetaBackwardInteger n) := by ring
    _ = _ := by
      rw [two_mul_thetaForwardInteger, two_mul_thetaBackwardInteger]
      ring

/-- Exponent identity for the even branch (r=0). -/
theorem expo_even (s t : ℤ) :
    expo 5 1 (s+t) + expo 5 2 (s-t) = expo 10 3 s + expo 10 4 t := by
  nlinarith [twice_expo 5 1 (s+t), twice_expo 5 2 (s-t),
    twice_expo 10 3 s, twice_expo 10 4 t]

/-- Exponent identity for the odd branch (r=1). -/
theorem expo_odd (s t : ℤ) :
    expo 5 1 (s+t+1) + expo 5 2 (s-t) = 1 + expo 10 8 s + expo 10 9 t := by
  nlinarith [twice_expo 5 1 (s+t+1), twice_expo 5 2 (s-t),
    twice_expo 10 8 s, twice_expo 10 9 t]

/-- Sign normalization for the two branches. -/
theorem negOne_sub (s t : ℤ) :
    (-1 : ℂ) ^ (s-t) = (-1 : ℂ)^s * (-1 : ℂ)^t := by
  rw [show s-t = (s+t)+2*(-t) by ring,
    zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),
    zpow_mul, zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
  norm_num

/-! Term-wise identities. -/

/-- A single term in the theta series. -/
noncomputable def term (z σ : ℂ) (N j n : ℤ) : ℂ :=
  σ^n * z^(expo N j n)

/-- Term identity for the even branch. -/
theorem evenTerm (z σ : ℂ) (hz : z ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) (s t : ℤ) :
    term z σ 5 1 (s+t) * term z (-σ) 5 2 (s-t) =
    term z (-1) 10 3 s * term z (-1) 10 4 t := by
  unfold term
  have hsign : σ^(s+t) * (-σ)^(s-t) = (-1:ℂ)^s * (-1:ℂ)^t := by
    rcases hσ with h|h
    · subst σ
      simp only [one_zpow, one_mul]
      exact negOne_sub s t
    · subst σ
      simp only [neg_neg, one_zpow, mul_one]
      exact zpow_add₀ (by norm_num) s t
  calc
    _ = (σ^(s+t)*(-σ)^(s-t)) * z^(expo 5 1 (s+t)+expo 5 2 (s-t)) := by
          rw [zpow_add₀ hz]
          ring
    _ = _ := by
      rw [hsign, expo_even, zpow_add₀ hz]
      ring

/-- Term identity for the odd branch. -/
theorem oddTerm (z σ : ℂ) (hz : z ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) (s t : ℤ) :
    term z σ 5 1 (s+t+1) * term z (-σ) 5 2 (s-t) =
    σ*z * (term z (-1) 10 8 s * term z (-1) 10 9 t) := by
  unfold term
  have hsign : σ^(s+t+1)*(-σ)^(s-t) = σ*((-1:ℂ)^s * (-1:ℂ)^t) := by
    rcases hσ with h|h
    · subst σ
      simp only [one_zpow, one_mul]
      exact negOne_sub s t
    · subst σ
      simp only [neg_neg, one_zpow, mul_one]
      rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),
        zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
      norm_num
      <;> ring
  calc
    _ = (σ^(s+t+1)*(-σ)^(s-t)) *
        z^(expo 5 1 (s+t+1)+expo 5 2 (s-t)) := by
          rw [zpow_add₀ hz]
          ring
    _ = _ := by
      rw [hsign, expo_odd, zpow_add₀ hz, zpow_add₀ hz]
      simp only [zpow_one]
      ring

end RNotes.PartI.Chapter03.RRDegreeTwoLattice

/-! Purely algebraic certificate. -/

namespace RNotes.PartI.Chapter03.RRDegreeTwoLattice

/-- The cleared product certificate (C) from the lattice identity (L). -/
theorem clearedProductCertificate
    {K : Type*} [Field K]
    (q A B C D E F Ap Bp e5 e10 : K)
    (hA : A ≠ 0) (hB : B ≠ 0) (he10 : e10 ≠ 0)
    (hAA : A*Ap=C) (hBB : B*Bp=D)
    (hminus : e5^2*A*Bp=e10^2*(F*D-q*E*C))
    (hplus : e5^2*Ap*B=e10^2*(F*D+q*E*C)) :
    (F*D-q*E*C)*B^2*C = (F*D+q*E*C)*A^2*D := by
  have h0 : (e10^2*(F*D-q*E*C))*(Ap*B) =
      (e10^2*(F*D+q*E*C))*(A*Bp) := by
    rw [← hminus, ← hplus]
    ring
  have h1 : (F*D-q*E*C)*(Ap*B) =
      (F*D+q*E*C)*(A*Bp) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 he10)
    calc
      e10^2*((F*D-q*E*C)*(Ap*B)) =
        (e10^2*(F*D-q*E*C))*(Ap*B) := by ring
      _ = (e10^2*(F*D+q*E*C))*(A*Bp) := h0
      _ = e10^2*((F*D+q*E*C)*(A*Bp)) := by ring
  calc
    (F*D-q*E*C)*B^2*C =
        (A*B)*((F*D-q*E*C)*(Ap*B)) := by
      rw [← hAA]
      ring
    _ = (A*B)*((F*D+q*E*C)*(A*Bp)) := by rw [h1]
    _ = (F*D+q*E*C)*A^2*D := by
      rw [← hBB]
      ring

/-- Bridge from the product certificate to the crossed RR relation. -/
theorem degreeTwo_of_certificate
    (q r A B C D E F : ℝ)
    (hr : r^5=q)
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0)
    (hA : A=E*D) (hBC : B=C*F)
    (hc : (F*D-q*E*C)*B^2*C=(F*D+q*E*C)*A^2*D) :
    let u := r*A/B
    let v := r^2*C/D
    v*(1-u*v^2)=u^2*(1+u*v^2) := by
  dsimp
  have hrel : C*B^2*(1-q*E*C/(F*D)) =
      A^2*D*(1+q*E*C/(F*D)) := by
    calc
      _ = ((F*D-q*E*C)*B^2*C)/(F*D) := by
        field_simp [hF,hD] <;> ring
      _ = ((F*D+q*E*C)*A^2*D)/(F*D) := by rw [hc]
      _ = _ := by field_simp [hF,hD] <;> ring
  have hk : (r*A/B)*(r^2*C/D)^2=q*E*C/(F*D) := by
    rw [hA,hBC,← hr]
    field_simp [hC,hD,hF] <;> ring
  rw [hk]
  generalize q*E*C/(F*D) = k at hrel ⊢
  calc
    _ = r^2*(C*B^2*(1-k))/(B^2*D) := by
      field_simp [hB,hD] <;> ring
    _ = r^2*(A^2*D*(1+k))/(B^2*D) := by rw [hrel]
    _ = _ := by field_simp [hB,hD] <;> ring

end RNotes.PartI.Chapter03.RRDegreeTwoLattice


