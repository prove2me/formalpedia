-- Prove2me | Definitions.hex_84.hex_4b.Def_DaviesMFHeis_Tensors
-- name    : DaviesMFHeis_Tensors
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:41.997838+00:00
-- url     : https://prove2.me/theorems/844b91cb-404b-5776-b14d-5e261e2c9252
-- title:
--   Clebsch–Gordan coefficients, the spherical tensor operators $T_{s,\ell,q}$ and the coefficients $d^{(\ell)}_{s,s'}$, $dt^{(\ell)}_{s,s'}$
-- statement:
--   1. $C^{J,M}_{j_1,m_1,j_2,m_2}$, the Condon–Shortley Clebsch–Gordan coefficient (Racah's formula), stored with doubled integer arguments so that half-integer spins are exact; it vanishes unless the selection rules hold.
--   2. For a spin $s$: $P_{s,s}=\Pi_s\cdot\mathbb 1[S^Z_{\rm tot}=s]$ and $E^{(s)}_{m_1m_2}=(S^-_{\rm tot})^{s-m_1}P_{s,s}(S^+_{\rm tot})^{s-m_2}/(\nu_{s-m_1}\nu_{s-m_2})$, $\nu_k=\sqrt{\prod_{j<k}(2s-j)(j+1)}$. In any orthonormal basis $|s,m,r\rangle$ with $S^2_{\rm tot}=s(s+1)$, $S^Z_{\rm tot}=m$ and $S^\pm_{\rm tot}|s,m,r\rangle=\sqrt{(s\mp m)(s\pm m+1)}|s,m\pm1,r\rangle$ (Eq. (A.5)), $E^{(s)}_{m_1m_2}=\sum_r|s,m_1,r\rangle\langle s,m_2,r|$.
--   3. The **spherical tensor operators** of Definition F.2: $$T_{s,\ell,q}=a_s\sum_{m_1,m_2}(-1)^{s-m_1}C^{\ell,q}_{s,m_1,s,-m_2}E^{(s)}_{m_1m_2},\qquad a_s=\dim(W_{Q(s)})^{-1/2}=\Big(\frac{\mathrm{Tr}\,\Pi_s}{2s+1}\Big)^{-1/2},$$ for admissible labels $s\in\mathcal S$, $2s\ge\ell$, $|q|\le\ell$.
--   4. $d^{(\ell)}_{s,s'}=\mathrm{Tr}[T_{s',\ell,0}^\dagger(-\mathcal L_{\rm loc})(T_{s,\ell,0})]$ and $dt^{(\ell)}_{s,s'}=\mathrm{Tr}[T_{s',\ell,0}^\dagger\,\mathcal T(T_{s,\ell,0})]$ (Eq. (F.11)–(F.12), (F.22)–(F.23)).
--
--   **Formalization Note** The construction does not choose a basis: item 2 gives the same operator for every standard basis. The phase is $(-1)^{s-m_1}$; the printed $(-1)^{m_1}$ is undefined for half-integer $m_1$ (odd $n$), and for even $n$ the two differ by $(-1)^s$ on the spin-$s$ block, which flips the sign of the off-diagonal $d^{(\ell)}_{s,s\pm1}$ (see Lemma F.8).
-- source:
--   arXiv:2607.21798v1, Definition F.2 and Eq. (F.4) p. 53; Eq. (A.5) p. 27; Eq. (C.2) p. 33; Definition F.9 p. 58; Eq. (F.11)–(F.12), (F.20)–(F.23) pp. 54–57

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs

/-!
# Clebsch–Gordan coefficients, the spherical tensor operators `T_{s,ℓ,q}` and the coefficients `d^(ℓ)`

Basso, Bergamaschi, Lin, Ragone, Stubbs, arXiv:2607.21798v1: Eq. (A.5) p. 27; Eq. (C.2) p. 33;
Definition F.2, Eq. (F.4) p. 53; Eq. (F.11)–(F.12) pp. 54–55; Eq. (F.20)–(F.23) pp. 56–57.

**Formalization Note.**
1. `cgD j₁ m₁ j₂ m₂ J M` is the Condon–Shortley Clebsch–Gordan coefficient `C^{J/2, M/2}_{j₁/2, m₁/2,
   j₂/2, m₂/2}` with *doubled* integer arguments (so half-integer spins are exact), given by Racah's
   closed formula; it is `0` when the selection rules (`M = m₁ + m₂`, parities, triangle, `|m| ≤ j`)
   fail.
2. Definition F.2 is written in a standard basis `|s, m, r⟩` (orthonormal, `S²_tot = s(s+1)`,
   `S^Z_tot = m`, `S^±_tot|s,m,r⟩ = √((s∓m)(s±m+1)) |s,m±1,r⟩` with `r` unchanged, Eq. (A.5)).
   The operators it uses only enter through `E^{(s)}_{m₁m₂} = ∑_r |s,m₁,r⟩⟨s,m₂,r|`, which is the same
   for every such basis and equals `(S⁻_tot)^{s−m₁} P_{s,s} (S⁺_tot)^{s−m₂} / (ν_{s−m₁} ν_{s−m₂})`, where
   `P_{s,s} = Π_s · 1[S^Z_tot = s]` and `ν_k = √(∏_{j<k} (2s − j)(j + 1))`. This is the definition used.
3. The phase of Eq. (F.4) is taken as `(−1)^{s−m₁}` (an integer power). The printed `(−1)^{m₁}` is not
   defined for half-integer `m₁` (odd `n`); for even `n` the two differ by the factor `(−1)^s`, which is
   constant on each spin block. The choice affects only the sign of the off-diagonal coefficients
   `d^(ℓ)_{s,s±1}` (Lemma F.8); see that item.
4. `a_s = dim(W_{Q(s)})^{−1/2}` with `dim W_{Q(s)} = Tr Π_s / (2s + 1)`.
-/

namespace DaviesMFHeis

/-- `x!` for an integer `x ≥ 0`, and `0` for `x < 0`. -/
noncomputable def facZ (x : ℤ) : ℝ := if 0 ≤ x then (Nat.factorial x.toNat : ℝ) else 0

/-- `1/x!` for an integer `x ≥ 0`, and `0` for `x < 0`. -/
noncomputable def invFacZ (x : ℤ) : ℝ := if 0 ≤ x then 1 / (Nat.factorial x.toNat : ℝ) else 0

/-- The Condon–Shortley Clebsch–Gordan coefficient `C^{J,M}_{j₁,m₁,j₂,m₂}` with doubled arguments
(`cgD (2j₁) (2m₁) (2j₂) (2m₂) (2J) (2M)`), by Racah's formula. -/
noncomputable def cgD (j1 m1 j2 m2 J M : ℤ) : ℝ :=
  if M = m1 + m2 ∧ Even (j1 + j2 + J) ∧ Even (j1 + m1) ∧ Even (j2 + m2) ∧ Even (J + M) then
    Real.sqrt ((J + 1 : ℝ) * facZ ((J + j1 - j2) / 2) * facZ ((J - j1 + j2) / 2) *
        facZ ((j1 + j2 - J) / 2) * invFacZ ((j1 + j2 + J) / 2 + 1)) *
      Real.sqrt (facZ ((J + M) / 2) * facZ ((J - M) / 2) * facZ ((j1 - m1) / 2) *
        facZ ((j1 + m1) / 2) * facZ ((j2 - m2) / 2) * facZ ((j2 + m2) / 2)) *
      ∑ k ∈ Finset.range ((j1 + j2 + J).toNat + 1),
        (-1 : ℝ) ^ k * invFacZ k * invFacZ ((j1 + j2 - J) / 2 - k) * invFacZ ((j1 - m1) / 2 - k) *
          invFacZ ((j2 + m2) / 2 - k) * invFacZ ((J - j2 + m1) / 2 + k) *
          invFacZ ((J - j1 - m2) / 2 + k)
  else 0

variable {n : ℕ}

/-- `2s` as a natural number, for a spin `s`. -/
noncomputable def twoS (s : ℝ) : ℕ := Nat.floor (2 * s)

/-- The projection `P_{s,s} = Π_s · 1[S^Z_tot = s]` onto the highest-weight vectors of spin `s`. -/
noncomputable def Phigh (n : ℕ) (s : ℝ) : Op n :=
  Pi n s * specProj (Stot_isHermitian n 2) s

/-- `ν_k = √(∏_{j<k} (2s − j)(j + 1))`, so that `(S⁻_tot)^k |s,s,r⟩ = ν_k |s, s−k, r⟩` by Eq. (A.5). -/
noncomputable def nuK (s : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (∏ j ∈ Finset.range k, ((twoS s : ℝ) - j) * ((j : ℝ) + 1))

/-- `E^{(s)}_{m₁m₂} = ∑_r |s, m₁, r⟩⟨s, m₂, r|` with `m₁ = s − a`, `m₂ = s − b`. -/
noncomputable def Eop (n : ℕ) (s : ℝ) (a b : ℕ) : Op n :=
  ((nuK s a * nuK s b : ℝ)⁻¹ : ℂ) • (Sminus n ^ a * Phigh n s * Splus n ^ b)

/-- The normalization `a_s = dim(W_{Q(s)})^{−1/2}`, `dim W_{Q(s)} = Tr Π_s / (2s + 1)`. -/
noncomputable def aS (n : ℕ) (s : ℝ) : ℝ :=
  (Real.sqrt ((trace (Pi n s)).re / ((twoS s : ℝ) + 1)))⁻¹

/-- The spherical tensor operator `T_{s,ℓ,q}` of Definition F.2, Eq. (F.4):
`⟨s₁,m₁,r₁|T_{s,ℓ,q}|s₂,m₂,r₂⟩ = a_s δ_{s₁=s₂=s} δ_{r₁=r₂} (−1)^{s−m₁} C^{ℓ,q}_{s,m₁,s,−m₂}`. -/
noncomputable def Tsph (n : ℕ) (s : ℝ) (ℓ : ℕ) (q : ℤ) : Op n :=
  (aS n s : ℂ) • ∑ a ∈ Finset.range (twoS s + 1), ∑ b ∈ Finset.range (twoS s + 1),
    (((-1 : ℝ) ^ a * cgD (twoS s) ((twoS s : ℤ) - 2 * a) (twoS s) (-((twoS s : ℤ) - 2 * b))
      (2 * ℓ) (2 * q) : ℝ) : ℂ) • Eop n s a b

/-- The admissible labels of Eq. (F.3): `s ∈ S`, `2s ≥ ℓ`, `−ℓ ≤ q ≤ ℓ`. -/
def ValidLabel (n : ℕ) (s : ℝ) (ℓ : ℕ) (q : ℤ) : Prop :=
  s ∈ spins n ∧ (ℓ : ℝ) ≤ 2 * s ∧ |q| ≤ ℓ

/-- The coefficient `d^(ℓ)_{s,s'} = Tr[T_{s',ℓ,0}† (−L_loc)(T_{s,ℓ,0})]` of Eq. (F.11)–(F.12), read at
`q = 0` (Lemma F.5 states that it does not depend on `q`). -/
noncomputable def dcoef (β : ℝ) (n ℓ : ℕ) (s s' : ℝ) : ℂ :=
  trace ((Tsph n s' ℓ 0)ᴴ * (-(Lloc β n (Tsph n s ℓ 0))))

/-- The Pauli-twirl coefficient `dt^(ℓ)_{s,s'} = Tr[T_{s',ℓ,0}† T(T_{s,ℓ,0})]`, Lemma F.5 and
Eq. (F.22)–(F.23). -/
noncomputable def dtcoef (n ℓ : ℕ) (s s' : ℝ) : ℂ :=
  trace ((Tsph n s' ℓ 0)ᴴ * pauliTwirl n (Tsph n s ℓ 0))

end DaviesMFHeis


