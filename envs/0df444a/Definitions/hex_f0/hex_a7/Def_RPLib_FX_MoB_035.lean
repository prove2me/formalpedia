-- Prove2me | Definitions.hex_f0.hex_a7.Def_RPLib_FX_MoB_035
-- name    : RPLib_FX_MoB_035
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:36:44.4762+00:00
-- url     : https://prove2.me/theorems/f0a754d8-dcd1-5542-9938-46464508a25b
-- title:
--   Katz's fourth-moment reduction, library file 035
-- statement:
--   File 035 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Fo`: S4-MomentB, item 6b (B5): `|H⁴_c(A², E)|` in odd characteristic
--   * `S4.Def_RP_MomentB_Fq`: S4-MomentB, item 6b (B5): `|H⁴_c(A², E)| ≤ q^(2n + c)`
--   * `S4.Def_RP_MomentB_Fm`: S4-MomentB, item 6b: **`M4 ≤ 2`** when `Z = Z₁ ∪ Z₂` (odd characteristic)
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_ee.hex_51.Def_RPLib_FX_MoB_028
import Definitions.hex_1d.hex_cf.Def_RPLib_FX_MoB_032
import Definitions.hex_97.hex_8f.Def_RPLib_FX_MoB_033
import Definitions.hex_44.hex_ad.Def_RPLib_FX_MoB_034

/-!
# Katz's fourth-moment bound, library file 035

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Fo`: S4-MomentB, item 6b (B5): `|H⁴_c(A², E)|` in odd characteristic
* `S4.Def_RP_MomentB_Fq`: S4-MomentB, item 6b (B5): `|H⁴_c(A², E)| ≤ q^(2n + c)`
* `S4.Def_RP_MomentB_Fm`: S4-MomentB, item 6b: **`M4 ≤ 2`** when `Z = Z₁ ∪ Z₂` (odd characteristic)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Fo =====
section

/-!
# S4-MomentB, item 6b (B5): `|H⁴_c(A², E)|` in odd characteristic

`Z = Z₁ ∪ Z₂` (in odd characteristic `Zst.range_eq_odd`), excision (`Upb.upper_two`, `H³_c(Z₁ ∩ Z₂) = 0` by `Pts.hc3_inter12`),
the planes (`Pl`, `Fn`) and the count of `H²_c(A¹, F^∨ ⊗ F)^{⊗ 2}` (`Tb.card_tensor_trace_le`).

* **`card_H4c_le_odd`**: `|H⁴_c(A², E)| ≤ (|Λ| · (Q · Q · Q^Q))²` when `|H²_c(A¹, F^∨ ⊗ F)| ≤ |Λ| · Q`
  and `H²_c(A¹, F^∨ ⊗ F)` maps onto `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ)

include p hl hΛ in
/-- **`|H⁴_c(A², E)| ≤ (|Λ| · (Q · Q · Q^Q))²`** (`Z = Z₁ ∪ Z₂`). -/
theorem card_H4c_le_odd (F : EtSh Λ (A1 K)) (N : ℕ) (E : EtSh Λ (An K 2))
    (hA : MomentAReduction K Λ E (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3) (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4) 4 4)
    (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F)) [Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)]
    (fA : (A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2 →ₗ[Λ] Λ) (hfA : Function.Surjective fA) {Q : ℕ}
    (hQ : Nat.card ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2) ≤ Nat.card Λ * Q) :
    Finite ((An.cpt K 2).Hc Λ Set.univ E 4) ∧
      Nat.card ((An.cpt K 2).Hc Λ Set.univ E 4) ≤
        (Nat.card Λ * (Q * Q * Q ^ Q)) * (Nat.card Λ * (Q * Q * Q ^ Q)) := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := by
    simpa [nsmul_eq_mul] using hΛ 1
  have i21 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 2 ⊗ momM K Λ F 1) 2) :=
    ‹Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)›
  have i30 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 0) 2) :=
    ‹Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)›
  have i31 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 1) 2) :=
    ‹Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)›
  have i20 : Finite ((A1.cpt K).Hc Λ Set.univ (momM K Λ F 2 ⊗ momM K Λ F 0) 2) :=
    ‹Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2)›
  have hZ1 := finite_hc4_Z1 K Λ p l hl m hΛ Fq ψ (momM K Λ F) N hD
  have hZ2 := finite_hc4_Z2 K Λ p l hl m hΛ Fq ψ (momM K Λ F) N hD
  have c1 := card_hc4_Z1_le K Λ p l hl m hΛ Fq ψ (momM K Λ F) N hD
  have c2 := card_hc4_Z2_le K Λ p l hl m hΛ Fq ψ (momM K Λ F) N hD
  have t1 := card_tensor_trace_le
    (A := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 2 ⊗ momM K Λ F 1) 2)
    (B := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 0) 2) fA fA hfA hfA hQ hQ
  have t2 := card_tensor_trace_le
    (A := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 3 ⊗ momM K Λ F 1) 2)
    (B := (A1.cpt K).Hc Λ Set.univ (momM K Λ F 2 ⊗ momM K Λ F 0) 2) fA fA hfA hfA hQ hQ
  obtain ⟨hf, hc⟩ := upper_two (n := 3) hA (isClosed_Zp K _ _ _ _) (isClosed_Zp K _ _ _ _)
    (hc3_inter12 K l hl m hΛ' _)
  exact ⟨hf, hc.trans (Nat.mul_le_mul (c1.trans t1) (c2.trans t2))⟩

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Fq =====
section

/-!
# S4-MomentB, item 6b (B5): `|H⁴_c(A², E)| ≤ q^(2n + c)`

* `H2Bound K Λ F B`: `H²_c(A¹, F^∨ ⊗ F)` is finite, maps onto `Λ`, and has at most `|Λ| · B` elements;
* **`h2Bound_of_DT`**: `H2Bound k Λ F (q^t)` from `Ub6` (`Λ = O ⧸ 𝔪^kk`, `q = |κ_O|`);
* **`card_H4c_le_pow`**: `|Λ| = q^n` and `H2Bound K Λ F (q^t)` give `|H⁴_c(A², E)| ≤ q^(2n + 2 t (2 + q^t))`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct Polynomial IsLocalRing

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA

section DT

open RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo RamanujanPetersson.EtCupB
  RamanujanPetersson.EtH2C CurveCoh RamanujanPetersson.Places

end DT

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ)

include p hl hΛ in
/-- **`|H⁴_c(A², E)| ≤ q^(2n + 2 t (2 + q^t))`** (`Z = Z₁ ∪ Z₂`, `|Λ| = q^n`). -/
theorem card_H4c_le_pow (F : EtSh Λ (A1 K)) (N : ℕ) (E : EtSh Λ (An K 2))
    (hA : MomentAReduction K Λ E (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3)
      (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4) 4 4)
    (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F)) (q n t : ℕ) (hΛn : Nat.card Λ = q ^ n)
    (hB : H2Bound K Λ F (q ^ t)) :
    Finite ((An.cpt K 2).Hc Λ Set.univ E 4) ∧
      Nat.card ((An.cpt K 2).Hc Λ Set.univ E 4) ≤ q ^ (2 * n + 2 * (t * (2 + q ^ t))) := by
  obtain ⟨hfin, fA, hfA, hQ⟩ := hB
  obtain ⟨h1, h2⟩ := card_H4c_le_odd K Λ p l hl m hΛ Fq ψ F N E hA hD fA hfA hQ
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [hΛn]
  calc q ^ n * (q ^ t * q ^ t * (q ^ t) ^ q ^ t) * (q ^ n * (q ^ t * q ^ t * (q ^ t) ^ q ^ t))
      = q ^ (n + (t + t + t * q ^ t) + (n + (t + t + t * q ^ t))) := by
        simp only [pow_add, pow_mul]
    _ = q ^ (2 * n + 2 * (t * (2 + q ^ t))) := by
        congr 1; ring

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Fm =====
section

/-!
# S4-MomentB, item 6b: **`M4 ≤ 2`** when `Z = Z₁ ∪ Z₂` (odd characteristic)

`Fq.card_H4c_le_pow` (`|H⁴_c(A², E)| ≤ q^(2n + c)`, `c = 2 t (2 + q^t)`) with `Mo2.M4_le_of_card_H4c_moment`
(`kk = 2`) for `n > c`. In odd characteristic `Zst.range_eq_odd` turns `MomentAReduction` on `range iV`
(`Rdx.momentA_reduction 4`) into the hypothesis `hA` here.

* **`M4_le_two`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct Polynomial IsLocalRing

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA RamanujanPetersson.EtSheaves.GenBr

variable (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ)
  (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK] [IsFractionRing (MvPolynomial (Fin 2) K) FK]

include p hl hΛ in
/-- **`M4 ≤ 2`** for the moment sheaf `E = G ⊗ G ⊗ Gb ⊗ Gb` once `H⁴_c(A², E)` reduces to `Z₁ ∪ Z₂`. -/
theorem M4_le_two {G Gb : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))}
    (hG : IsLisseProj Λ G) (hGb : IsLisseProj Λ Gb) (eb : Gb ≅ dualSh G) (F : EtSh Λ (A1 K)) (N : ℕ)
    (hA : MomentAReduction K Λ ((pull (EtPD2B.a2Iso K).hom Λ).obj (((G ⊗ G) ⊗ Gb) ⊗ Gb))
      (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3) (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4) 4 4)
    (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F))
    {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
    [IsFractionRing O L] [Finite (O ⧸ maximalIdeal O)] [Algebra O Λ]
    (hsur : Function.Surjective (algebraMap O Λ)) {n t : ℕ}
    (hc : 2 * (t * (2 + Nat.card (O ⧸ maximalIdeal O) ^ t)) < n)
    (hkill : ∀ a ∈ maximalIdeal O ^ n, algebraMap O Λ a = 0)
    (hker : ∀ a, algebraMap O Λ a = 0 → a ∈ maximalIdeal O ^ n)
    (hB : H2Bound K Λ F (Nat.card (O ⧸ maximalIdeal O) ^ t))
    {d : Type} [Fintype d] [DecidableEq d]
    (b : Module.Basis d Λ (stalk Λ G (genPt (MvPolynomial (Fin 2) K))))
    (r : Pi1 (MvPolynomial (Fin 2) K) FK →* GL d O)
    (hσ : ∀ γ, LinearMap.toMatrix b b (EssSurj.fibRep (MvPolynomial (Fin 2) K) FK G hG.isLisse γ) =
      (redGL Λ r γ : Matrix d d Λ)) :
    Larsen.M4 (redGL L r).range ≤ 2 := by
  obtain ⟨hf, hcard⟩ := card_H4c_le_pow K Λ p l hl m hΛ Fq ψ F N _ hA hD _ n t
    (card_eq_pow_of_level hsur hkill hker) hB
  exact M4_le_of_card_H4c_moment K p l hl m hΛ FK hG hGb eb hsur hc hkill hker b r hσ hcard

end RamanujanPetersson.MomentB

end

end


