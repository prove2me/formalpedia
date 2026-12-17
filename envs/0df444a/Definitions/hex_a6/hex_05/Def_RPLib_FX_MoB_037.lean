-- Prove2me | Definitions.hex_a6.hex_05.Def_RPLib_FX_MoB_037
-- name    : RPLib_FX_MoB_037
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:54:38.302036+00:00
-- url     : https://prove2.me/theorems/a605352a-b645-524f-a762-312a375d9eb1
-- title:
--   Katz's fourth-moment reduction, library file 037
-- statement:
--   File 037 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Fm3`: S4-MomentB, item 6b (B6): **`M4 ≤ 3`** when `Z = Z₀ ∪ (Z₁ ∪ Z₂)` (characteristic 2, `F` self-dual)
--   * `S4.Def_RP_MomentB_Unc`: S4-MomentB, headline: **`M4 ≤ 2`** (odd characteristic) and **`M4 ≤ 3`** (characteristic 2)
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_3a.hex_d6.Def_RPLib_FX_MoB_025
import Definitions.hex_f0.hex_a7.Def_RPLib_FX_MoB_035
import Definitions.hex_98.hex_5a.Def_RPLib_FX_MoB_036

/-!
# Katz's fourth-moment bound, library file 037

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Fm3`: S4-MomentB, item 6b (B6): **`M4 ≤ 3`** when `Z = Z₀ ∪ (Z₁ ∪ Z₂)` (characteristic 2, `F` self-dual)
* `S4.Def_RP_MomentB_Unc`: S4-MomentB, headline: **`M4 ≤ 2`** (odd characteristic) and **`M4 ≤ 3`** (characteristic 2)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Fm3 =====
section

/-!
# S4-MomentB, item 6b (B6): **`M4 ≤ 3`** when `Z = Z₀ ∪ (Z₁ ∪ Z₂)` (characteristic 2, `F` self-dual)

`card_H4c_le_char2` gives `|H⁴_c(A², E)| ≤ q^(3n + 3 t (2 + q^t))`; `Mo2.M4_le_of_card_H4c_moment`
(`kk = 3`) for `n > 3 t (2 + q^t)`. In characteristic 2, `Zst.range_eq_two` turns `MomentAReduction` on
`range iV` (`Rdx.momentA_reduction 4`) into the hypothesis `hA` here.

* `card_H4c_le_pow3`; **`M4_le_three`**.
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

include p hl hΛ in
/-- **`|H⁴_c(A², E)| ≤ q^(3n + 3 t (2 + q^t))`** (`Z = Z₀ ∪ (Z₁ ∪ Z₂)`, `|Λ| = q^n`, characteristic 2). -/
theorem card_H4c_le_pow3 (h2 : (2 : K) = 0) (F : EtSh Λ (A1 K)) (eF : dualSh F ≅ F) (N : ℕ)
    (E : EtSh Λ (An K 2))
    (hA : MomentAReduction K Λ E (Zp K 0 1 2 3 ∪ (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3))
      (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4) 4 4)
    (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F)) (q n t : ℕ) (hΛn : Nat.card Λ = q ^ n)
    (hB : H2Bound K Λ F (q ^ t)) :
    Finite ((An.cpt K 2).Hc Λ Set.univ E 4) ∧
      Nat.card ((An.cpt K 2).Hc Λ Set.univ E 4) ≤ q ^ (3 * n + 3 * (t * (2 + q ^ t))) := by
  obtain ⟨hfin, fA, hfA, hQ⟩ := hB
  obtain ⟨h1, h3⟩ := card_H4c_le_char2 K Λ p l hl m hΛ Fq ψ h2 F eF N E hA hD fA hfA hQ
  refine ⟨h1, h3.trans (le_of_eq ?_)⟩
  rw [hΛn]
  calc q ^ n * (q ^ t * q ^ t * (q ^ t) ^ q ^ t) *
        (q ^ n * (q ^ t * q ^ t * (q ^ t) ^ q ^ t) * (q ^ n * (q ^ t * q ^ t * (q ^ t) ^ q ^ t)))
      = q ^ (n + (t + t + t * q ^ t) + (n + (t + t + t * q ^ t) + (n + (t + t + t * q ^ t)))) := by
        simp only [pow_add, pow_mul]
    _ = q ^ (3 * n + 3 * (t * (2 + q ^ t))) := by
        congr 1; ring

variable (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK]
  [IsFractionRing (MvPolynomial (Fin 2) K) FK]

include p hl hΛ in
/-- **`M4 ≤ 3`** for the moment sheaf `E = G ⊗ G ⊗ Gb ⊗ Gb` once `H⁴_c(A², E)` reduces to
`Z₀ ∪ (Z₁ ∪ Z₂)` (characteristic 2, `F` self-dual). -/
theorem M4_le_three (h2 : (2 : K) = 0)
    {G Gb : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))}
    (hG : IsLisseProj Λ G) (hGb : IsLisseProj Λ Gb) (eb : Gb ≅ dualSh G) (F : EtSh Λ (A1 K))
    (eF : dualSh F ≅ F) (N : ℕ)
    (hA : MomentAReduction K Λ ((pull (EtPD2B.a2Iso K).hom Λ).obj (((G ⊗ G) ⊗ Gb) ⊗ Gb))
      (Zp K 0 1 2 3 ∪ (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3))
      (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4) 4 4)
    (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F))
    {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
    [IsFractionRing O L] [Finite (O ⧸ maximalIdeal O)] [Algebra O Λ]
    (hsur : Function.Surjective (algebraMap O Λ)) {n t : ℕ}
    (hc : 3 * (t * (2 + Nat.card (O ⧸ maximalIdeal O) ^ t)) < n)
    (hkill : ∀ a ∈ maximalIdeal O ^ n, algebraMap O Λ a = 0)
    (hker : ∀ a, algebraMap O Λ a = 0 → a ∈ maximalIdeal O ^ n)
    (hB : H2Bound K Λ F (Nat.card (O ⧸ maximalIdeal O) ^ t))
    {d : Type} [Fintype d] [DecidableEq d]
    (b : Module.Basis d Λ (stalk Λ G (genPt (MvPolynomial (Fin 2) K))))
    (r : Pi1 (MvPolynomial (Fin 2) K) FK →* GL d O)
    (hσ : ∀ γ, LinearMap.toMatrix b b (EssSurj.fibRep (MvPolynomial (Fin 2) K) FK G hG.isLisse γ) =
      (redGL Λ r γ : Matrix d d Λ)) :
    Larsen.M4 (redGL L r).range ≤ 3 := by
  obtain ⟨hf, hcard⟩ := card_H4c_le_pow3 K p l hl m hΛ Fq ψ h2 F eF N _ hA hD _ n t
    (card_eq_pow_of_level hsur hkill hker) hB
  exact M4_le_of_card_H4c_moment K p l hl m hΛ FK hG hGb eb hsur hc hkill hker b r hσ hcard

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Unc =====
section

/-!
# S4-MomentB, headline: **`M4 ≤ 2`** (odd characteristic) and **`M4 ≤ 3`** (characteristic 2)
for Katz's auxiliary sheaf `G = auxR F N e 1`, with S4-MomentA's reduction discharged

`Rdx.momentA_reduction` (S4-MomentA's `momentIso`) gives `MomentAReduction` on `range iV`;
`Zst.range_eq_odd` / `Zst.range_eq_two` identify `range iV` with `Z₁ ∪ Z₂` / `Z₀ ∪ Z₁ ∪ Z₂`;
`EtCupB.auxDualU` gives `Ḡ ≅ G^∨`. Then `Fm.M4_le_two` / `Fm3.M4_le_three`.

* **`M4_le_two_auxR`**, **`M4_le_three_auxR`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial IsLocalRing

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA RamanujanPetersson.EtSheaves.GenBr

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field K] [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ]
  (ψ : AddChar Fq Λ) (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m)
  (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F)
  (hFr : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
    ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
  (N : ℕ) (hN : 1 < N) (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1))
  (hFb : EtH2W.UpperTriv K F (N : ℚ))
  (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK] [IsFractionRing (MvPolynomial (Fin 2) K) FK]

include hl hlp hm hΛ' hF hFr hN hpN hψ hFb in
/-- **Katz's fourth-moment bound `M4 ≤ 2`** (odd characteristic) for `G = auxR F N 2 1` (`hGe`). -/
theorem M4_le_two_auxR (h2 : (2 : K) ≠ 0) (he : 2 < N) (r0 : ℕ) (hK : AuxSheaf.K4C Fq K Λ ψ F N 2 r0)
    (hRG : C4.FreeClosedStalks Λ (EtCupB.auxRbar Fq K Λ ψ F N 2))
    {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
    [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)] (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
    (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ 2)) 4) = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨ x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ 2)) 4))
    {G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))} (hGe : G = AuxSheaf.auxR Fq K Λ ψ F N 2 1)
    (hG : IsLisseProj Λ G) (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F))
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
    (hσ : ∀ γ, LinearMap.toMatrix b b
      (EssSurj.fibRep (MvPolynomial (Fin 2) K) FK G hG.isLisse γ) =
        (redGL Λ r γ : Matrix d d Λ)) :
    Larsen.M4 (redGL L r).range ≤ 2 := by
  subst hGe
  have eb := EtCupB.auxDualU p Fq K Λ ψ l hl hlp m hm hΛ' F hF hFr N 2 r0 hN he hpN hψ hFb hK hRG
  have hA := momentA_reduction Fq K Λ ψ p l hl m hΛ' F N 2 hF hN he hpN hψ hFb r0 hK hRG iV hV1 hV2 hV 4
  rw [range_eq_odd K h2 iV hV1 hV2 hV] at hA
  exact M4_le_two K p l hl m (Lisse2D.smul_eq_zero_of_cast hΛ') Fq ψ FK hG (hG.dual.of_iso eb.symm) eb F N hA hD
    hsur hc hkill hker hB b r hσ

include hl hlp hm hΛ' hF hFr hN hpN hψ hFb in
/-- **Katz's fourth-moment bound `M4 ≤ 3`** (characteristic 2, `F` self-dual) for `G = auxR F N 3 1` (`hGe`). -/
theorem M4_le_three_auxR (h2 : (2 : K) = 0) (eF : dualSh F ≅ F) (he : 3 < N) (r0 : ℕ)
    (hK : AuxSheaf.K4C Fq K Λ ψ F N 3 r0) (hRG : C4.FreeClosedStalks Λ (EtCupB.auxRbar Fq K Λ ψ F N 3))
    {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
    [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)] (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
    (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ 3)) 4) = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨ x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ 3)) 4))
    {G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))} (hGe : G = AuxSheaf.auxR Fq K Λ ψ F N 3 1)
    (hG : IsLisseProj Λ G) (hD : C4.FreeClosedStalks Λ (dualSh F ⊗ F))
    {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
    [IsFractionRing O L] [Finite (O ⧸ maximalIdeal O)] [Algebra O Λ]
    (hsur : Function.Surjective (algebraMap O Λ)) {n t : ℕ}
    (hc : 3 * (t * (2 + Nat.card (O ⧸ maximalIdeal O) ^ t)) < n)
    (hkill : ∀ a ∈ maximalIdeal O ^ n, algebraMap O Λ a = 0)
    (hker : ∀ a, algebraMap O Λ a = 0 → a ∈ maximalIdeal O ^ n)
    (hB : H2Bound K Λ F (Nat.card (O ⧸ maximalIdeal O) ^ t))
    {d : Type} [Fintype d] [DecidableEq d]
    (b : Module.Basis d Λ (stalk Λ G (genPt (MvPolynomial (Fin 2) K))))
    (r : Pi1 (MvPolynomial (Fin 2) K) FK →* GL d O)
    (hσ : ∀ γ, LinearMap.toMatrix b b
      (EssSurj.fibRep (MvPolynomial (Fin 2) K) FK G hG.isLisse γ) =
        (redGL Λ r γ : Matrix d d Λ)) :
    Larsen.M4 (redGL L r).range ≤ 3 := by
  subst hGe
  have eb := EtCupB.auxDualU p Fq K Λ ψ l hl hlp m hm hΛ' F hF hFr N 3 r0 hN he hpN hψ hFb hK hRG
  have hA := momentA_reduction Fq K Λ ψ p l hl m hΛ' F N 3 hF hN he hpN hψ hFb r0 hK hRG iV hV1 hV2 hV 4
  rw [range_eq_two K h2 iV hV1 hV2 hV] at hA
  exact M4_le_three K p l hl m (Lisse2D.smul_eq_zero_of_cast hΛ') Fq ψ FK h2 hG (hG.dual.of_iso eb.symm) eb F eF N
    hA hD hsur hc hkill hker hB b r hσ

end RamanujanPetersson.MomentB

end

end


