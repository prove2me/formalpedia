-- Prove2me | Definitions.hex_a4.hex_65.Def_RPLib_FX_EtCupB_025
-- name    : RPLib_FX_EtCupB_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T11:38:32.050826+00:00
-- url     : https://prove2.me/theorems/a4653866-3055-5e94-8cf5-645583f4ea62
-- title:
--   Duality for the cup pairing on the affine line, library file 025
-- statement:
--   File 025 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_Bd`: S4-EtH2-C count: `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K|`
--   * `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
--   * `S4.Def_RP_EtH2C_IsoC`: S4-EtH2-C (S, part 5c): **`H2cCoinv : H²_c(A¹, G) ≃ₗ (G_η̄)_{π₁}`** for arithmetic lisse `G`
--   * `S4.Def_RP_EtH2C_IsoN2`: S4-EtH2-C (S, part 6b): **`c_G` and `H2cCoinv` are natural in `G`**
--   * `S4.Def_RP_EtCupB_Coi`: S4-EtCup-B, file 2: `c_G : H²_c(A¹, G) → (G_η̄)_{π₁}` is bijective for **every** lisse `G`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_70.hex_77.Def_RPLib_FX_EtCupB_023
import Definitions.hex_8e.hex_16.Def_RPLib_FX_EtCupB_024

/-!
# Duality for the cup pairing on the affine line, library file 025

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_Bd`: S4-EtH2-C count: `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K|`
* `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
* `S4.Def_RP_EtH2C_IsoC`: S4-EtH2-C (S, part 5c): **`H2cCoinv : H²_c(A¹, G) ≃ₗ (G_η̄)_{π₁}`** for arithmetic lisse `G`
* `S4.Def_RP_EtH2C_IsoN2`: S4-EtH2-C (S, part 6b): **`c_G` and `H2cCoinv` are natural in `G`**
* `S4.Def_RP_EtCupB_Coi`: S4-EtCup-B, file 2: `c_G : H²_c(A¹, G) → (G_η̄)_{π₁}` is bijective for **every** lisse `G`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_Bd =====
section

/-!
# S4-EtH2-C count: `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K|`

`j = chartA1 k`, `G` lisse on `A¹` with finite `Λ` (killed by `l ^ m`, `l ≠ p`), `ρ_G = fibRep G` with open kernel.
**`card_V_le`**: the sandwich `|Γ(R1)| = |V|·|im|`, `|im| = |H¹/H¹_par|` (`card_im_eq`, `card_H1_quot`),
`|H1K| = |H2K|·|H¹/H¹_par|` (`card_H1K`), `|Γ(R1)| ≤ |H1K|` (`card_R1_le` + `exists_inj_K`), `H1K` finite.
**`card_hc2_le_H2K`** (with E2 `card_hc2_le_V`): `|H²_c(A¹, G)| ≤ |H2K(ρ_G)|`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

include p Fq in
/-- **Count**: `Γ(P¹, R¹ j_* G) / im` is finite with `|Γ(P¹, R¹ j_* G) / im| ≤ |H2K(ρ_G)|`. -/
theorem card_V_le (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hρ : IsOpen ((EssSurj.fibRep k[X] FK G hG).ker : Set (Pi1 k[X] FK)))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Finite ((unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ⧸
      (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range) ∧
    Nat.card ((unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ⧸
      (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range) ≤
    Nat.card (H2K (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ) := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  have : Module.Finite Λ (stalk Λ G (GenBr.genPt k[X])) := hG.finite_stalkF _
  have : Finite (stalk Λ G (GenBr.genPt k[X])) := Module.finite_of_finite Λ
  have hfin := finite_H1K_A1 k FK p (EssSurj.fibRep k[X] FK G hG) hρ hl hlp hΛ
  obtain ⟨hfinR, hFL⟩ := card_R1_le k G hG
    (T := H1K (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ)
    (fun Q _ hQ => exists_inj_K k FK p Fq G hG hρ Q hQ hl hlp hΛ)
  have h0 : 0 < Nat.card (H1K (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ) := Nat.card_pos
  rw [card_H1K] at hFL h0
  have hpos : 0 < Nat.card (H1 (EssSurj.fibRep k[X] FK G hG) ⊤ ⧸ H1par (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1)) :=
    Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at h0
      exact lt_irrefl 0 h0
  have hcross : Nat.card (Abelian.Ext (unitSh Λ (A1 k)) G 1 ⧸ (rP (chartA1 k) G).range) =
      Nat.card (H Λ G 1 ⧸ (ParInj.resPush (chartA1 k) G).range) := rfl
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range,
    card_im_eq (chartA1 k) G, hcross, card_H1_quot (chartA1 k) FK hG] at hFL
  exact ⟨inferInstance, Nat.le_of_mul_le_mul_right hFL hpos⟩

include p Fq in
/-- **E2 + count**: `|H²_c(A¹, G)| ≤ |H2K(ρ_G)|` for `G` lisse on `A¹`. -/
theorem card_hc2_le_H2K (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hρ : IsOpen ((EssSurj.fibRep k[X] FK G hG).ker : Set (Pi1 k[X] FK)))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Nat.card ((A1.cpt k).Hc Λ Set.univ G 2) ≤
      Nat.card (H2K (EssSurj.fibRep k[X] FK G hG) ⊤
        (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ) := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  have : Fact l.Prime := ⟨hl⟩
  have hl' : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h).symm
  obtain ⟨hfin, hle⟩ := card_V_le p Fq k FK G hG hρ hl hlp hΛ
  exact (card_hc2_le_V Fq k l hl' m hΛ G hG).trans hle

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Up =====
section

/-!
# S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`

`G` lisse on `A¹_k` (`k` algebraically closed over `𝔽_q`) with `fibRep G = ρ ∘ φ` for a representation `ρ` of
`π₁(R_fin, 𝔽_q(T))` on the stalk with open kernel. **`card_hc2_le_coinv`**: `|H²_c(A¹, G)| ≤ |Coinvariants ρ_G|`.
Chain: `card_hc2_le_H2K` (E2 + count), `card_H2K_congr`, `card_h2K_A1_le` (K3), `card_coinv_top`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh
  RamanujanPetersson.Places

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

/-- **(I)** `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for `G` lisse on `A¹` with `ρ_G = ρ ∘ φ`. -/
theorem card_hc2_le_coinv (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (stalk Λ G (GenBr.genPt k[X])))
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))))
    (hρG : EssSurj.fibRep k[X] FK G hG = ρ.comp (phiG p Fq k FK))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Nat.card ((A1.cpt k).Hc Λ Set.univ G 2) ≤
      Nat.card (Representation.Coinvariants (EssSurj.fibRep k[X] FK G hG)) := by
  have : Fact l.Prime := ⟨hl⟩
  have : Module.Finite Λ (stalk Λ G (GenBr.genPt k[X])) := hG.finite_stalkF _
  have : Finite (stalk Λ G (GenBr.genPt k[X])) := Module.finite_of_finite Λ
  have hρ' : IsOpen ((ρ.comp (phiG p Fq k FK)).ker : Set (Pi1 k[X] FK)) := by
    have h := hρ.preimage (continuous_rA1 p Fq k FK)
    convert h using 1
    ext σ
    simp [MonoidHom.mem_ker, phiG_apply]
  have hρF : IsOpen ((EssSurj.fibRep k[X] FK G hG).ker : Set (Pi1 k[X] FK)) := by
    rw [hρG]
    exact hρ'
  have hlq : ¬ l ∣ Fintype.card Fq := by
    obtain ⟨e, -, hq⟩ := FiniteField.card Fq p
    rw [hq]
    intro hd
    exact hlp ((Nat.prime_dvd_prime_iff_eq hl (Fact.out : p.Prime)).1 (hl.dvd_of_dvd_pow hd))
  have h1 := card_hc2_le_H2K p Fq k FK G hG hρF hl hlp hΛ
  rw [card_H2K_congr hρG _ _ hρF hρ'] at h1
  have h2 := card_h2K_A1_le p Fq k FK ρ hρ hρ' l hlq m hΛ
  have h3 := card_coinv_top (ρ.comp (phiG p Fq k FK))
  rw [hρG]
  exact h1.trans (h2.trans h3.le)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoC =====
section

/-!
# S4-EtH2-C (S, part 5c): **`H2cCoinv : H²_c(A¹, G) ≃ₗ (G_η̄)_{π₁}`** for arithmetic lisse `G`

`cG` is onto (`cG_surjective`) and `|H²_c(A¹, G)| ≤ |(G_η̄)_{π₁}|` (`card_hc2_le_coinv`), both finite
(`finite_hc2`): `cG_bijective`, and `H2cCoinv := LinearEquiv.ofBijective cG _`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh RamanujanPetersson.Places
  RamanujanPetersson.EtArithA

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

theorem cG_bijective (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (stalk Λ G (GenBr.genPt k[X])))
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))))
    (hρG : EssSurj.fibRep k[X] FK G hG = ρ.comp (phiG p Fq k FK))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    haveI : Fact l.Prime := ⟨hl⟩
    Function.Bijective (cG k FK G hG (cast_l_ne_zero p Fq k hl hlp) hm hΛ) := by
  have : Fact l.Prime := ⟨hl⟩
  have := finite_hc2 p Fq k FK G hG hl hlp hΛ
  exact (cG_surjective k FK G hG _ hm hΛ).bijective_of_nat_card_le
    (card_hc2_le_coinv p Fq k FK G hG ρ hρ hρG hl hlp hΛ)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoN2 =====
section

/-!
# S4-EtH2-C (S, part 6b): **`c_G` and `H2cCoinv` are natural in `G`**

For `φ : G ⟶ G'` between lisse sheaves on `A¹_k`: `c_{G'} ∘ H²_c(φ) = φ_* ∘ c_G` (`cG_natural`), from
`qG_natural`, functoriality of `H²_c` (`hcMapU_comp`), `hc2Equiv_map` and the naturality of the Eilenberg-Watts
map (`HcFun.iota_natural`); hence the same for `H2cCoinv` (`H2cCoinv_natural`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh RamanujanPetersson.Places
  RamanujanPetersson.EtArithA

section Geo

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

variable [Finite Λ]

/-- **`c_G` is natural in `G`**: `c_{G'}(H²_c(φ) x) = φ_*(c_G x)`. -/
theorem cG_natural {G G' : EtSh Λ (A1 k)} (hG : IsLisse Λ G) (hG' : IsLisse Λ G') (φ : G ⟶ G') {l m : ℕ}
    [Fact l.Prime] (hl : (l : k) ≠ 0) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (x : (A1.cpt k).Hc Λ Set.univ G 2) :
    cG k FK G' hG' hl hm hΛ (hcMapU Λ (A1.cpt k) φ 2 x) =
      (coinvMapG k FK hG hG' φ).hom (cG k FK G hG hl hm hΛ x) := by
  have := finite_coinvG k FK G hG
  have := finite_coinvG k FK G' hG'
  have e1 : hcMapU Λ (A1.cpt k) (qG k FK G hG) 2 x = hc2Equiv k (h3_A1 k hl hΛ) (coinvG k FK G hG)
      (HcFun.iotaEquiv (hc2Fun k (h3_A1 k hl hΛ)) (trA1 k hl hm hΛ) (coinvG k FK G hG)
        (cG k FK G hG hl hm hΛ x)) := by
    rw [cG, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hcMapUL_apply]
  have e2 : hcMapU Λ (A1.cpt k) (qG k FK G' hG') 2 (hcMapU Λ (A1.cpt k) φ 2 x) =
      hcMapU Λ (A1.cpt k) ((cS k Λ).map (coinvMapG k FK hG hG' φ)) 2
        (hcMapU Λ (A1.cpt k) (qG k FK G hG) 2 x) := by
    rw [← hcMapU_comp, ← hcMapU_comp, qG_natural]
  rw [cG, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, hcMapUL_apply,
    e2, e1, ← hc2Equiv_map, LinearEquiv.symm_apply_apply, HcFun.iotaEquiv_apply, HcFun.iota_natural,
    ← HcFun.iotaEquiv_apply, LinearEquiv.symm_apply_apply]

end Geo

section Arith

end Arith

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_Coi =====
section

/-!
# S4-EtCup-B, file 2: `c_G : H²_c(A¹, G) → (G_η̄)_{π₁}` is bijective for **every** lisse `G`

`EtH2C.cG_bijective` needs an arithmetic structure on `G`. **`exists_arith_retract`**: every lisse `G` on `A¹_k`
is a retract (`a ≫ b = 𝟙`) of a lisse `G₁` whose fibre representation is `ρ ∘ phiG` (`exists_retract` and
`exists_lisse_of_rep`, `EssSurj.full`). With `cG_natural`: **`cG_injective`**, **`cG_bijective'`** for every `G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh RamanujanPetersson.Places
  RamanujanPetersson.EtArithA RamanujanPetersson.EtH2C GenBr TorSec

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

/-- **`c_G` is injective for every lisse `G`.** -/
theorem cG_injective (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    haveI : Fact l.Prime := ⟨hl⟩
    Function.Injective (cG k FK G hG (cast_l_ne_zero p Fq k hl hlp) hm hΛ) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨G₁, hG₁, ρ, a, b, hρ, hρG, hab⟩ := exists_arith_retract p Fq k FK G hG
  intro x y hxy
  have h1 : hcMapU Λ (A1.cpt k) a 2 x = hcMapU Λ (A1.cpt k) a 2 y :=
    (cG_bijective p Fq k FK G₁ hG₁ ρ hρ hρG hl hlp hm hΛ).1 (by
      rw [cG_natural k FK hG hG₁ a, cG_natural k FK hG hG₁ a, hxy])
  have h2 := congrArg (hcMapU Λ (A1.cpt k) b 2) h1
  rwa [← hcMapU_comp, ← hcMapU_comp, hab, hcMapU_id, hcMapU_id] at h2

/-- **`c_G` is bijective for every lisse `G`** (no arithmetic structure). -/
theorem cG_bijective' (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    haveI : Fact l.Prime := ⟨hl⟩
    Function.Bijective (cG k FK G hG (cast_l_ne_zero p Fq k hl hlp) hm hΛ) :=
  haveI : Fact l.Prime := ⟨hl⟩
  ⟨cG_injective p Fq k FK G hG hl hlp hm hΛ, cG_surjective k FK G hG _ hm hΛ⟩

end RamanujanPetersson.EtCupB

end

end


