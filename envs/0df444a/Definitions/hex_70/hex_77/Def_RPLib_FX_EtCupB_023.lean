-- Prove2me | Definitions.hex_70.hex_77.Def_RPLib_FX_EtCupB_023
-- name    : RPLib_FX_EtCupB_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T11:03:08.343223+00:00
-- url     : https://prove2.me/theorems/707734aa-4aff-57d8-bbb1-fd852fe38f12
-- title:
--   Duality for the cup pairing on the affine line, library file 023
-- statement:
--   File 023 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_InfC3`: S4-EtH2-C phase T (InfC3): inflation from `I∞` onto `H¹(II, M)`
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_HcF`: S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_51.hex_8a.Def_RPLib_FX_EtCupB_003
import Definitions.hex_b2.hex_98.Def_RPLib_FX_EtCupB_009
import Definitions.hex_8d.hex_2a.Def_RPLib_FX_EtCupB_012
import Definitions.hex_0e.hex_de.Def_RPLib_FX_EtCupB_015
import Definitions.hex_08.hex_ec.Def_RPLib_FX_EtCupB_017
import Definitions.hex_42.hex_8d.Def_RPLib_FX_EtCupB_018
import Definitions.hex_5a.hex_ab.Def_RPLib_FX_EtCupB_020

/-!
# Duality for the cup pairing on the affine line, library file 023

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_InfC3`: S4-EtH2-C phase T (InfC3): inflation from `I∞` onto `H¹(II, M)`
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_HcF`: S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_InfC1 =====
section

/-!
# S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`

`∞`-chart, `Q := PP k[X] t∞`, finite Galois levels `L` of `Ω / κ0`:
* `fL L = rst_L ∘ conjK` and `fL_mem_inertia` (`II` lands in the inertia group of `Q_L`);
* `phiL L : II →* inertia(Q_L)`, `KL L := ker(II → inertia(Q_L) ⧸ G_1)`, **`isCyclic_KL`** (`II ⧸ KL L` cyclic),
  `mem_KL_iff`, **`KL_mono`** (`L₁ ≤ L₂ → KL L₂ ≤ KL L₁`);
* `pw_le_II`, `exists_pw_of_mem_W` (wild decomposition) and **`exists_level`** (open `V` contains `ker fL` for some `L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

theorem isCyclic_KL (L : FL k) : IsCyclic (GenPt.II k[X] (tInf k) ⧸ KL k L) := by
  have hinj := QuotientGroup.kerLift_injective ((QuotientGroup.mk' (WL k L)).comp (phiL k L))
  have := isCyclic_inertia_quot k (h0I k) (hkI k) L
  exact (MonoidHom.ofInjective hinj).isCyclic.2 inferInstance

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfC2 =====
section

/-!
# S4-EtH2-C phase T (InfC2): the tame step at `∞`

* `map_II_psiInf`: `ψ∞(II) = I∞` (`map_II_eq_inertP1`); `psiII : II →* I∞`, surjective and continuous;
* **`hT_inf`**: for `n ∈ II` with `ψ∞ n = 1` and every open `V ≤ Gal(η̄)`, some power `n ^ u` (`u` prime to `l`) is
  `v · π` with `v ∈ V`, `π ∈ Pw` (finite level `L`, `a = v_l |D_L|`, tame character `θ` of order `l ^ a` on `I∞`
  pulled back to `II`, `tame_pow_mem` at the level `L ⊔ L''` of `θ ∘ ψ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W Polynomial

section Psi

end Psi

section Tame

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

include p Fq in
/-- **The tame step at `∞`.** -/
theorem hT_inf {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) {Λ : Type} [CommRing Λ] {m : ℕ}
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) {n : GenPt.II k[X] (tInf k)} (hn : psiInf k FK n = 1)
    (V : Subgroup (Gal (GenBr.genPt k[X]))) (hV : IsOpen (V : Set (Gal (GenBr.genPt k[X])))) :
    ∃ u : ℕ, IsUnit (u : Λ) ∧ ∃ v ∈ V, ∃ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k),
      (n : Gal (GenBr.genPt k[X])) ^ u = v * π := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  obtain ⟨L, hL⟩ := exists_level k V hV
  have hc0 : Nat.card (DL k L) ≠ 0 := Nat.card_pos.ne'
  have : NeZero (l ^ (Nat.card (DL k L)).factorization l) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨θ, hθs, hθc⟩ := exists_tameChar_inertP1 p Fq k FK
    (cast_pow_ne_zero_RF p Fq hl hlp ((Nat.card (DL k L)).factorization l))
  let χ := θ.comp (psiII k FK)
  obtain ⟨L'', hL''⟩ := exists_level_of_isLocallyConstant k χ (hθc.comp_continuous (continuous_psiII k FK))
  have := isCyclic_KL k (L ⊔ L'')
  have hχn : χ n = 1 := by
    show θ (psiII k FK n) = 1
    have : psiII k FK n = 1 := Subtype.ext hn
    rw [this, map_one]
  have hW := tame_pow_mem (phiL k L) (WL k L) (KL k (L ⊔ L''))
    ((KL_mono k (p := p) le_sup_left).trans (KL_le_comap k L)) χ (hθs.comp (psiII_surjective k FK))
    (KL_le_ker_chi p k hl hlp χ hL'' le_sup_right) hχn (u := ordCompl[l] (Nat.card (DL k L)))
    (dvd_of_eq (Nat.ordProj_mul_ordCompl_eq_self _ l).symm)
  have hW' : fL k L ((n : Gal (GenBr.genPt k[X])) ^ ordCompl[l] (Nat.card (DL k L))) ∈
      AbsWild.W k (h0I k) (hkI k) L :=
    (AbsWild.mem_W_iff k (h0I k) (hkI k) L _).2 hW
  obtain ⟨π, hπ, hfπ⟩ := exists_pw_of_mem_W k (p := p) L hW'
  refine ⟨ordCompl[l] (Nat.card (DL k L)), AbsWild.isUnit_natCast_of_not_dvd hl hΛ (Nat.not_dvd_ordCompl hl hc0),
    (n : Gal (GenBr.genPt k[X])) ^ ordCompl[l] (Nat.card (DL k L)) * π⁻¹, hL _ ?_, π, hπ,
    (inv_mul_cancel_right _ _).symm⟩
  rw [map_mul, map_inv, hfπ, mul_inv_cancel]

end Tame

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfC3 =====
section

/-!
# S4-EtH2-C phase T (InfC3): inflation from `I∞` onto `H¹(II, M)`

* **`inf_desc`**: for a representation `ρ` of `π₁(A¹)` with open kernel on a `Λ`-module (`l ^ m = 0` in `Λ`,
  `l ≠ p`), every locally constant 1-cocycle `c` of `II` (acting through `ψ∞`) is inflated from a locally constant
  1-cocycle `c̄` of `I∞`: `c σ = c̄ (ψ∞ σ)`. (Tame vanishing `z1_eq_zero_of_tame` on `ker ψ∞ ∩ II` with `P = Pw`,
  `hT_inf`; descent `exists_desc` along `ψ∞` with `II` closed.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

include p Fq in
/-- **Inflation `H¹(I∞, M) ↠ H¹(II, M)` (cocycle level).** -/
theorem inf_desc {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 k[X] FK) M) (hρ : IsOpen (ρ.ker : Set (Pi1 k[X] FK)))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    {c : GenPt.II k[X] (tInf k) → M} (hc : c ∈ Z1 (ρ.comp (psiInf k FK)) (GenPt.II k[X] (tInf k))) :
    ∃ cb ∈ Z1 ρ (inertP1 FK (chartA1 k) (P1.infPt k)), ∀ σ, c σ = cb (psiII k FK σ) := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  have hcc : ∀ g h : GenPt.II k[X] (tInf k), c (g * h) = c g + ρ (psiInf k FK g) (c h) := hc.2
  have hρ' : IsOpen (((ρ.comp (psiInf k FK)).ker : Subgroup (Gal (GenBr.genPt k[X]))) :
      Set (Gal (GenBr.genPt k[X]))) := by
    rw [← MonoidHom.comap_ker]
    exact hρ.preimage (continuous_psiInf k FK)
  have hker : ∀ n : GenPt.II k[X] (tInf k), psiInf k FK n = 1 → c n = 0 := fun n hn =>
    z1_eq_zero_of_tame (ρ.comp (psiInf k FK)) (GenPt.II k[X] (tInf k)) hc hρ'
      (AbsWild.Pw k[X] k (h0I k) (hkI k)) (pw_le_II k)
      (AbsWild.proUnit_pw k[X] k (h0I k) (hkI k) (p := p) Λ hl hlp hΛ)
      (by rw [MonoidHom.comp_apply, hn, map_one])
      (fun V hV _ => hT_inf p Fq k FK hl hlp hΛ hn V hV)
  have hfib : ∀ σ τ : GenPt.II k[X] (tInf k), psiInf k FK σ = psiInf k FK τ → c σ = c τ := by
    intro σ τ h
    have hn : psiInf k FK ((τ⁻¹ * σ : GenPt.II k[X] (tInf k)) : Gal (GenBr.genPt k[X])) = 1 := by
      show psiInf k FK ((τ : Gal (GenBr.genPt k[X]))⁻¹ * σ) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    rw [← mul_inv_cancel_left τ σ, hcc, hker _ hn, map_zero, add_zero]
  obtain ⟨cb0, hcb0, hcb0e⟩ := exists_desc (GenPt.II k[X] (tInf k)) (isClosed_II k[X] (tInf k))
    (psiInf k FK) (continuous_psiInf k FK) hc.1 hfib
  have hmem : ∀ τ : inertP1 FK (chartA1 k) (P1.infPt k),
      (τ : Pi1 k[X] FK) ∈ (GenPt.II k[X] (tInf k)).map (psiInf k FK) := fun τ => by
    rw [map_II_psiInf k FK]
    exact τ.2
  let cb : inertP1 FK (chartA1 k) (P1.infPt k) → M := fun τ => cb0 ⟨τ, hmem τ⟩
  have hcbe : ∀ σ, cb (psiII k FK σ) = c σ := fun σ => hcb0e σ
  refine ⟨cb, ⟨hcb0.comp_continuous (continuous_subtype_val.subtype_mk _), fun a b => ?_⟩, fun σ => (hcbe σ).symm⟩
  obtain ⟨σ, rfl⟩ := psiII_surjective k FK a
  obtain ⟨τ, rfl⟩ := psiII_surjective k FK b
  rw [← map_mul, hcbe, hcbe, hcbe, hcc, coe_psiII]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrK =====
section

/-!
# S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`

* `repEquiv ρ g`: `ρ g` as a linear equivalence;
* `PP_tInf_comap`: `PP(t∞)` lies over `t∞`;
* `exists_inj_conj`: `H¹(stab Q) ↪ H¹(II(t∞))` (conjugation by `g` with `g Q = PP`);
* `exists_inj_gen`: `H¹(II, (j∞* G|U∞)_η̄) ↪ H¹(II, ρ_G ∘ ψ∞)` (`GenTr.genIso`);
* `exists_inj_inf`: `H¹(II, ρ ∘ ψ∞) ↪ H¹(I∞, ρ)` (`inf_desc`);
* `exists_inj_bd`: `H¹(I∞, ρ) ↪ H1K ρ ⊤ I` (one boundary point);
* **`exists_inj_K`**: the composite.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Gen

end Gen

variable (k : Type) [Field k] [IsAlgClosed k]

variable (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

variable (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k]

include p Fq in
/-- **Inflation step**: `H¹(II, ρ ∘ ψ∞) ↪ H¹(I∞, ρ)` (`inf_desc`). -/
theorem exists_inj_inf {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 k[X] FK) M) (hρ : IsOpen (ρ.ker : Set (Pi1 k[X] FK)))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ∃ F : H1 (ρ.comp (psiInf k FK)) (GenPt.II k[X] (tInf k)) →
      H1 ρ (inertP1 FK (chartA1 k) (P1.infPt k)), Function.Injective F :=
  exists_inj_H1 _ _ _ _ (psiII k FK) (LinearEquiv.refl Λ M) (fun _ _ => rfl) fun c hc => by
    obtain ⟨cb, hcb, h⟩ := inf_desc p Fq k FK ρ hρ hl hlp hΛ hc
    exact ⟨cb, hcb, fun σ => (h σ).symm⟩

include p Fq in
/-- **FL (e), base part**: for `Q` over `t∞`, `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K(ρ_G)`. -/
theorem exists_inj_K {Λ : Type} [CommRing Λ] (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hρ : IsOpen ((EssSurj.fibRep k[X] FK G hG).ker : Set (Pi1 k[X] FK)))
    (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime] (hQt : OverInf k Q)
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ∃ F : H1 (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X])) (stabQ k[X] Q) →
      H1K (EssSurj.fibRep k[X] FK G hG) ⊤
        (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ,
      Function.Injective F := by
  obtain ⟨F1, h1⟩ := exists_inj_conj k Q hQt
    (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X]))
  obtain ⟨F2, h2⟩ := exists_inj_gen k FK G hG
  obtain ⟨F3, h3⟩ := exists_inj_inf k FK p Fq (EssSurj.fibRep k[X] FK G hG) hρ hl hlp hΛ
  obtain ⟨F4, h4⟩ := exists_inj_bd k FK (EssSurj.fibRep k[X] FK G hG) hρ
  exact ⟨F4 ∘ F3 ∘ F2 ∘ F1, h4.comp (h3.comp (h2.comp h1))⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin2 =====
section

/-!
# S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`

`II = GenPt.II k[X] t∞` (absolute inertia at `∞`), `ρ` a representation of `Gal(genPt k[X])` with open kernel on a
finite `M`, `Λ` killed by `l ^ m` (`l ≠ p`).
* `exists_level_z1`: a cocycle vanishes on `ker f_L` for some level `L`;
* `z1_KL_eq_zero`: a cocycle vanishing on `Pw` vanishes on `K_{L'}` for all large `L'`;
* `exists_rep_pw`: every class has a representative vanishing on `Pw` (`exists_cobdry_pro`, `proUnit_pw`);
* **`finite_H1II`** / **`card_H1II_le`** (pigeonhole: on a common level `L`, `c ↦ c(g_L)` is injective, `g_L`
  a generator of the cyclic `II ⧸ K_L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh Polynomial

variable (k : Type) [Field k] [IsAlgClosed k] {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ (Gal (GenBr.genPt k[X])) M)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

include p in
/-- **Pigeonhole**: any finite set of classes of `H¹(II, M)` has at most `|M|` elements. -/
theorem card_finset_H1II_le [Fintype M] (hρ : IsOpen (ρ.ker : Set (Gal (GenBr.genPt k[X])))) {l m : ℕ}
    (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (F : Finset (H1 ρ (GenPt.II k[X] (tInf k)))) : F.card ≤ Fintype.card M := by
  choose rep hrep hpw using exists_rep_pw k ρ (p := p) hρ hl hlp hΛ
  choose lev hlev using fun x => z1_KL_eq_zero k ρ (p := p) (rep x).2 (hpw x)
  have := isCyclic_KL k (F.sup lev)
  obtain ⟨g', hg'⟩ := IsCyclic.exists_generator (α := GenPt.II k[X] (tInf k) ⧸ KL k (F.sup lev))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g'
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x => (rep x : GenPt.II k[X] (tInf k) → M) g)
    (by intro a _; exact Finset.mem_univ _) ?_
  intro x hx y hy hxy
  have hd : ∀ z, (rep x : GenPt.II k[X] (tInf k) → M) z - (rep y : GenPt.II k[X] (tInf k) → M) z = 0 :=
    z1_eq_zero_of_gen ρ _ (rep x - rep y).2 (KL k (F.sup lev)) g hg'
      (fun z hz => by
        show (rep x : GenPt.II k[X] (tInf k) → M) z - (rep y : GenPt.II k[X] (tInf k) → M) z = 0
        rw [hlev x _ (Finset.le_sup hx) z hz, hlev y _ (Finset.le_sup hy) z hz, sub_self])
      (by
        show (rep x : GenPt.II k[X] (tInf k) → M) g - (rep y : GenPt.II k[X] (tInf k) → M) g = 0
        exact sub_eq_zero.2 hxy)
  have he : rep x = rep y := Subtype.ext (funext fun z => sub_eq_zero.1 (hd z))
  rw [← hrep x, ← hrep y, he]

include p in
/-- **F7 (II side)**: `H¹(II, M)` is finite with `|H¹(II, M)| ≤ |M|`. -/
theorem finite_H1II [Finite M] (hρ : IsOpen (ρ.ker : Set (Gal (GenBr.genPt k[X])))) {l m : ℕ}
    (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Finite (H1 ρ (GenPt.II k[X] (tInf k))) ∧ Nat.card (H1 ρ (GenPt.II k[X] (tInf k))) ≤ Nat.card M := by
  have := Fintype.ofFinite M
  have hfin : Finite (H1 ρ (GenPt.II k[X] (tInf k))) := by
    by_contra hinf
    have hinf' : Infinite (H1 ρ (GenPt.II k[X] (tInf k))) := not_finite_iff_infinite.1 hinf
    obtain ⟨F, hF⟩ := @Infinite.exists_subset_card_eq _ hinf' (Fintype.card M + 1)
    have := card_finset_H1II_le k ρ (p := p) hρ hl hlp hΛ F
    omega
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite (H1 ρ (GenPt.II k[X] (tInf k)))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact card_finset_H1II_le k ρ (p := p) hρ hl hlp hΛ _

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin3 =====
section

/-!
# S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite

* `h1KFun : H1K → Π_s H¹(Γ ⊓ I s)` is injective (`h1KFun_injective`), so `H1K` is finite when `S` and the local
  `H¹` are (`finite_H1K_of`);
* `h1Pull`: along a continuous surjective compatible `f : A₁ →* A₂`, `H¹(A₂) ↪ H¹(A₁)` (`finite_H1_of_pull`);
* **`finite_H1K_A1`**: for `ρ` of `π₁(A¹)` with open kernel on a finite `M` (`Λ` killed by `l ^ m`, `l ≠ p`),
  `H1K ρ ⊤ (I∞)` is finite (pull back to `II` along `ψ∞`, `finite_H1II`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx Polynomial

section Gen

end Gen

section Pull

end Pull

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
/-- **F7**: `H1K` of `A¹` at `∞` is finite. -/
theorem finite_H1K_A1 [Finite M] (ρ : Representation Λ (Pi1 k[X] FK) M)
    (hρ : IsOpen (ρ.ker : Set (Pi1 k[X] FK))) {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Finite (H1K ρ ⊤ (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ) := by
  have hρ' : IsOpen ((ρ.comp (psiInf k FK)).ker : Set (Gal (GenBr.genPt k[X]))) :=
    hρ.preimage (continuous_psiInf k FK)
  have := (finite_H1II k (ρ.comp (psiInf k FK)) (p := p) hρ' hl hlp hΛ).1
  refine finite_H1K_of ρ ⊤ _ hρ fun b => ?_
  exact finite_H1_of_pull (ρ.comp (psiInf k FK)) ρ (psiIIb k FK b) (continuous_psiIIb k FK b)
    (fun _ => rfl) (psiIIb_surjective k FK b)

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcF =====
section

/-!
# S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse

`Γ(P¹, R¹ j_* G)` is finite (`card_R1_le` + `exists_inj_K`), `δ : Γ(P¹, R¹ j_* G) ↠ H²(P¹, j_* G)` is onto
(`delta2_surjective`, `H²(A¹, G) = 0`), and `H²_c(A¹, G) ≃ H²(P¹, j_* G)` (`P1.hcPushEquiv`). **`finite_hc2`**.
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

include p Fq FK in
/-- **`H²_c(A¹, G)` is finite** for `G` lisse. -/
theorem finite_hc2 (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Finite ((A1.cpt k).Hc Λ Set.univ G 2) := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  have : Fact l.Prime := ⟨hl⟩
  have hl' := cast_l_ne_zero p Fq k hl hlp
  have : Module.Finite Λ (stalk Λ G (GenBr.genPt k[X])) := hG.finite_stalkF _
  have : Finite (stalk Λ G (GenBr.genPt k[X])) := Module.finite_of_finite Λ
  have hρ := EssSurj.isOpen_ker_fibRep k[X] FK G hG
  have hfin := finite_H1K_A1 k FK p (EssSurj.fibRep k[X] FK G hG) hρ hl hlp hΛ
  obtain ⟨hfinR, -⟩ := card_R1_le k G hG
    (T := H1K (EssSurj.fibRep k[X] FK G hG) ⊤
      (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ)
    (fun Q _ hQ => exists_inj_K k FK p Fq G hG hρ Q hQ hl hlp hΛ)
  have h2 := EtArtinVan.Lisse.H_two_eq_zero_of_lisse Fq k l hl' m hΛ G hG
  have := LerayG.pzm (pullAdj (chartA1 k) Λ)
  have hs := LerayG.delta2_surjective (pullAdj (chartA1 k) Λ) (pullConst Λ (chartA1 k) (ModuleCat.of Λ Λ)) G h2
  have : Finite (H Λ ((push (chartA1 k) Λ).obj G) 2) := Finite.of_surjective _ hs
  exact Finite.of_equiv _
    (CurveHn.P1.hcPushEquiv (chartA1 k) (CurveHn.P1.genPt_mem_range (j := chartA1 k)) G 0).toEquiv.symm

end RamanujanPetersson.EtH2C

end

end


