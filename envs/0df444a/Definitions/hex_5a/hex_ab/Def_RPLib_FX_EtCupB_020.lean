-- Prove2me | Definitions.hex_5a.hex_ab.Def_RPLib_FX_EtCupB_020
-- name    : RPLib_FX_EtCupB_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T10:36:35.470786+00:00
-- url     : https://prove2.me/theorems/5aabee11-5c2c-5297-9e21-af85f0d8a55a
-- title:
--   Duality for the cup pairing on the affine line, library file 020
-- statement:
--   File 020 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_IsoB`: S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`
--   * `S4.Def_RP_EtH2C_ImB`: S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`
--   * `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_1d.hex_c9.Def_RPLib_FX_EtCupB_016

/-!
# Duality for the cup pairing on the affine line, library file 020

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
* `S4.Def_RP_EtH2C_IsoB`: S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`
* `S4.Def_RP_EtH2C_ImB`: S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`
* `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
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

variable {p : ℕ} [Fact p.Prime] [CharP k p]

include p in
theorem KL_mono {L₁ L₂ : FL k} (h : L₁ ≤ L₂) : KL k L₂ ≤ KL k L₁ := by
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  intro σ hσ
  rw [mem_KL_iff] at hσ ⊢
  obtain ⟨b, hb⟩ := AbsWild.exists_pow_eq_one_of_mem_W k (h0I k) (hkI k) L₂ (p := p) hσ
  refine AbsWild.mem_W_of_pow k (h0I k) (hkI k) L₁ (p := p) (fL_mem_inertia k σ.2 L₁) (a := b) ?_
  have h2 : fL k L₂ ((σ : Gal (GenBr.genPt k[X])) ^ (p ^ b)) = fL k L₂ 1 := by
    rw [map_pow, hb, map_one]
  rw [← map_pow, fL_eq_of_le h h2, map_one]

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

/-- A locally constant hom on `II` has an open level. -/
theorem exists_level_of_isLocallyConstant {N : ℕ} (χ : GenPt.II k[X] (tInf k) →* Multiplicative (ZMod N))
    (hχ : IsLocallyConstant χ) : ∃ L : FL k, ∀ x : GenPt.II k[X] (tInf k), fL k L x = 1 → χ x = 1 := by
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hχ.isOpen_fiber 1)
  have h1U : (1 : Gal (GenBr.genPt k[X])) ∈ U := by
    have h : (1 : GenPt.II k[X] (tInf k)) ∈ (Subtype.val ⁻¹' U : Set (GenPt.II k[X] (tInf k))) := by
      rw [hUe]
      exact map_one χ
    exact h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  obtain ⟨L, hL⟩ := exists_level k V.toSubgroup V.isOpen'
  refine ⟨L, fun x hx => ?_⟩
  have h : x ∈ (Subtype.val ⁻¹' U : Set (GenPt.II k[X] (tInf k))) := hV (hL _ hx)
  rw [hUe] at h
  exact h

include p in
/-- A character of order `l ^ a` with an open level kills `Pw`. -/
theorem chi_pw {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) {a : ℕ} [CharP k p]
    (χ : GenPt.II k[X] (tInf k) →* Multiplicative (ZMod (l ^ a))) {L : FL k}
    (hL : ∀ x : GenPt.II k[X] (tInf k), fL k L x = 1 → χ x = 1) {π : Gal (GenBr.genPt k[X])}
    (hπ : π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k)) : χ ⟨π, pw_le_II k hπ⟩ = 1 := by
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  have hW : fL k L π ∈ AbsWild.W k (h0I k) (hkI k) L :=
    (AbsWild.mem_Pw0 k (h0I k) (hkI k)).1 ((AbsWild.mem_Pw k[X] k (h0I k) (hkI k)).1 hπ) L
  obtain ⟨b, hb⟩ := AbsWild.exists_pow_eq_one_of_mem_W k (h0I k) (hkI k) L (p := p) hW
  have h1 : χ ⟨π, pw_le_II k hπ⟩ ^ (p ^ b) = 1 := by
    rw [← map_pow]
    refine hL _ ?_
    show fL k L (π ^ (p ^ b)) = 1
    rw [map_pow, hb]
  have h2 : χ ⟨π, pw_le_II k hπ⟩ ^ (l ^ a) = 1 := by
    rw [← ofAdd_toAdd (χ ⟨π, pw_le_II k hπ⟩), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      ofAdd_zero]
  have hcop : Nat.Coprime (p ^ b) (l ^ a) :=
    Nat.Coprime.pow b a ((Nat.coprime_primes (Fact.out : p.Prime) hl).2 hlp.symm)
  have h3 := (pow_gcd_eq_one (a := χ ⟨π, pw_le_II k hπ⟩)).2 ⟨h1, h2⟩
  rwa [hcop.gcd_eq_one, pow_one] at h3

include p in
/-- Above the level of `χ`, `KL` lies in `ker χ`. -/
theorem KL_le_ker_chi {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) {a : ℕ} [CharP k p]
    (χ : GenPt.II k[X] (tInf k) →* Multiplicative (ZMod (l ^ a))) {L'' : FL k}
    (hL : ∀ x : GenPt.II k[X] (tInf k), fL k L'' x = 1 → χ x = 1) {L' : FL k} (h : L'' ≤ L') :
    KL k L' ≤ χ.ker := by
  intro σ hσ
  rw [mem_KL_iff] at hσ
  obtain ⟨π, hπ, hfπ⟩ := exists_pw_of_mem_W k (p := p) L' hσ
  let π' : GenPt.II k[X] (tInf k) := ⟨π, pw_le_II k hπ⟩
  have hf : fL k L'' π = fL k L'' σ := fL_eq_of_le h hfπ
  have h1 : χ (π'⁻¹ * σ) = 1 := by
    refine hL _ ?_
    show fL k L'' (π⁻¹ * σ) = 1
    rw [map_mul, map_inv, hf, inv_mul_cancel]
  rw [MonoidHom.mem_ker, ← mul_inv_cancel_left π' σ, map_mul, h1, mul_one]
  exact chi_pw p k hl hlp χ hL hπ

end Tame

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoB =====
section

/-!
# S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`

`H²_c(A¹, q_G)` is onto (`q_G` epi, `H³_c = 0`); `cG` composes it with `hc2Equiv` and the Eilenberg-Watts
identification `HcFun.iotaEquiv` (trace `trA1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

section Geo

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

/-- `H²_c(A¹, q_G)` is onto (right exactness of `H²_c`, `q_G` epi). -/
theorem hcMapU_qG_surjective (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) {l m : ℕ} [Fact l.Prime]
    (hl : (l : k) ≠ 0) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Function.Surjective (hcMapU Λ (A1.cpt k) (qG k FK G hG) 2) := by
  have := epi_qG k FK G hG
  have hS : (ShortComplex.mk (kernel.ι (qG k FK G hG)) (qG k FK G hG) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  exact hcMapU_surjective (A1.cpt k) hS 2 (h3_A1 k hl hΛ _)

end Geo

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImB =====
section

/-!
# S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`

* `dUf_surj`: every class is `δ_U` of a section of `Q` (`I` injective), lifted along `flatU`;
* `dUf_eq_zero`: `dUf a = 0` implies `a` factors through `image(j_* I → j_* Q)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem dUf_eq_zero (G : EtSh Λ U) (a : unitSh Λ X ⟶ (push j Λ).obj (LerayG.Qt G)) (h : dUf j G a = 0) :
    ∃ y, Preadditive.rightComp (unitSh Λ X) (Abelian.image.ι (LerayG.pushπ (push j Λ) G)) y = a := by
  obtain ⟨x₂, hx⟩ := Ext.covariant_sequence_exact₃ _ (injPres_shortExact G) _ (zero_add 1) h
  obtain ⟨b', rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
  rw [Ext.mk₀_comp_mk₀] at hx
  have hb' := (Ext.mk₀_bijective _ _).1 hx
  obtain ⟨b, rfl⟩ := flatU_surjective j _ b'
  rw [← flatU_comp] at hb'
  have hb := flatU_injective j _ hb'
  refine ⟨b ≫ Abelian.factorThruImage (LerayG.pushπ (push j Λ) G), ?_⟩
  show (b ≫ Abelian.factorThruImage _) ≫ Abelian.image.ι _ = a
  rw [Category.assoc, Abelian.image.fac]
  exact hb

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImC =====
section

/-!
# S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`

* `rP` = `resPush` on `Ext`; `dUf ∘ ι = rP ∘ δ_X` (`dUf_iota`, from `resPush_deltaA`); `δ_X` is onto (`deltaX_surj`);
* **`card_im_eq`**: `|range(Γ(X, j_* Q) → Γ(X, R¹))| = |Ext¹(Λ_U, G) / range rP|` (generic `card_range_eq_quot`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem dUf_iota (G : EtSh Λ U) (y : unitSh Λ X ⟶ Abelian.image (LerayG.pushπ (push j Λ) G)) :
    dUf j G (Preadditive.rightComp (unitSh Λ X) (Abelian.image.ι (LerayG.pushπ (push j Λ) G)) y) =
      rP j G ((Ext.mk₀ y).comp (LerayG.presA_shortExact (resAdj j Λ) G).extClass (zero_add 1)) :=
  (resPush_deltaA j G y).symm

/-- **F8**: `|im(Γ(X, j_* Q) → Γ(X, R¹ j_* G))| = |Ext¹(Λ_U, G) / range rP|`. -/
theorem card_im_eq (G : EtSh Λ U) :
    Nat.card (Preadditive.rightComp (unitSh Λ X) (cokernel.π (LerayG.pushπ (push j Λ) G))).range =
      Nat.card (Ext (unitSh Λ U) G 1 ⧸ (rP j G).range) :=
  card_range_eq_quot _ (Preadditive.rightComp (unitSh Λ X) (Abelian.image.ι (LerayG.pushπ (push j Λ) G)))
    (dUf j G) (rP j G) (dUf_add j G) (dUf_surj j G)
    (fun e => (deltaX_surj j G e).elim fun y hy => ⟨y, by rw [dUf_iota, hy]⟩)
    (fun y => ⟨_, dUf_iota j G y⟩) (dUf_eq_zero j G) (rightComp_eq_zero_iff j G)

end RamanujanPetersson.EtH2C

end

end


