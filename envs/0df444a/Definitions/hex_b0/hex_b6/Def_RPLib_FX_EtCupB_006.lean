-- Prove2me | Definitions.hex_b0.hex_b6.Def_RPLib_FX_EtCupB_006
-- name    : RPLib_FX_EtCupB_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:11:51.319536+00:00
-- url     : https://prove2.me/theorems/b0b678cf-291e-5360-891b-8479a8878df8
-- title:
--   Duality for the cup pairing on the affine line, library file 006
-- statement:
--   File 006 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcEx`: S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor
--   * `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_Cmn`: S4-EtH2-C FL (b): finitely many germs on one common chart
--   * `S4.Def_RP_EtH2C_FL`: S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`
--   * `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
--   * `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
--   * `S4.Def_RP_EtH2C_HcF`: S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse
--   * `S4.Def_RP_EtCupB_Row`: S4-EtCup-B, file 8 (step C): the one-row isomorphism against a map to an `F₁`-acyclic object
--   * `S4.Def_RP_EtCupB_Brg`: S4-EtCup-B, file 5: the bridge `R^n f_! ⟶ H^n_c` over a point ("Ext vs `R^n fbar_*`")
--   * `S4.Def_RP_EtCupB_Lft`: S4-EtCup-B, file 10 (step D on `P¹`): a map `j_! N₁ ⟶ Q'` killed by `R¹` lifts
--   * `S4.Def_RP_EtCupB_Inj`: S4-EtCup-B, file 32 (steps E + F + G): injectivity of the cup product, general compactification
--   * `S4.Def_RP_EtCupB_InA`: S4-EtCup-B, file 34: injectivity of the cup product on `A¹`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_b5.hex_8c.Def_RPLib_FX_EtCupA_007
import Definitions.hex_77.hex_03.Def_RPLib_FX_Lisse2D_054

/-!
# Duality for the cup pairing on the affine line, library file 006

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_HcEx`: S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor
* `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_Cmn`: S4-EtH2-C FL (b): finitely many germs on one common chart
* `S4.Def_RP_EtH2C_FL`: S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`
* `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
* `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
* `S4.Def_RP_EtH2C_HcF`: S4-EtH2-C: `H²_c(A¹, G)` is finite for `G` lisse
* `S4.Def_RP_EtCupB_Row`: S4-EtCup-B, file 8 (step C): the one-row isomorphism against a map to an `F₁`-acyclic object
* `S4.Def_RP_EtCupB_Brg`: S4-EtCup-B, file 5: the bridge `R^n f_! ⟶ H^n_c` over a point ("Ext vs `R^n fbar_*`")
* `S4.Def_RP_EtCupB_Lft`: S4-EtCup-B, file 10 (step D on `P¹`): a map `j_! N₁ ⟶ Q'` killed by `R¹` lifts
* `S4.Def_RP_EtCupB_Inj`: S4-EtCup-B, file 32 (steps E + F + G): injectivity of the cup product, general compactification
* `S4.Def_RP_EtCupB_InA`: S4-EtCup-B, file 34: injectivity of the cup product on `A¹`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_HcEx =====
section

/-!
# S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor

For a compactification `c` and `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` (S4-EtArith-A):
`hcMapU_id`, `hcMapU_comp`, `hcMapU_zero`, `hcMapU_add`, `hcMapU_sum`.
(The long exact sequence is in `Def_RP_EtH2C_HcLes`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem hcMapU_comp {F G H : EtSh Λ X} (a : F ⟶ G) (b : G ⟶ H) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (a ≫ b) n x = hcMapU Λ c b n (hcMapU Λ c a n x) := by
  rw [hcMapU_apply, hcMapU_apply, hcMapU_apply, ext_comp_mk₀_comp_mk₀, ← Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcLes =====
section

/-!
# S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps

For `S` short exact: `hcMapU_exact₂` (`H^n_c(S.X₁) → H^n_c(S.X₂) → H^n_c(S.X₃)` is exact) and
`hcMapU_surjective` (`H^n_c(S.X₂) → H^n_c(S.X₃)` is onto when `H^{n+1}_c(S.X₁) = 0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- The short complex `S` conjugated by `cut univ ≅ id`. -/
abbrev cutSC (S : ShortComplex (EtSh Λ X)) : ShortComplex (EtSh Λ X) :=
  ShortComplex.mk ((cutUnivIso S.X₁).hom ≫ S.f ≫ (cutUnivIso S.X₂).inv)
    ((cutUnivIso S.X₂).hom ≫ S.g ≫ (cutUnivIso S.X₃).inv) (by simp)

theorem cutSC_shortExact {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) :
    ((cutSC S).map (c.ext Λ)).ShortExact := by
  have e : S ≅ cutSC S := ShortComplex.isoMk (cutUnivIso S.X₁).symm (cutUnivIso S.X₂).symm
    (cutUnivIso S.X₃).symm (by simp) (by simp)
  exact (ShortComplex.shortExact_of_iso e hS).map_of_exact (c.ext Λ)

/-- **Exactness in the middle.** -/
theorem hcMapU_exact₂ {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (n : ℕ)
    (y : c.Hc Λ Set.univ S.X₂ n) (hy : hcMapU Λ c S.g n y = 0) :
    ∃ x : c.Hc Λ Set.univ S.X₁ n, hcMapU Λ c S.f n x = y :=
  Ext.covariant_sequence_exact₂ _ (cutSC_shortExact c hS) y hy

/-- **Right exactness**: `H^n_c(S.X₂) → H^n_c(S.X₃)` is onto when `H^{n+1}_c(S.X₁) = 0`. -/
theorem hcMapU_surjective {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (n : ℕ)
    (h : ∀ e : c.Hc Λ Set.univ S.X₁ (n + 1), e = 0) : Function.Surjective (hcMapU Λ c S.g n) := fun z =>
  Ext.covariant_sequence_exact₃ _ (cutSC_shortExact c hS) z rfl (h _)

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert Polynomial

section Psi

end Psi

section Tame

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem cast_pow_ne_zero_RF {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) (a : ℕ) :
    (((l ^ a : ℕ) : ℕ) : RatFunc Fq) ≠ 0 := by
  have : CharP (RatFunc Fq) p := EtPi1Geo.charP_RF Fq p
  rw [Nat.cast_pow]
  refine pow_ne_zero _ fun h => hlp ?_
  rw [CharP.cast_eq_zero_iff (RatFunc Fq) p] at h
  exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h).symm

end Tame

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert RamanujanPetersson.CurveCoh

section Gen

variable {Λ : Type} [CommRing Λ] {Γ : Type} [Group Γ] {M : Type} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ Γ M)

/-- `ρ g` as a linear equivalence. -/
def repEquiv (g : Γ) : M ≃ₗ[Λ] M :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by
      ext m
      show ρ g (ρ g⁻¹ m) = m
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    (by
      ext m
      show ρ g⁻¹ (ρ g m) = m
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])

theorem repEquiv_apply (g : Γ) (m : M) : repEquiv ρ g m = ρ g m := rfl

end Gen

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Cmn =====
section

/-!
# S4-EtH2-C FL (b): finitely many germs on one common chart

* `exists_common`: finitely many objects of a cofiltered category have a common lower bound;
* **`exists_sep_germs`**: for finitely many germs `x i` at a closed point `t` of `A¹` of `jI_* S.X₃`, a map
  `f : ι → T` with `f i = f j → x i - x j ∈ range (jI_* S.g)_t` (common chart via `GenPt.exists_chart_lift`,
  then `exists_sep_chart` and `germ_mem_range`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.CurveCoh

theorem exists_common {E : Type*} [Category E] [IsCofiltered E] {ι : Type*} [Finite ι] (X : ι → E) :
    ∃ S : E, ∀ i, Nonempty (S ⟶ X i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image X)
  exact ⟨S, fun i => hS (Finset.mem_image_of_mem X (Finset.mem_univ i))⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_FL =====
section

/-!
# S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`

`j = chartA1 k`. If for every prime `Q` over `t∞` the group `H¹(stab Q, (j∞* G|U∞)_η̄)` injects into a finite `T`,
then **`card_R1_le`**: `Nat.card (Λ_{P¹} ⟶ R¹ j_* G) ≤ Nat.card T`.
Proof: germs at `∞` (`R1_hom_eq_zero`), lifted to `(j_* (I/G))_∞`, moved to the `∞`-chart (`stkBC`), separated by
`exists_sep_germs`, and pulled back along `stkBC_natural`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.CurveCoh

/-- A type all of whose finsets have at most `N` elements is finite with `Nat.card ≤ N`. -/
theorem card_le_of_finset {X : Type*} {N : ℕ} (h : ∀ s : Finset X, s.card ≤ N) : Finite X ∧ Nat.card X ≤ N := by
  have : Finite X := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X (N + 1)
    have := h s
    omega
  refine ⟨this, ?_⟩
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact h _

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImA =====
section

/-!
# S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`.
* `card_range_eq_quot`: a generic counting lemma for abelian groups (all the quotient algebra happens here, so the
  kernel never unfolds the `Ext` group structure);
* `flatU` is a bijection `Γ(X, j_* F) ≃ Γ(U, F)`;
* `dUf G a := δ_U (flatU a) ∈ Ext¹(Λ_U, G)`, additive (`dUf_add`). `EtH2C_ImB`: onto, kernel; `EtH2C_ImC`:
  `card_im_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

/-- **Generic count**: `c` and `ψ = [dU]` have the same kernel `range ι`, and `ψ : A → E / range r` is onto. -/
theorem card_range_eq_quot {A B E Ep J : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    [AddCommGroup Ep] [AddCommGroup J] (c : A →+ B) (ι : J →+ A) (dU : A → E) (r : Ep →+ E)
    (hadd : ∀ a b, dU (a + b) = dU a + dU b) (hdU : ∀ e, ∃ a, dU a = e)
    (h1 : ∀ e, ∃ y, dU (ι y) = r e) (h2 : ∀ y, ∃ e, dU (ι y) = r e)
    (h3 : ∀ a, dU a = 0 → ∃ y, ι y = a) (hc : ∀ a, c a = 0 ↔ ∃ y, ι y = a) :
    Nat.card c.range = Nat.card (E ⧸ r.range) := by
  let ψ : A →+ E ⧸ r.range := (QuotientAddGroup.mk' r.range).comp (AddMonoidHom.mk' dU hadd)
  have hψ : Function.Surjective ψ := by
    intro q
    obtain ⟨e, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    obtain ⟨a, rfl⟩ := hdU e
    exact ⟨a, rfl⟩
  have hker : c.ker = ψ.ker := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hc]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨e, he⟩ := h2 y
      show (QuotientAddGroup.mk' r.range) (dU (ι y)) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, he]
      exact ⟨e, rfl⟩
    · intro h
      change (QuotientAddGroup.mk' r.range) (dU a) = 0 at h
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
      obtain ⟨e, he⟩ := h
      obtain ⟨y, hy⟩ := h1 e
      have hm : dU (a - ι y) = 0 := by
        have h4 := hadd (a - ι y) (ι y)
        rw [sub_add_cancel, hy, he] at h4
        simpa using h4
      obtain ⟨y', hy'⟩ := h3 _ hm
      exact ⟨y' + y, by rw [map_add, hy', sub_add_cancel]⟩
  exact Nat.card_congr ((QuotientAddGroup.quotientKerEquivRange c).symm.toEquiv.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv))

universe u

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

theorem deltaX_surj (G : EtSh Λ U) (e : Ext (unitSh Λ X) ((push j Λ).obj G) 1) :
    ∃ y : unitSh Λ X ⟶ Abelian.image (LerayG.pushπ (push j Λ) G),
      (Ext.mk₀ y).comp (LerayG.presA_shortExact (resAdj j Λ) G).extClass (zero_add 1) = e := by
  have hS := LerayG.presA_shortExact (resAdj j Λ) G
  have : Injective (LerayG.presA (push j Λ) G).X₂ :=
    LerayG.injective_push (resAdj j Λ) (Injective.under G)
  obtain ⟨x₃, hx⟩ := Ext.covariant_sequence_exact₁ (hS := hS) (x₁ := e)
    (hx₁ := Ext.eq_zero_of_injective _) (hn₀ := zero_add 1)
  obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₃
  exact ⟨y, hx⟩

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

omit [Fintype Fq] [DecidableEq (RatFunc Fq)] [IsAlgClosed k] [Algebra.IsAlgebraic Fq k] in
include p Fq in
/-- `(l : k) ≠ 0` for a prime `l ≠ p = char k`. -/
theorem cast_l_ne_zero {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) : (l : k) ≠ 0 := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  intro h
  rw [CharP.cast_eq_zero_iff k p] at h
  exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h).symm

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_Row =====
section

/-!
# S4-EtCup-B, file 8 (step C): the one-row isomorphism against a map to an `F₁`-acyclic object

`F₁ : C ⥤ D`, `F₂ : D ⥤ E` as in `EtLeray` (additive, left exact, `F₁` preserves injectives), `φ : N ⟶ N'` in `C`,
`N` concentrated in `F₁`-degree `1`, `N'` `F₁`-acyclic, `P`, `P'` injective resolutions of `N`, `N'` and
`ψ : Qc P ⟶ Qc P'` the map induced on `I⁰ / N`.

* `dsIso_nat`, `acycIso_nat`: the dimension shift and the acyclic comparison are natural;
* **`row_strong`**: for `σ : X ⟶ F₁ (Qc P)`,
  `R^(m+1)F₂(σ ≫ dl) ≫ (row iso)⁻¹ ≫ R^(m+2)(F₁F₂)(φ) = 0` implies `R^(m+1)F₂(σ ≫ F₁ ψ) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

section Ds

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D] [HasInjectiveResolutions C]
  (R : C ⥤ D) [R.Additive] {N N' : C} (φ : N ⟶ N') (P : InjectiveResolution N) (P' : InjectiveResolution N')

/-- **The dimension shift is natural.** -/
theorem dsIso_nat (Φ : P.cocomplex ⟶ P'.cocomplex) (hΦ : P.ι.f 0 ≫ Φ.f 0 = φ ≫ P'.ι.f 0) (ψ : Qc P ⟶ Qc P')
    (hψ : cokernel.π (P.ι.f 0) ≫ ψ = Φ.f 0 ≫ cokernel.π (P'.ι.f 0)) (q : ℕ) :
    (dsIso P R q).hom ≫ (R.rightDerived (q + 2)).map φ =
      (R.rightDerived (q + 1)).map ψ ≫ (dsIso P' R q).hom := by
  let Φ' : ((𝟭 C).mapHomologicalComplex _).obj P.cocomplex ⟶ P'.cocomplex := idnRes P ≫ Φ
  have hf : Φ'.f 0 = Φ.f 0 := (Category.id_comp _)
  have h := bcF_dsIso R R (𝟭 C) (𝟭 D) (idnCell R) (N := N) (N' := N') φ P P' Φ' (by rw [hf]; exact hΦ) ψ
    (by rw [hf]; exact hψ) q
  rw [bcF_id R (idnCell R) (idnCell_app R) (q + 1) φ, bcF_id R (idnCell R) (idnCell_app R) q ψ] at h
  exact h

end Ds

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D] {E : Type*} [Category E]
  [Abelian E] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F1 : C ⥤ D) [F1.Additive] [PreservesFiniteLimits F1] [F1.PreservesInjectiveObjects]
  (F2 : D ⥤ E) [F2.Additive] [PreservesFiniteLimits F2]

/-- **The acyclic comparison is natural.** -/
theorem acycIso_nat {Q Q' : C} (hQ : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 1)).obj Q))
    (hQ' : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 1)).obj Q')) (ψ : Q ⟶ Q') (q : ℕ) :
    (acycIso F1 F2 Q hQ (q + 1)).hom ≫ (F2.rightDerived (q + 1)).map (F1.map ψ) =
      ((F1 ⋙ F2).rightDerived (q + 1)).map ψ ≫ (acycIso F1 F2 Q' hQ' (q + 1)).hom := by
  have h := bcF_acyc F1 F2 F1 F2 (𝟭 C) (𝟭 D) (𝟭 E) (idnCell F1) (idnCell F2) (idnCell (F1 ⋙ F2))
    (fun Q => ((Category.id_comp _).trans (F2.map_id _)).symm) hQ hQ' ψ q
  have e : (idnCell F1).app Q ≫ F1.map ψ = F1.map ψ := Category.id_comp _
  rw [e, bcF_id F2 (idnCell F2) (idnCell_app F2) q (F1.map ψ),
    bcF_id (F1 ⋙ F2) (idnCell (F1 ⋙ F2)) (idnCell_app _) q ψ] at h
  exact h

/-- **Step C, strong form** (arbitrary resolutions). -/
theorem row1_strong {N N' : C} (φ : N ⟶ N') (P : InjectiveResolution N) (P' : InjectiveResolution N')
    [Injective (F1.obj N)] (hN : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 2)).obj N))
    (hN' : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 1)).obj N'))
    (Φ : P.cocomplex ⟶ P'.cocomplex) (hΦ : P.ι.f 0 ≫ Φ.f 0 = φ ≫ P'.ι.f 0) (ψ : Qc P ⟶ Qc P')
    (hψ : cokernel.π (P.ι.f 0) ≫ ψ = Φ.f 0 ≫ cokernel.π (P'.ι.f 0)) (m : ℕ) {X : D} (σ : X ⟶ F1.obj (Qc P))
    (h : (F2.rightDerived (m + 1)).map (σ ≫ dl F1 P) ≫ (row1Iso F1 F2 P hN (m + 1)).inv ≫
      ((F1 ⋙ F2).rightDerived (m + 2)).map φ = 0) :
    (F2.rightDerived (m + 1)).map (σ ≫ F1.map ψ) = 0 := by
  have a1 := dsIso_nat (F1 ⋙ F2) φ P P' Φ hΦ ψ hψ m
  have a2 := acycIso_nat F1 F2 (qc_acyc F1 P hN) (qc_acyc F1 P' (fun q => hN' (q + 1))) ψ m
  have a3 : (F2.rightDerived (m + 1)).map (dl F1 P) ≫ (row1Iso F1 F2 P hN (m + 1)).inv =
      (acycIso F1 F2 (Qc P) (qc_acyc F1 P hN) (m + 1)).inv ≫ (dsIso P (F1 ⋙ F2) m).hom := by
    rw [Iso.comp_inv_eq, row1Iso_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have h1 : (F2.rightDerived (m + 1)).map σ ≫ (acycIso F1 F2 (Qc P) (qc_acyc F1 P hN) (m + 1)).inv ≫
      ((F1 ⋙ F2).rightDerived (m + 1)).map ψ = 0 := by
    rw [← cancel_mono (dsIso P' (F1 ⋙ F2) m).hom, zero_comp, Category.assoc, Category.assoc, ← a1, ← h,
      Functor.map_comp, Category.assoc, reassoc_of% a3]
  have h2 := congrArg (fun t => t ≫ (acycIso F1 F2 (Qc P') (qc_acyc F1 P' (fun q => hN' (q + 1))) (m + 1)).hom) h1
  simp only [Category.assoc, zero_comp, ← a2, Iso.inv_hom_id_assoc] at h2
  rw [Functor.map_comp]
  exact h2

/-- **Step C, strong form**, for `relRowIso` (the row `1`). -/
theorem row_strong {N N' : C} (φ : N ⟶ N') (P' : InjectiveResolution N')
    (hN : ∀ q : ℕ, q ≠ 1 → IsZero ((F1.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 1)).obj N'))
    (Φ : (injectiveResolution N).cocomplex ⟶ P'.cocomplex)
    (hΦ : (injectiveResolution N).ι.f 0 ≫ Φ.f 0 = φ ≫ P'.ι.f 0) (ψ : Qc (injectiveResolution N) ⟶ Qc P')
    (hψ : cokernel.π ((injectiveResolution N).ι.f 0) ≫ ψ = Φ.f 0 ≫ cokernel.π (P'.ι.f 0)) (m : ℕ) {X : D}
    (σ : X ⟶ F1.obj (Qc (injectiveResolution N)))
    (h : (F2.rightDerived (m + 1)).map (σ ≫ dl F1 (injectiveResolution N)) ≫
      (relRowIso F1 F2 1 N hN (m + 1)).inv ≫ ((F1 ⋙ F2).rightDerived (m + 1 + 1)).map φ = 0) :
    (F2.rightDerived (m + 1)).map (σ ≫ F1.map ψ) = 0 := by
  have : Injective (F1.obj N) :=
    ((hN 0 (by omega)).of_iso (F1.rightDerivedZeroIsoSelf.app N).symm).injective
  exact row1_strong F1 F2 φ (injectiveResolution N) P' (fun q => hN (q + 2) (by omega)) hN' Φ hΦ ψ hψ m σ h

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Brg =====
section

/-!
# S4-EtCup-B, file 5: the bridge `R^n f_! ⟶ H^n_c` over a point ("Ext vs `R^n fbar_*`")

Over a base `B = Spec K` with `K` separably closed the unit `Λ_B` is projective (`unitSh_projective_spec`),
so the Leray spectral sequence of `fbar_* ` degenerates with **no** concentration hypothesis:
`absRelR` (S4-EtPBC-C1) is an isomorphism `Ext^(p+1)(Λ_P, F) ≅ Hom(Λ_B, R^(p+1) fbar_* F)`, natural in `F`
(`absRelR_natural`). Hence:

* **`comp_mk₀_eq_zero_of_rightDerived`** (generic, any adjunction `L ⊣ R` with `A` projective):
  `R^(p+1)(ψ) = 0` ⟹ `x ∘ ψ = 0` for every `x : Ext^(p+1)(X, Y)`;
* **`ext_comp_map_eq_zero_of_rshriek`** (`c : Cpt f`, `f : X ⟶ Spec K`, `K` algebraically closed):
  `(c.Rshriek Λ (p+1)).map ψ = 0` ⟹ postcomposition with `j_! ψ` kills `Ext^(p+1)(Λ_P, j_! F)`;
* **`ext_comp_map_comp_eq_zero_of_rshriek`**: the same with a further class on the right;
* **`extClass_comp_eq_zero_of_rshriek`**: if a short exact `S` maps to `S'` by `φ` with `φ.τ₁ = 𝟙` and
  `R^(p+1) f_!(φ.τ₃) = 0`, then `x ∘ [j_! S] = 0` for every `x : Ext^(p+1)(Λ_P, j_! S.X₃)` — the hypothesis
  of `exists_retraction` (S4-EtCup-B T1) for a short exact sequence pulled back along `φ.τ₃` (route EXT-INJ,
  step D): the Ext-world hypothesis of T1 is implied by a vanishing of sheaf maps in the `R^n f_!` world.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.EtMV

section Gen

universe w v₁ v₂ u₁ u₂

variable {D : Type u₂} [Category.{v₂} D] [Abelian D] {C : Type u₁} [Category.{v₁} C] [Abelian C]
  [HasExt.{w} C] [HasInjectiveResolutions C] {L : D ⥤ C} {R : C ⥤ D} [R.Additive] (adj : L ⊣ R)
  {A : D} {X : C} {Y Y' : C}

include adj in
/-- If `R^(p+1)(ψ) = 0` then postcomposition with `ψ` kills all of `Ext^(p+1)(X, Y)`, for `A` projective
and `L A ≅ X` (no acyclicity or concentration hypothesis on `Y`): by `absRelR_natural` the composition
corresponds to `absRelR x ≫ R^(p+1)(ψ)` and `absRelR` is injective. -/
theorem comp_mk₀_eq_zero_of_rightDerived (e : L.obj A ≅ X) [Projective A] (p : ℕ) (ψ : Y ⟶ Y')
    (hψ : (R.rightDerived (p + 1)).map ψ = 0) (x : Abelian.Ext X Y (p + 1)) :
    x.comp (Abelian.Ext.mk₀ ψ) (add_zero (p + 1)) = 0 := by
  refine (absRelR adj e (injectiveResolution Y') p).injective ?_
  rw [absRelR_natural adj e (injectiveResolution Y) (injectiveResolution Y') p ψ x, hψ,
    Limits.comp_zero, map_zero]

end Gen

section Cpt

universe u

end Cpt

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Lft =====
section

/-!
# S4-EtCup-B, file 10 (step D on `P¹`): a map `j_! N₁ ⟶ Q'` killed by `R¹` lifts

* `exists_pull_ses` (generic, `L ⊣ R` with `R` exact and unit isomorphisms): for a short exact `S'`, `α : L A ≅ S'.X₁` and
  `τ : L N ⟶ S'.X₃` there are a short exact `0 ⟶ A ⟶ W ⟶ N ⟶ 0` and `u : L W ⟶ S'.X₂` over `α`, `τ`;
* `extClass_comp_eq_zero_of_mk₀`: naturality of extension classes against an isomorphism on the sub;
* **`exists_lift_of_rder`** (step D): on `A¹ ⊆ P¹`, `N₁` lisse, `S'` short exact on `P¹` with `S'.X₁ ≅ j_! Λ`,
  `τ : j_! N₁ ⟶ S'.X₃` with `R¹ fbar_*(τ) = 0` lifts to `S'.X₂`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.EtMV

section Gen

variable {CX CP : Type*} [Category CX] [Abelian CX] [Category CP] [Abelian CP] {L : CX ⥤ CP} {R : CP ⥤ CX}
  (adj : L ⊣ R) [R.Additive] [R.PreservesHomology] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- **Pullback of a short exact sequence along an adjoint map.** -/
theorem exists_pull_ses [∀ G, IsIso (adj.unit.app G)] {S' : ShortComplex CP} (hS' : S'.ShortExact) {A N : CX}
    (α : L.obj A ≅ S'.X₁) (τ : L.obj N ⟶ S'.X₃) :
    ∃ (W : CX) (f : A ⟶ W) (g : W ⟶ N) (hfg : f ≫ g = 0) (_ : (ShortComplex.mk f g hfg).ShortExact)
      (u : L.obj W ⟶ S'.X₂), L.map f ≫ u = α.hom ≫ S'.f ∧ u ≫ S'.g = L.map g ≫ τ := by
  let t : N ⟶ R.obj S'.X₃ := adj.unit.app N ≫ R.map τ
  let a : A ≅ R.obj S'.X₁ := asIso (adj.unit.app A) ≪≫ R.mapIso α
  have hR := hS'.map_of_exact R
  have hm : Mono (R.map S'.f) := hR.mono_f
  have hm' : Mono (S'.map R).f := hR.mono_f
  have he : Epi (R.map S'.g) := hR.epi_g
  have hz : R.map S'.f ≫ R.map S'.g = 0 := by rw [← R.map_comp, S'.zero, R.map_zero]
  let f : A ⟶ pullback (R.map S'.g) t := pullback.lift (a.hom ≫ R.map S'.f) 0 (by
    rw [Category.assoc, hz, comp_zero, zero_comp])
  have hf1 : f ≫ pullback.fst (R.map S'.g) t = a.hom ≫ R.map S'.f := pullback.lift_fst _ _ _
  have hfg : f ≫ pullback.snd (R.map S'.g) t = 0 := pullback.lift_snd _ _ _
  have hfm : Mono f := by
    have : Mono (f ≫ pullback.fst (R.map S'.g) t) := by rw [hf1]; infer_instance
    exact mono_of_mono f (pullback.fst (R.map S'.g) t)
  have hex : (ShortComplex.mk f (pullback.snd (R.map S'.g) t) hfg).Exact := by
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' f hfg fun {T} k hk => ?_)
    have h0 : (k ≫ pullback.fst (R.map S'.g) t) ≫ R.map S'.g = 0 := by
      rw [Category.assoc, pullback.condition, reassoc_of% hk, zero_comp]
    have hh : ∃ k' : T ⟶ R.obj S'.X₁, k' ≫ R.map S'.f = k ≫ pullback.fst (R.map S'.g) t :=
      ⟨hR.exact.lift (k ≫ pullback.fst (R.map S'.g) t) h0, hR.exact.lift_f _ h0⟩
    refine ⟨hh.choose ≫ a.inv, ?_⟩
    have h1 := hh.choose_spec
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hf1, Iso.inv_hom_id_assoc, h1]
    · rw [Category.assoc, Category.assoc, hfg, comp_zero, comp_zero, hk]
  refine ⟨pullback (R.map S'.g) t, f, pullback.snd _ _, hfg,
    { exact := hex, mono_f := hfm, epi_g := (inferInstance : Epi (pullback.snd (R.map S'.g) t)) },
    L.map (pullback.fst _ _) ≫ adj.counit.app _, ?_, ?_⟩
  · rw [← L.map_comp_assoc, hf1]
    simp [a, adj.left_triangle_components_assoc]
  · have h2 := adj.counit.naturality S'.g
    simp only [Functor.comp_map, Functor.id_map] at h2
    rw [Category.assoc, ← h2, ← L.map_comp_assoc, pullback.condition]
    simp [t, adj.left_triangle_components_assoc]

universe w

/-- Naturality of extension classes against an isomorphism on the sub. -/
theorem extClass_comp_eq_zero_of_mk₀ [HasExt.{w} CP] {T S' : ShortComplex CP} (hT : T.ShortExact)
    (hS' : S'.ShortExact) (φ : T ⟶ S') [IsIso φ.τ₁] {X : CP} (n : ℕ) (x : Ext X T.X₃ n)
    (hx : x.comp (Ext.mk₀ φ.τ₃) (add_zero n) = 0) : x.comp hT.extClass rfl = 0 := by
  have hnat := hT.extClass_naturality hS' φ
  have h2 : (x.comp hT.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (n + 1)) = 0 := by
    rw [Ext.comp_assoc x hT.extClass (Ext.mk₀ φ.τ₁) rfl (add_zero 1) (by omega), hnat,
      ← Ext.comp_assoc x (Ext.mk₀ φ.τ₃) hS'.extClass (add_zero n) (zero_add 1) (by omega), hx, Ext.zero_comp]
  have h3 := congrArg (fun y => Ext.comp y (Ext.mk₀ (inv φ.τ₁)) (add_zero _)) h2
  simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id,
    Ext.zero_comp] using h3

end Gen

section A1

end A1

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Inj =====
section

/-!
# S4-EtCup-B, file 32 (steps E + F + G): injectivity of the cup product, general compactification

**`dl_eq_zero_geo`**: for `e : F ⊗ G ⟶ Λ` with `curry e` an isomorphism, `c.i` an isomorphism and `F_! ≅ J_*J^*F_!` (`W∞`), a class
`v = s ≫ dl` whose pushed class lifts (`hr`, steps A + C + D) is zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi

/-- **If the transpose of `s` lifts to the injective, then `s ≫ dl = 0`.** -/
theorem dl_eq_zero_of_lift {C D : Type*} [Category C] [Abelian C] [HasInjectiveResolutions C] [Category D] [Abelian D]
    (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] {L : D ⥤ C} (adj : L ⊣ R) {N : C} (P : InjectiveResolution N) {Y : D}
    (s : Y ⟶ R.obj (Qc P)) (t : L.obj Y ⟶ P.cocomplex.X 0)
    (ht : t ≫ cokernel.π (P.ι.f 0) = L.map s ≫ adj.counit.app (Qc P)) : s ≫ dl R P = 0 := by
  have h : s = adj.unit.app Y ≫ R.map t ≫ R.map (cokernel.π (P.ι.f 0)) := by
    have h0 := (adj.homEquiv Y (Qc P)).apply_symm_apply s
    rw [adj.homEquiv_counit, ← ht, adj.homEquiv_unit, R.map_comp] at h0
    exact h0.symm
  have h2 : R.map (cokernel.π (P.ι.f 0)) ≫ dl R P = 0 := by
    change Rπ P R ≫ dl R P = 0
    rw [dl, cokernel.condition_assoc, zero_comp]
  rw [h, Category.assoc, Category.assoc, h2, comp_zero, comp_zero]

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_InA =====
section

/-!
# S4-EtCup-B, file 34: injectivity of the cup product on `A¹`

**`cup_inj_A1`**: for `M`, `N` on `A¹`, `N` lisse with free stalks, `M` lisse with `W∞`, `e : M ⊗ N ⟶ Λ` with `curry e` an
isomorphism, a class `v : Λ ⟶ R¹f_!M` with `(v ▷ _) ≫ cupGen … e = 0` is zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.EtMV

/-- Every map from a projective object lifts along the connecting map `dl`. -/
theorem exists_lift_dl {C D : Type*} [Category C] [Abelian C] [HasInjectiveResolutions C] [Category D] [Abelian D]
    (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] {N : C} (P : InjectiveResolution N) {Y : D} [Projective Y]
    (v : Y ⟶ (R.rightDerived 1).obj N) : ∃ s : Y ⟶ R.obj (Qc P), s ≫ dl R P = v := by
  have : Epi (dl R P) := by
    rw [dl]
    infer_instance
  exact ⟨Projective.factorThru v (dl R P), Projective.factorThru_comp _ _⟩

end RamanujanPetersson.EtCupB

end

end


