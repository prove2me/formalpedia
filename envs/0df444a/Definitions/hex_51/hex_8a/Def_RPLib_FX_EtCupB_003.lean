-- Prove2me | Definitions.hex_51.hex_8a.Def_RPLib_FX_EtCupB_003
-- name    : RPLib_FX_EtCupB_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:09:57.953476+00:00
-- url     : https://prove2.me/theorems/518ac303-7cc2-5f61-9766-df1b05cd26ff
-- title:
--   Duality for the cup pairing on the affine line, library file 003
-- statement:
--   File 003 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
--   * `S4.Def_RP_EtH2C_HcEx`: S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor
--   * `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
--   * `S4.Def_RP_EtH2C_InfG`: S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation
--   * `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
--   * `S4.Def_RP_EtCupB_Abp`: S4-EtCup-B, file 39: ABS-PERF, the degree-1 duality on `A¹`
--   * `S4.Def_RP_EtArith_C1_H0c`: S4-EtArith-C1, degree 0 (H0c): `H⁰_c(U, G) = 0` for lisse `G` on `U = A¹` and `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_Degeneration_CastF`: S4-Degeneration: moving a compactification along an equality of structure maps
--   * `S4.Def_RP_EtCupB_Dgo`: S4-EtCup-B, file 43: degree 1 from `W∞`, freeness of closed stalks
--   * `S4.Def_RP_EtCupB_Fov`: S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line
--   * `S4.Def_RP_EtCupB_Wfb`: S4-EtCup-B, file 49: `W∞` of the fibres of the consumers' kernels
--   * `S4.Def_RP_EtCupB_Cfr`: S4-EtCup-B, file 53: freeness of `R¹ pr_!` from fibre counts
--   * `S4.Def_RP_EtCupB_Cab`: S4-EtCup-B, file 54: ABS-PERF for S4-EtCup-A's `cupAbs`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_0b.hex_17.Def_RPLib_FX_EtCupA_046

/-!
# Duality for the cup pairing on the affine line, library file 003

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
* `S4.Def_RP_EtH2C_HcEx`: S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor
* `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
* `S4.Def_RP_EtH2C_InfG`: S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation
* `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
* `S4.Def_RP_EtCupB_Abp`: S4-EtCup-B, file 39: ABS-PERF, the degree-1 duality on `A¹`
* `S4.Def_RP_EtArith_C1_H0c`: S4-EtArith-C1, degree 0 (H0c): `H⁰_c(U, G) = 0` for lisse `G` on `U = A¹` and `U = A¹ ∖ Z(g)`
* `S4.Def_RP_Degeneration_CastF`: S4-Degeneration: moving a compactification along an equality of structure maps
* `S4.Def_RP_EtCupB_Dgo`: S4-EtCup-B, file 43: degree 1 from `W∞`, freeness of closed stalks
* `S4.Def_RP_EtCupB_Fov`: S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line
* `S4.Def_RP_EtCupB_Wfb`: S4-EtCup-B, file 49: `W∞` of the fibres of the consumers' kernels
* `S4.Def_RP_EtCupB_Cfr`: S4-EtCup-B, file 53: freeness of `R¹ pr_!` from fibre counts
* `S4.Def_RP_EtCupB_Cab`: S4-EtCup-B, file 54: ABS-PERF for S4-EtCup-A's `cupAbs`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_HcFn =====
section

/-!
# S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves

* `CohFun Λ C`: a `Λ`-linear functor `C → Mod_Λ` (on objects `obj`, on maps `map`) that is right exact on short
  exact sequences (`surj`, `exact`). Example: `H^n_c` with `H^{n+1}_c = 0` (`Def_RP_EtH2C_HcCo`).
* `CohFun.toHcFun T Φ`: `T ∘ Φ : Mod_Λ → Mod_Λ` is an `HcFun` for an exact `Λ`-linear `Φ`.
* The constant-sheaf functor is `Λ`-linear and exact; `cS k Λ` on `A¹_k`.
All proofs are abstract (no `H_c` types), which keeps kernel checking cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLin

universe u v w

namespace CohFun

end CohFun

section Gen

variable (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]

instance sections_linear :
    ((sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj (Opposite.op (⊤_ X.Etale))).Linear Λ where
  map_smul _ _ := rfl

instance constantSheaf_linear : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).Linear Λ :=
  leftAdjoint_linear (constantSheafAdj _ _ (terminalIsTerminal (C := X.Etale)))

end Gen

section A1

end A1

end RamanujanPetersson.EtH2C

end

end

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

theorem hcMapU_id (F : EtSh Λ X) (n : ℕ) (x : c.Hc Λ Set.univ F n) : hcMapU Λ c (𝟙 F) n x = x := by
  rw [hcMapU_apply, Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact Ext.comp_mk₀_id x

theorem hcMapU_add {F G : EtSh Λ X} (a b : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (a + b) n x = hcMapU Λ c a n x + hcMapU Λ c b n x := by
  rw [hcMapU_apply, hcMapU_apply, hcMapU_apply, Preadditive.add_comp, Preadditive.comp_add,
    Functor.map_add, Ext.mk₀_add, Ext.comp_add]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Tm =====
section

/-!
# S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic

Generic `Swan.LocData G L` (valuation `v`, uniformizer `ϖ`) with a field of constants `k → L` that approximates every
integral element mod `𝔭` (`hres`) and has nonnegative valuation (`hv0`):
* `uT σ = σ ϖ · ϖ⁻¹` (a unit), `tameC σ ∈ k` the constant with `v(uT σ - tameC σ) ≥ 1`;
* **`tameChar : G →* kˣ`** with **`ker_tameChar : ker = G_1`** (`G_1 = ramFn.lower 1`);
* **`isCyclic_quot_lower`**: `G ⧸ G_1` is cyclic (`[Finite G]`).
Group theory used by the inflation argument (phase T, INF):
* **`exists_pow_mul_mem`**: `D ⧸ W` cyclic, `χ : D ↠ ℤ/N` trivial on `W`, `χ d = 0` ⇒ `d = y ^ N * w`, `w ∈ W`;
* `cocycle_pow`: `c (y ^ n) = Σ_{i<n} ρ(y)^i (c y)`; `sum_range_mul_eq_zero`: geometric sums collapse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild

section Gen

end Gen

section Grp

/-- `D ⧸ W` cyclic, `χ : D ↠ ℤ/N` trivial on `W`, `χ d = 0` ⇒ `d = y ^ N * w` with `w ∈ W`. -/
theorem exists_pow_mul_mem {D : Type*} [Group D] (W : Subgroup D) [W.Normal] [IsCyclic (D ⧸ W)]
    {N : ℕ} [NeZero N] (χ : D →* Multiplicative (ZMod N)) (hχ : Function.Surjective χ)
    (hW : W ≤ χ.ker) {d : D} (hd : χ d = 1) : ∃ y : D, ∃ w ∈ W, d = y ^ N * w := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := D ⧸ W)
  obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
  have hdec : ∀ x : D, ∃ n : ℤ, ∃ w ∈ W, x = g0 ^ n * w := by
    intro x
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (QuotientGroup.mk x))
    refine ⟨n, (g0 ^ n)⁻¹ * x, ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [← QuotientGroup.eq, QuotientGroup.mk_zpow]
    exact hn
  have hχdec : ∀ (n : ℤ) (w : D), w ∈ W → χ (g0 ^ n * w) = χ g0 ^ n := by
    intro n w hw
    rw [map_mul, map_zpow, hW hw, mul_one]
  have hgen : ∀ z : Multiplicative (ZMod N), z ∈ Subgroup.zpowers (χ g0) := by
    intro z
    obtain ⟨x, rfl⟩ := hχ z
    obtain ⟨n, w, hw, rfl⟩ := hdec x
    exact ⟨n, (hχdec n w hw).symm⟩
  have hord : orderOf (χ g0) = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  obtain ⟨n, w, hw, rfl⟩ := hdec d
  rw [hχdec n w hw] at hd
  have hdvd : (N : ℤ) ∣ n := by
    rw [← hord]
    exact orderOf_dvd_iff_zpow_eq_one.2 hd
  obtain ⟨j, rfl⟩ := hdvd
  exact ⟨g0 ^ j, w, hw, by rw [← zpow_natCast, ← zpow_mul, mul_comm j]⟩

end Grp

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfG =====
section

/-!
# S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation

* `cocycle_pow_of_triv`: `c (n ^ u) = u • c n` when `ρ n = 1`;
* **`cocycle_eq_zero_of_tame`**: `G` profinite, `c` a locally constant cocycle, `ρ` with open kernel, `P` pro-(unit in
  `Λ`). If `ρ n = 1` and for every open normal `V` some `n ^ u` (`u` a unit of `Λ`) lies in `V · P`, then `c n = 0`;
* **`tame_pow_mem`**: finite-level tame step. `I ⧸ K` cyclic, `χ : I ↠ ℤ/N` trivial on `K ≤ φ⁻¹ W`, `χ n = 1` and
  `|H| ∣ N u` give `φ (n ^ u) ∈ W`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W

section Coc

end Coc

section Fin

/-- **Finite-level tame step.** -/
theorem tame_pow_mem {I H : Type*} [Group I] [Group H] [Finite H] (φ : I →* H) (W : Subgroup H) [W.Normal]
    (K : Subgroup I) [K.Normal] [IsCyclic (I ⧸ K)] (hKW : K ≤ W.comap φ) {N : ℕ} [NeZero N]
    (χ : I →* Multiplicative (ZMod N)) (hχ : Function.Surjective χ) (hK : K ≤ χ.ker) {n : I} (hn : χ n = 1)
    {u : ℕ} (hu : Nat.card H ∣ N * u) : φ (n ^ u) ∈ W := by
  obtain ⟨y, w, hw, rfl⟩ := exists_pow_mul_mem K χ hχ hK hn
  have hw' : ((φ w : H) : H ⧸ W) = 1 := (QuotientGroup.eq_one_iff _).2 (hKW hw)
  obtain ⟨t, ht⟩ := hu
  have key : ((φ ((y ^ N * w) ^ u) : H) : H ⧸ W) = 1 := by
    rw [map_pow, map_mul, map_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul, hw', mul_one,
      QuotientGroup.mk_pow, ← pow_mul, ht, pow_mul, ← QuotientGroup.mk_pow, pow_card_eq_one',
      QuotientGroup.mk_one, one_pow]
  exact (QuotientGroup.eq_one_iff _).1 key

end Fin

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtArith_C1_AsmS =====
section

/-!
# S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`

* `asm_gen`: the pure-algebra assembly step (`E₁ x₁ = [T p₀]`, `E₁ x₀ = [p₀]`, `E₂ [T p] = F (E₂ [p])`);
* `BdSigE`: the boundary hypothesis of `relE_sig` as a predicate;
* `hSA1`, `hηA1`, `bInf`: the boundary `{∞}` of `A¹ ⊆ P¹`;
* `f1A1`, `g1A1`, `zero1A1`, **`hS1A1`**: the `σ`-transported sequence `S₁` of `S₀` on `A¹` (typed as in `relE_sig`),
  `arithHc_clsA1`: `arithHc [S₀] = [S₁]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA Polynomial

section Gen

end Gen

section GenB

end GenB

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (Λ : Type) [CommRing Λ] [Finite Λ]

/-- The boundary point `∞` of `A¹`. -/
def bInf : Bd (chartA1 k) := ⟨P1.infPt k, EtPi1Geo.infPt_notMem (k := k)⟩

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtCupB_Abp =====
section

/-!
# S4-EtCup-B, file 39: ABS-PERF, the degree-1 duality on `A¹`

* `A1Hyp K Λ M`: `M` lisse with projective values and free closed stalks, `W∞`, `H^*_c` in degree 1 and free;
* **`bijective_cPair_cupGen_A1`**: for `M`, `N` with `A1Hyp`, `e : M ⊗ N ⟶ Λ` perfect and a mono trace `tr` into a sheaf
  `T ≅ Λ`, the cup pairing `R¹f_!M ⊗ R¹f_!N ⟶ T` is perfect on stalks.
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

/-- The hypotheses on a coefficient sheaf of the degree-1 duality on `A¹`. -/
structure A1Hyp (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (M : EtSh Λ (A1 K)) : Prop where
  proj : IsLisseProj Λ M
  free : FreeClosedStalks Λ M
  wInf : EtH2W.WInf K M
  van : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj M)
  freeR : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj M)

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtArith_C1_H0c =====
section

/-!
# S4-EtArith-C1, degree 0 (H0c): `H⁰_c(U, G) = 0` for lisse `G` on `U = A¹` and `U = A¹ ∖ Z(g)`

S4-EtPD2-A's `P1.subsingleton_hc_zero_lisse` at the two charts (the boundary contains `∞`):
* **`hc_zero_A1`**: `Subsingleton (H⁰_c(A¹_k, G))`;
* **`hc_zero_U`**: `Subsingleton (H⁰_c(U, G))` for `U = Spec K[T]_G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat Polynomial

/-- **`H⁰_c(A¹_k, G) = 0`** for lisse `G`. -/
theorem hc_zero_A1 (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]
    {G : EtSh Λ (Spec (CommRingCat.of k[X]))} (hG : IsLisse Λ G) :
    Subsingleton ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ G 0) :=
  haveI : Nonempty (Bd (A := k[X]) (chartA1 k)) := ⟨bInf k⟩
  EtPD2A.P1.subsingleton_hc_zero_lisse (A := k[X]) (chartA1 k) hG

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_Degeneration_CastF =====
section

/-!
# S4-Degeneration: moving a compactification along an equality of structure maps

`A1.cpt K : Cpt (A1.toSpecK K)` and S4-EtArith-C1's `P1.cptOf (chartA1 K) : Cpt (chartA1 K ≫ P1.toSpecK K)` have the
same data; their structure maps agree only propositionally (`chartA1_toSpecK`), and checking that definitionally is
slow in the kernel. This file moves along the equality instead:
* `cptCastF c h`, `cptIsoCastF d h`: the same data over `f'` (`h : f = f'`);
* `hcCastF`: `H^n_c` of `c` and of `cptCastF c h` (`Λ`-linear, by `subst`: the direct `refl` cost ~54 s of kernel
  time comparing `Cpt.Hc` over `f` and over `f'`); `arithHc_castF`: it commutes with `arithHc`;
* `cptCastF_A1`, `cptIsoCastF_A1`: `A1.cpt K`, `A1.cptSig τ` moved along `chartA1_toSpecK` are `P1.cptOf (chartA1 K)`,
  `P1.cptOfSig τ (chartA1 K) (sigA1 τ) (chartA1_sigP1 τ)`, definitionally (data-level, cheap).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.Lisse2D Polynomial

universe u

section Gen

variable {X B : Scheme.{u}} {f f' : X ⟶ B}

/-- The compactification `c` of `f`, as a compactification of `f'` (`h : f = f'`). -/
def cptCastF (c : Cpt f) (h : f = f') : Cpt f' where
  P := c.P
  Z := c.Z
  j := c.j
  i := c.i
  fbar := c.fbar
  isOpenImmersion_j := c.isOpenImmersion_j
  isClosedImmersion_i := c.isClosedImmersion_i
  isProper_fbar := c.isProper_fbar
  comm := c.comm.trans h

variable {Λ : Type u} [CommRing Λ]

/-- `H^n_c` of `c` is that of `cptCastF c h` (the same group). -/
def hcCastF (c : Cpt f) (h : f = f') (S : Set X) (F : EtSh Λ X) (n : ℕ) :
    c.Hc Λ S F n ≃ₗ[Λ] (cptCastF c h).Hc Λ S F n :=
  LinearEquiv.refl Λ _

end Gen

theorem cptCastF_A1 (K : Type) [Field K] :
    cptCastF (A1.cpt K) (chartA1_toSpecK K).symm = CurveHn.P1.cptOf (U := Spec (CommRingCat.of K[X])) (chartA1 K) :=
  rfl

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtCupB_Dgo =====
section

/-!
# S4-EtCup-B, file 43: degree 1 from `W∞`, freeness of closed stalks

* `freeClosed_of_proj`: a locally free sheaf has free closed stalks when `Λ` is local;
* `subsingleton_hc_ne_one`: `H^q_c(A¹_K, M) = 0` for `q ≠ 1`, `M` lisse with `W∞`;
* **`van_over_of_wInf`**: `R^q pr_! F = 0` for `q ≠ 1` on `A¹_S` when every rational fibre is lisse with `W∞`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtOrth
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4

/-- **Locally free gives free closed stalks** over a local noetherian ring. -/
theorem freeClosed_of_proj {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] {X : Scheme.{0}} {F : EtSh Λ X}
    (hP : IsLisseProj Λ F) : FreeClosedStalks Λ F := by
  intro y _
  obtain ⟨U, v, hv, M, hMf, hMp, ⟨e⟩⟩ := hP y
  obtain ⟨e1⟩ := nonempty_stalk_iso U v M e (geomPtAt y) (hv.trans (center_geomPtAt y).symm)
  have h1 : Module.Projective Λ (((geomPtAt y).stalkF Λ).obj F) := Module.Projective.of_equiv e1.toLinearEquiv.symm
  have h2 : Module.Finite Λ (((geomPtAt y).stalkF Λ).obj F) := Module.Finite.equiv e1.toLinearEquiv.symm
  exact ⟨Module.free_of_flat_of_isLocalRing, h2⟩

variable (Fq K : Type) [Field Fq] [Fintype Fq] [Field K] [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (Λ : Type) [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include Fq hl hΛ in
/-- `H^q_c(A¹_K, M) = 0` for `q ≠ 1`, `M` lisse with `W∞`. -/
theorem subsingleton_hc_ne_one (M : EtSh Λ (A1 K)) (hL : IsLisse Λ M) (hW : EtH2W.WInf K M) (q : ℕ) (hq : q ≠ 1) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ M q) := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := lpow_cast l m hΛ
  rcases q with _ | _ | _ | n
  · exact @Equiv.subsingleton _ _ (Degeneration.hcCastF (A1.cpt K) (chartA1_toSpecK K).symm Set.univ M 0).toEquiv
      (EtArithC1.hc_zero_A1 K hL)
  · exact absurd rfl hq
  · exact ⟨fun a b => (EtH2W.hc2_eq_zero_of_wInf K Fq l hl m hΛ' M hL hW a).trans
      (EtH2W.hc2_eq_zero_of_wInf K Fq l hl m hΛ' M hL hW b).symm⟩
  · exact ⟨fun a b => (CurveHn.A1.hc_add_three_eq_zero_all K l hl m hΛ' Set.univ M n a).trans
      (CurveHn.A1.hc_add_three_eq_zero_all K l hl m hΛ' Set.univ M n b).symm⟩

variable (p : ℕ) [ExpChar K p] [PerfectRing K p] [IsNoetherianRing Λ] [Finite Λ] {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include Fq p l hl m hΛ in
/-- **Degree 1 on `A¹_S`** from lisse + `W∞` on the rational fibres. -/
theorem van_over_of_wInf {F : EtSh Λ (pullback (A1.toSpecK K) gS)} (hF : IsLisse Λ F)
    (hfib : ∀ (s : GeomPt S) [IsIso (s.pt ≫ gS)], EtH2W.WInf K ((pull (fibSec K gS s) Λ).obj F)) (q : ℕ)
    (hq : q ≠ 1) : IsZero (((A1.cptOver K gS).Rshriek Λ q).obj F) :=
  isZero_rshriek_A1_of_fib K Λ p l hl m hΛ gS F q fun s _ =>
    subsingleton_hc_ne_one Fq K Λ l hl m hΛ _ (hF.pull _) (hfib s) q hq

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Fov =====
section

/-!
# S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line

* `secPt`: the section `Spec K ⟶ S` of a `K`-rational geometric point; `fibSec_eq_secL`: `EtOrth.fibSec` is its section square;
* `wInf_pair`: `W∞` through a perfect pairing of locally free sheaves;
* **`fibAt_over`**: `FibAt` for `A1.cptOver K gS` from `W∞` of the fibres of one sheaf and a perfect pairing;
* **`fibAt_cU`**: the same for S4-EtCup-A's `cU K gS ι` (`ι` an isomorphism, the case in which every fibre is `A¹`).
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
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth Polynomial

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

section Sec

end Sec

/-- `A¹_S` is noetherian. -/
instance isNoetherian_A1S [IsNoetherian S] : IsNoetherian (pullback (A1.toSpecK K) gS) := by
  have h1 : IsLocallyNoetherian (pullback (A1.toSpecK K) gS) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (A1.toSpecK K) gS)
  have h2 : CompactSpace ↥(pullback (A1.toSpecK K) gS) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (A1.toSpecK K) gS)
  exact {}

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Wfb =====
section

/-!
# S4-EtCup-B, file 49: `W∞` of the fibres of the consumers' kernels

* `wInf_of_iso`: `W∞` is invariant under isomorphisms;
* **`fibWInf_g2`**: `famSh (T^N + aT + bT^e) F` has `W∞` on every fibre when all `∞`-breaks of `F` are `< N` (S4-MomentA);
* **`fibWInf_line`**: `lineSh 0 (x) G` has `W∞` on every fibre when all `∞`-breaks of `G` are `> 1` (S4-FourierC).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth
  RamanujanPetersson.EtPBC RamanujanPetersson.AuxSheaf RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA
  RamanujanPetersson.EtFinite Polynomial

/-- `W∞` is invariant under isomorphisms. -/
theorem wInf_of_iso (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] {G G' : EtSh Λ (A1 K)} (i : G ≅ G')
    (hW : EtH2W.WInf K G) : EtH2W.WInf K G' := by
  intro Q hQ hQt
  obtain ⟨Pw, h1, h2, h3, h4⟩ := hW Q hQ hQt
  refine ⟨Pw, h1, h2, h3, fun v hv => ?_⟩
  let ψ := (push (EtH2W.jInf K) Λ).mapIso ((res (EtH2W.sInf K) Λ).mapIso i)
  have h5 := h4 ((((geomPtAt (GenBr.genPt K[X])).stalkF Λ).map ψ.inv).hom v) fun π hπ => by
    have h := congrArg (fun t => t v) (galRep_natural (Λ := Λ) ψ.inv (GenBr.genPt K[X]) π)
    exact h.symm.trans (congrArg (((geomPtAt (GenBr.genPt K[X])).stalkF Λ).map ψ.inv).hom (hv π hπ))
  exact (((geomPtAt (GenBr.genPt K[X])).stalkF Λ).mapIso ψ).symm.toLinearEquiv.map_eq_zero_iff.1 h5

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Cfr =====
section

/-!
# S4-EtCup-B, file 53: freeness of `R¹ pr_!` from fibre counts

* **`freeClosed_over`**: free closed stalks of `R^q pr_! F` from bases of `H^q_c` of the `K`-rational fibres;
* **`freeClosed_auxNeg`**: the conjugate family `-(T^N + aT + bT^e)` of S4-MomentA;
* `freeClosed_nft`, **`freeClosed_nftbar`**: the transforms of S4-FourierC.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.Lisse2D
  RamanujanPetersson.EtFinite RamanujanPetersson.FourierA Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **Free closed stalks of `R^q pr_! F`** from bases of `H^q_c` of the rational fibres. -/
theorem freeClosed_over {S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gS] (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (q : ℕ)
    (h : ∀ (s : GeomPt S) [IsIso (s.pt ≫ gS)], ∃ r : ℕ,
      Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ ((pull (EtOrth.fibSec K gS s) Λ).obj F) q))) :
    FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ q).obj F) := fun y hy => by
  have := isIso_geomPtAt gS y hy
  obtain ⟨r, ⟨B⟩⟩ := h (geomPtAt y)
  have B' := B.map (rshriekStalkA1L K Λ p l hl m hΛ gS (geomPtAt y) F q).symm
  exact ⟨Module.Free.of_basis B', Module.Finite.of_basis B'⟩

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Cab =====
section

/-!
# S4-EtCup-B, file 54: ABS-PERF for S4-EtCup-A's `cupAbs`

For `M` locally free and lisse on `A¹_K` with `W∞` and `H¹_c(M)`, `H¹_c(M^∨)` finite free:
* `van_abs`: `R^q f_! M = 0` for `q ≠ 1`; `free_abs`: `R¹f_! M` has free stalks;
* **`bijective_cPair_cupAbs`**: `cupAbs : H¹_c(M) ⊗ H¹_c(M^∨) ⟶ Λ(-1)` is a perfect pairing.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.Lisse2D

section Pull

variable (Λ : Type) [CommRing Λ]

/-- A section of a projection: `k^* pr^* M ≅ M` for `k ≫ pr = 1`. -/
def pullSecIso {X Y : Scheme.{0}} (k : X ⟶ Y) (pr : Y ⟶ X) (h : k ≫ pr = 𝟙 X) (M : EtSh Λ X) :
    (pull k Λ).obj ((pull pr Λ).obj M) ≅ M :=
  ((pullCompIso Λ k pr).app M).symm ≪≫ (pullCongr Λ h).app M ≪≫ (EtLeray.pullIdIso Λ X).app M

theorem freeClosed_of_iso {X : Scheme.{0}} {A B : EtSh Λ X} (i : A ≅ B) (h : FreeClosedStalks Λ A) :
    FreeClosedStalks Λ B := fun y hy => by
  obtain ⟨f1, f2⟩ := h y hy
  let j := (((geomPtAt y).stalkF Λ).mapIso i).toLinearEquiv
  exact ⟨Module.Free.of_equiv j, Module.Finite.equiv j⟩

end Pull

section Abs

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **`R^q f_! M = 0` for `q ≠ 1`** (over the point) for lisse `M` with `W∞`. -/
theorem van_abs (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] {M : EtSh Λ (A1 K)}
    (hM : IsLisse Λ M) (hW : EtH2W.WInf K M) (q : ℕ) (hq : q ≠ 1) : IsZero (((A1.cpt K).Rshriek Λ q).obj M) := by
  have hσ : (𝟙 (Spec (CommRingCat.of K))) ≫ 𝟙 (Spec (CommRingCat.of K)) = 𝟙 _ := Category.comp_id _
  have h0 := van_over_of_wInf Fq K Λ l hl m hΛ p (𝟙 (Spec (CommRingCat.of K)))
    (hM.pull (pullback.fst (A1.toSpecK K) (𝟙 (Spec (CommRingCat.of K)))))
    (fun s hs => wInf_of_iso K (pullSecIso Λ _ _ (EtOrth.fibSec_fst K (𝟙 _) s) M).symm hW) q hq
  have h1 := isZero_bc K Λ p l hl m hΛ (𝟙 (Spec (CommRingCat.of K))) (secSq (𝟙 _) (𝟙 _) hσ (A1.cpt K))
    (C2.isTower_A1Over K (𝟙 _)) (isPb_secL_base (𝟙 _) (𝟙 _) hσ (A1.cpt K).fbar) q _ h0
  exact h1.of_iso (((A1.cpt K).Rshriek Λ q).mapIso
    (pullSecIso Λ _ _ (EtCupA.secL_fst (𝟙 _) (𝟙 _) hσ (A1.toSpecK K)) M)).symm

include p l hl m hΛ in
/-- **`R^q f_! M` has free stalks** (over the point) when `H^q_c(M)` is finite free. -/
theorem free_abs (M : EtSh Λ (A1 K)) (q r : ℕ)
    (hB : Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ M q))) :
    FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ q).obj M) := by
  have hσ : (𝟙 (Spec (CommRingCat.of K))) ≫ 𝟙 (Spec (CommRingCat.of K)) = 𝟙 _ := Category.comp_id _
  obtain ⟨B⟩ := hB
  have h0 := freeClosed_over K Λ p l hl m hΛ (𝟙 (Spec (CommRingCat.of K)))
    ((pull (pullback.fst (A1.toSpecK K) (𝟙 (Spec (CommRingCat.of K)))) Λ).obj M) q fun s hs =>
      ⟨r, ⟨B.map (hcIsoL Λ (A1.cpt K) (pullSecIso Λ _ _ (EtOrth.fibSec_fst K (𝟙 _) s) M).symm q)⟩⟩
  have h1 := free_bc K Λ p l hl m hΛ (𝟙 (Spec (CommRingCat.of K))) (secSq (𝟙 _) (𝟙 _) hσ (A1.cpt K))
    (C2.isTower_A1Over K (𝟙 _)) (isPb_secL_base (𝟙 _) (𝟙 _) hσ (A1.cpt K).fbar) q _ h0
  exact freeClosed_of_iso Λ (((A1.cpt K).Rshriek Λ q).mapIso
    (pullSecIso Λ _ _ (EtCupA.secL_fst (𝟙 _) (𝟙 _) hσ (A1.toSpecK K)) M)) h1

instance isIso_trA : IsIso (trA K Λ p l hl m hΛ) := by
  unfold trA
  infer_instance

end Abs

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ)
  [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

omit [CharP Fq p] [DecidableEq (RatFunc Fq)] [Module.Injective Λ Λ] [Fact p.Prime] in
include Fq p l hl m hΛ in
/-- `A1Hyp` from `W∞` and the count. -/
theorem a1Hyp_of_count {M : EtSh Λ (A1 K)} (hM : IsLisseProj Λ M) (hW : EtH2W.WInf K M) (r : ℕ)
    (hB : Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ M 1))) : A1Hyp K Λ M :=
  ⟨hM, freeClosed_of_proj hM, hW, van_abs K Λ p l hl m hΛ Fq hM.isLisse hW, free_abs K Λ p l hl m hΛ M 1 r hB⟩

end RamanujanPetersson.EtCupB

end

end


