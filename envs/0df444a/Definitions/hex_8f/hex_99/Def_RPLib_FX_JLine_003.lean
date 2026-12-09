-- Prove2me | Definitions.hex_8f.hex_99.Def_RPLib_FX_JLine_003
-- name    : RPLib_FX_JLine_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:27:06.832548+00:00
-- url     : https://prove2.me/theorems/8f99497c-619a-51fb-8459-efce5ae99fbf
-- title:
--   The j-line systems W_(k,M) and the k = 2 class in H^2_c, library file 003
-- statement:
--   File 003 of the library for the j-line systems $W_{(k,M)}$ and the $k = 2$ class in $H^2_c$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S2.Torsion`: Prime-to-`p` torsion of an elliptic curve (unit S2-Torsion)
--   * `S2.GoodRedTorsion_A`: S2-GoodRedTorsion, part A: abstract reduction of `N`-torsion (O1-O3)
--   * `S2.GoodRedTorsion_B`: S2-GoodRedTorsion, part B: the `N`-division field, its cover and the lisse sheaf `E[N]` (O4-O7)
--   * `S4.Def_RP_JLine_Pts`: Points over `K̄`, the Galois action and the Tate representation (unit S4-JLine, part J3)
--   * `S4.Def_RP_JLine_W`: The induced level-`M` system `W_(k,M)` and its stalk traces (unit S4-JLine, part J5)
--   * `S4.Def_RP_JLine_H2`: The `k = 2` class in `H²_c(U ⊗ 𝔽̄_q, W_(2,M))` (unit S4-JLine, part J7)
--   * `S4.Def_RP_JLine`: S4-JLine (S4i): the j-line family, `W_(k,M)` and the `k = 2` `H²_c` class (umbrella)
--
--   **Formalization note.** One file of a library formalizing, on the $j$-line $U_j = \operatorname{Spec} \mathbb{F}_p[j, 1/(j(j-1728))]$ with the elliptic curve $E_j$ of $j$-invariant $j$, the Galois systems $W_{(k,M)}$ (the level-$M$ points of exact order $M$ modulo $\pm$, signed induced representations with coefficients $\operatorname{Sym}^{k-2}$ of the dual Tate module, as compatible families of representations over $\mathbb{Z}/\ell^n$ factoring through the division fields $K(E_j[M\ell^n])$) and the all-ones class in $H^2_c(U_j \otimes \overline{\mathbb{F}}_p, W_{(2,M)})$ (coinvariants of the geometric fundamental group). It builds on `RPLib_F2_*` and the other published `RPLib_FX_*` files it imports. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Formes modulaires et représentations l-adiques, Sém. Bourbaki 355 (1969); P. Deligne, La conjecture de Weil I, Publ. Math. IHÉS 43 (1974); J. H. Silverman, The Arithmetic of Elliptic Curves, Chapters III and VII (torsion points, Tate modules, good reduction)

import Mathlib
import Definitions.hex_72.hex_5f.Def_RPLib_F2_007
import Definitions.hex_a7.hex_4c.Def_RPLib_FX_JLine_002

/-!
# The j-line family W_(k,M) and the k = 2 class in H^2_c, library file 003

Declarations of the formalization of the lisse systems W_(k,M) on the j-line
U_j = Spec F_p[j, 1/(j(j-1728))] (the elliptic curve E_j, its torsion and Tate module, the level-M
points modulo ±, signed induced representations, Galois systems over Z/l^n) and of the all-ones
class in H^2_c(U_j ⊗ F̄_p, W_(2,M)), re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_* and the other published RPLib_FX_* files it imports.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S2.Torsion`: Prime-to-`p` torsion of an elliptic curve (unit S2-Torsion)
* `S2.GoodRedTorsion_A`: S2-GoodRedTorsion, part A: abstract reduction of `N`-torsion (O1-O3)
* `S2.GoodRedTorsion_B`: S2-GoodRedTorsion, part B: the `N`-division field, its cover and the lisse sheaf `E[N]` (O4-O7)
* `S4.Def_RP_JLine_Pts`: Points over `K̄`, the Galois action and the Tate representation (unit S4-JLine, part J3)
* `S4.Def_RP_JLine_W`: The induced level-`M` system `W_(k,M)` and its stalk traces (unit S4-JLine, part J5)
* `S4.Def_RP_JLine_H2`: The `k = 2` class in `H²_c(U ⊗ 𝔽̄_q, W_(2,M))` (unit S4-JLine, part J7)
* `S4.Def_RP_JLine`: S4-JLine (S4i): the j-line family, `W_(k,M)` and the `k = 2` `H²_c` class (umbrella)
-/

set_option autoImplicit false

-- ===== S2.Torsion =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Prime-to-`p` torsion of an elliptic curve (unit S2-Torsion)

For a Weierstrass curve `W` over a field and `n ≠ 0` in the field:
* `kummer`, `mult_formula`, `kumId`, `local_formula`: the x-only addition law and the multiplication
  formula `x(n • P) = Φₙ(x) / ΨSqₙ(x)` (proved here; Mathlib only defines the division polynomials);
* `nsmul_eq_zero_iff`: `n • (x, y) = 0 ↔ ΨSqₙ(x) = 0`;
* `card_tors` (O5): over a separably closed field, `Nat.card (tors W n) = n ^ 2`;
* `tors_equiv` (O6): over a separably closed field, `tors W n ≃+ ZMod n × ZMod n`;
* `card_tors_baseChange`, `tors_equiv_baseChange`, `card_tors_sepClosure`, `tors_equiv_sepClosure`:
  the same over any separably closed extension `L / K`, in particular `K^sep = SeparableClosure K`;
* `tors_coords_separable`, `tors_coords_separable_algClosure`, `tors_map_bijective` (O7): every
  `n`-torsion point over a separably closed `L ⊇ K` has coordinates separable over `K`; the base change
  map `E(K^sep)[n] → E(L)[n]` is bijective.

Separability argument (O5): generic fibre / Wronskian. `Φₙ - t ΨSqₙ` is monic of degree `n²` and
separable for all `t` outside a finite set (roots of the Wronskian `Φₙ'ΨSqₙ - ΦₙΨSqₙ'`, whose
`X^(2n²-2)` coefficient is `n² ≠ 0`, and the 2-torsion abscissae), so the fibre of `[n]` over `±R₀`
has `2n²` points and is two cosets of `E[n]`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace RPLib.Torsion

/-! ## Part A: the x-only (Kummer) addition law -/

section Kummer

end Kummer

/-! ## Part B: the generic multiplication formula (O2) -/

section Mult

end Mult

/-! ## Part C: universal Kummer identities via the generic point (O3) -/

section Universal

end Universal

section Generic

open WeierstrassCurve.Affine.CoordinateRing

end Generic

/-! ## Part D: the Kummer identities over every ring (O3) and the local formula (O4) -/

section GenericKum

open WeierstrassCurve.Affine.CoordinateRing

end GenericKum

section AnyRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The Kummer identities `I_n` hold over every commutative ring, for `n ≥ 1`. -/
lemma kumId (n : ℕ) (hn : 1 ≤ n) : KumId W n := by
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · rw [Nat.cast_one]; exact kumId_one W
  let φ : MvPolynomial (Fin 5) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  have hW : Wu.map φ = W := by
    ext <;> simp [Wu, φ, WeierstrassCurve.map]
  obtain ⟨h1, h2⟩ := kumId_generic n hn2
  have key : KumId (Wu.map φ) n := by
    refine ⟨?_, ?_⟩
    · simp only [map_Φ, map_ΨSq, map_b₂, map_b₄, map_b₆, map_b₈]
      have := congrArg (mapRingHom φ) h1
      simpa only [map_add, map_mul, map_pow, map_sub, map_ofNat, coe_mapRingHom,
        Polynomial.map_C, Polynomial.map_X] using this
    · simp only [map_Φ, map_ΨSq, map_b₂, map_b₄, map_b₆, map_b₈]
      have := congrArg (mapRingHom φ) h2
      simpa only [map_add, map_mul, map_pow, map_sub, map_ofNat, coe_mapRingHom,
        Polynomial.map_C, Polynomial.map_X] using this
  rwa [hW] at key

end AnyRing

section Local

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

lemma kB_vP (x : F) (n : ℕ) :
    kB W (vP W x ((n + 1 : ℕ) : ℤ)) (x, 1) = sym (vP W x ((n + 2 : ℕ) : ℤ)) (vP W x n) := by
  obtain ⟨h1, h2⟩ := kumId W (n + 1) (by omega)
  have h3 := zz_id W ((n + 1 : ℕ) : ℤ)
  have c1 : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
  have c2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [c1, c2] at h1 h2 h3
  have e1 := congrArg (eval x) h1
  have e2 := congrArg (eval x) h2
  have e3 := congrArg (eval x) h3
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_ofNat] at e1 e2 e3
  simp only [kB, sym, vP, Prod.mk.injEq]
  refine ⟨by linear_combination -e3, by linear_combination -e1, by linear_combination -e2⟩

/-- **Local multiplication formula (O4).** At every affine point, `x(nP)` is projectively
`(Φₙ(x) : ΨSqₙ(x))`. -/
theorem local_formula {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℕ) :
    ∃ c : F, c ≠ 0 ∧ xP (n • Point.some x y h) = c • vP W x n := by
  suffices H : ∀ n : ℕ, (∃ c : F, c ≠ 0 ∧ xP (n • Point.some x y h) = c • vP W x n) ∧
      (∃ c : F, c ≠ 0 ∧ xP ((n + 1) • Point.some x y h) = c • vP W x ((n + 1 : ℕ) : ℤ)) from
    (H n).1
  intro n
  induction n with
  | zero =>
    refine ⟨⟨1, one_ne_zero, ?_⟩, ⟨1, one_ne_zero, ?_⟩⟩
    · simp [vP, Φ_zero, ΨSq_zero]
    · simp [vP, Φ_one, ΨSq_one]
  | succ n ih =>
    obtain ⟨⟨c0, hc0, e0⟩, ⟨c1, hc1, e1⟩⟩ := ih
    refine ⟨⟨c1, hc1, by exact_mod_cast e1⟩, ?_⟩
    obtain ⟨μ, hμ⟩ := kummer ((n + 1) • Point.some x y h) (Point.some x y h)
    rw [← succ_nsmul, show (n + 1) • Point.some x y h - Point.some x y h = n • Point.some x y h by
      rw [succ_nsmul, add_sub_cancel_right], e0, e1, xP_some, kB_smul_left, kB_vP,
      sym_smul_right, smul_smul] at hμ
    have hv0 : vP W x n ≠ 0 := by
      intro hv; apply xP_ne_zero (n • Point.some x y h); rw [e0, hv, smul_zero]
    have hμ' := congrArg (fun q => c0⁻¹ • q) hμ
    simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hμ'
    have key := sym_cancel hv0 hμ'
    refine ⟨c0⁻¹ * (μ * c1 ^ 2), ?_, by rw [show n + 1 + 1 = n + 2 from rfl]; exact key⟩
    intro hc
    apply xP_ne_zero ((n + 1 + 1) • Point.some x y h)
    rw [show n + 1 + 1 = n + 2 from rfl, key, hc, zero_smul]

lemma vP_ne_zero {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℕ) : vP W x n ≠ 0 := by
  obtain ⟨c, -, e⟩ := local_formula h n
  intro hv; apply xP_ne_zero (n • Point.some x y h); rw [e, hv, smul_zero]

/-- `nP = 0` iff `ΨSqₙ(x) = 0`. -/
lemma nsmul_eq_zero_iff {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℕ) :
    n • Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0 := by
  obtain ⟨c, hc, e⟩ := local_formula h n
  rw [← xP_snd_eq_zero_iff, e]
  simp [vP, hc]

/-- If `nP = (x', y')` then `x' ΨSqₙ(x) = Φₙ(x)`. -/
lemma x_nsmul {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℕ) {x' y' : F}
    {h' : W.toAffine.Nonsingular x' y'} (e : n • Point.some x y h = Point.some x' y' h') :
    x' * (W.ΨSq n).eval x = (W.Φ n).eval x := by
  obtain ⟨c, hc, e2⟩ := local_formula h n
  rw [e, xP_some] at e2
  simp only [vP, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at e2
  obtain ⟨ea, eb⟩ := e2
  rw [ea]
  linear_combination -((W.Φ n).eval x) * eb

end Local

/-! ## Part E: `#E[n] = n²` over a separably closed field (O5) -/

section Torsion

end Torsion

section Quadratic

end Quadratic

section Coprime

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

lemma coprime_alg [IsAlgClosed F] [W.IsElliptic] (n : ℕ) (a : F) :
    (W.Φ n).eval a ≠ 0 ∨ (W.ΨSq n).eval a ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_y_alg W a
  have h := (Affine.equation_iff_nonsingular).mp hy
  have hv := vP_ne_zero h n
  by_contra hc
  push_neg at hc
  apply hv
  simp only [vP, hc.1, hc.2, Prod.mk_zero_zero]

end Coprime

section GroupCount

end GroupCount

section SepClosed

variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K] {W : WeierstrassCurve K}

lemma coprime_L [W.IsElliptic] (n : ℕ) (a : AlgebraicClosure K) :
    aeval a (W.Φ n) ≠ 0 ∨ aeval a (W.ΨSq n) ≠ 0 := by
  classical
  have := coprime_alg (W := W.map (algebraMap K (AlgebraicClosure K))) n a
  simpa only [map_Φ, map_ΨSq, eval_map_algebraMap] using this

/-- **O5.** Over a separably closed field, `#E[n] = n²` when `n ≠ 0` in the field. -/
theorem card_tors [W.IsElliptic] (n : ℕ) (hnK : (n : K) ≠ 0) :
    Nat.card (tors W n) = n ^ 2 := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; exact hnK Nat.cast_zero
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn
  · rw [one_pow, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨0⟩⟩
    have ha := a.2; have hb := b.2
    rw [mem_tors, one_smul] at ha hb
    rw [ha, hb]
  haveI := infinite_of_isSepClosed (K := K)
  have ιinj : Function.Injective (algebraMap K (AlgebraicClosure K)) := (algebraMap K _).injective
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = n ^ 2 := ⟨_, rfl⟩
  have hN : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n
  let g : AlgebraicClosure K → AlgebraicClosure K := fun a => aeval a (W.Φ n) / aeval a (W.ΨSq n)
  have hΨ2 : W.Ψ₂Sq ≠ 0 := Ψ₂Sq_ne_zero_of_elliptic W
  let B : Finset (AlgebraicClosure K) := ((wr W n).map (algebraMap K (AlgebraicClosure K))).roots.toFinset.image g ∪
    (W.Ψ₂Sq.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.image g ∪ (W.Ψ₂Sq.map (algebraMap K (AlgebraicClosure K))).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (B.preimage (algebraMap K (AlgebraicClosure K)) ιinj.injOn)
  rw [Finset.mem_preimage] at ht
  have mem_root : ∀ (p : K[X]) (a : AlgebraicClosure K), p ≠ 0 → aeval a p = 0 → a ∈ (p.map (algebraMap K (AlgebraicClosure K))).roots.toFinset := by
    intro p a hp ha
    rw [Multiset.mem_toFinset, mem_roots_map hp, ← aeval_def]; exact ha
  -- the polynomial `f_t = Φₙ - t ΨSqₙ`
  set f := W.Φ n - C t * W.ΨSq n with hf
  have dΦ : (W.Φ n).natDegree = N := by rw [W.natDegree_Φ, hN, hNdef]
  have dΨ : (C t * W.ΨSq n).natDegree < N := by
    have := W.natDegree_ΨSq_le (n : ℤ); rw [hN] at this
    have h4 : 4 ≤ N := by rw [hNdef]; nlinarith
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have hmon : f.Monic := by
    have hΦm : (W.Φ n).Monic := by
      rw [Monic, leadingCoeff, dΦ, hNdef]; have := W.coeff_Φ (n : ℤ); rwa [hN] at this
    exact hΦm.sub_of_left (degree_lt_degree (by rw [dΦ]; exact dΨ))
  have hfdeg : f.natDegree = N := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt (by rw [dΦ]; exact dΨ), dΦ]
  have hf0 : f ≠ 0 := hmon.ne_zero
  -- separability of `f_t`
  have hsep : f.Separable := by
    rw [separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := AlgebraicClosure K) _ _).mpr ?_
    intro a
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    have hd : derivative f = derivative (W.Φ n) - C t * derivative (W.ΨSq n) := by
      rw [hf, derivative_sub, derivative_C_mul]
    rw [hd] at h2
    simp only [hf, map_sub, map_mul, aeval_C] at h1 h2
    have hΨa : aeval a (W.ΨSq n) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at h1
      rcases coprime_L (W := W) n a with h | h <;> exact h (by assumption)
    have hw : aeval a (wr W n) = 0 := by
      simp only [wr, map_sub, map_mul]
      linear_combination aeval a (W.ΨSq n) * h2 - aeval a (derivative (W.ΨSq n)) * h1
    have hga : g a = algebraMap K (AlgebraicClosure K) t := by
      simp only [g]; rw [div_eq_iff hΨa]; linear_combination h1
    apply ht
    rw [← hga]
    simp only [B, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl ⟨a, mem_root _ _ (wr_ne_zero n hn hnK) hw, rfl⟩)
  have hsplit : f.Splits := IsSepClosed.splits_of_separable f hsep
  set S := f.roots.toFinset with hS
  have hScard : S.card = N := by
    rw [hS, Multiset.toFinset_card_of_nodup (nodup_roots hsep), splits_iff_card_roots.mp hsplit,
      hfdeg]
  -- facts at the roots
  have root_facts : ∀ r ∈ S, (W.ΨSq n).eval r ≠ 0 ∧ fx W r ≠ 0 ∧
      (W.Φ n).eval r = t * (W.ΨSq n).eval r := by
    intro r hr
    rw [hS, Multiset.mem_toFinset, mem_roots hf0, IsRoot.def, hf, eval_sub, eval_mul, eval_C,
      sub_eq_zero] at hr
    have hΨr : (W.ΨSq n).eval r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      have := coprime_L (W := W) n (algebraMap K (AlgebraicClosure K) r)
      simp only [aeval_algebraMap_apply_eq_algebraMap_eval, hr, h0, map_zero, ne_eq,
        not_true_eq_false, or_self] at this
    refine ⟨hΨr, ?_, hr⟩
    intro hfx
    apply ht
    have hga : g (algebraMap K (AlgebraicClosure K) r) = algebraMap K (AlgebraicClosure K) t := by
      simp only [g, aeval_algebraMap_apply_eq_algebraMap_eval, hr, map_mul]
      exact mul_div_cancel_right₀ _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hΨr)
    rw [← hga]
    simp only [B, Finset.mem_union, Finset.mem_image]
    refine Or.inl (Or.inr ⟨algebraMap K (AlgebraicClosure K) r, mem_root _ _ hΨ2 ?_, rfl⟩)
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, eval_Ψ₂Sq, hfx, map_zero]
  -- the base point `R₀` above `t`
  have hft : fx W t ≠ 0 := by
    intro h0
    apply ht
    simp only [B, Finset.mem_union]
    refine Or.inr (mem_root _ _ hΨ2 ?_)
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, eval_Ψ₂Sq, h0, map_zero]
  obtain ⟨y0, hy0⟩ := exists_y_sep W t hft
  have h0 : W.toAffine.Nonsingular t y0 := (Affine.equation_iff_nonsingular).mp hy0
  have hR0 : Point.some t y0 h0 ≠ -Point.some t y0 h0 := by
    intro e
    rw [Point.neg_some] at e
    simp only [Point.some.injEq, true_and] at e
    have h1 := (yψ_eq_zero_iff (W := W)).mpr e
    have h2 := yψ_sq (W := W) hy0
    rw [h1] at h2
    exact hft (by rw [← h2]; ring)
  -- the points above the roots
  choose yr hyr using fun r : S => exists_y_sep W r (root_facts r r.2).2.1
  have hNr : ∀ r : S, W.toAffine.Nonsingular r (yr r) :=
    fun r => (Affine.equation_iff_nonsingular).mp (hyr r)
  let Pt : S × Bool → W.toAffine.Point := fun p =>
    bif p.2 then Point.some _ _ (hNr p.1) else -Point.some _ _ (hNr p.1)
  have hPt_inj : Function.Injective Pt := by
    rintro ⟨r, b⟩ ⟨s, c⟩ e
    have hr2 := (root_facts r r.2).2.1
    cases b <;> cases c <;> simp only [Pt, cond_true, cond_false, neg_inj,
      Point.neg_some, Point.some.injEq] at e
    · obtain ⟨e1, -⟩ := e; rw [Subtype.ext e1]
    · exfalso
      obtain ⟨e1, e2⟩ := e
      have e1' : r = s := Subtype.ext e1
      subst e1'
      have h1 := (yψ_eq_zero_iff (W := W)).mpr e2.symm
      have h2 := yψ_sq (W := W) (hyr r)
      rw [h1] at h2
      exact hr2 (by rw [← h2]; ring)
    · exfalso
      obtain ⟨e1, e2⟩ := e
      have e1' : r = s := Subtype.ext e1
      subst e1'
      have h1 := (yψ_eq_zero_iff (W := W)).mpr e2
      have h2 := yψ_sq (W := W) (hyr r)
      rw [h1] at h2
      exact hr2 (by rw [← h2]; ring)
    · obtain ⟨e1, -⟩ := e; rw [Subtype.ext e1]
  -- `nP = ±R₀` exactly for the points above the roots
  have fibre : ∀ P : W.toAffine.Point, (n • P = Point.some t y0 h0 ∨ n • P = -Point.some t y0 h0) ↔ P ∈ Set.range Pt := by
    intro P
    constructor
    · intro hP
      rcases P with _ | ⟨r, y, hry⟩
      · exfalso
        rw [← Point.zero_def, nsmul_zero] at hP
        rcases hP with e | e
        · exact Point.some_ne_zero h0 e.symm
        · rw [Point.neg_some] at e; exact Point.some_ne_zero _ e.symm
      have hrt : t * (W.ΨSq n).eval r = (W.Φ n).eval r := by
        rcases hP with e | e
        · exact x_nsmul hry n e
        · rw [Point.neg_some] at e; exact x_nsmul hry n e
      have hrS : r ∈ S := by
        rw [hS, Multiset.mem_toFinset, mem_roots hf0, IsRoot.def, hf, eval_sub, eval_mul, eval_C,
          hrt, sub_self]
      rcases some_eq_or_neg (hNr ⟨r, hrS⟩) hry with e | e
      · exact ⟨(⟨r, hrS⟩, true), by simp only [Pt, cond_true]; exact e.symm⟩
      · exact ⟨(⟨r, hrS⟩, false), by simp only [Pt, cond_false]; exact e.symm⟩
    · rintro ⟨⟨r, b⟩, rfl⟩
      obtain ⟨hΨr, -, hΦr⟩ := root_facts r r.2
      have key : n • Point.some _ _ (hNr r) = Point.some t y0 h0 ∨ n • Point.some _ _ (hNr r) = -Point.some t y0 h0 := by
        have hne : n • Point.some _ _ (hNr r) ≠ 0 := by
          rw [Ne, nsmul_eq_zero_iff]; exact hΨr
        rcases hQ : n • Point.some _ _ (hNr r) with _ | ⟨x', y', h'⟩
        · exact absurd hQ hne
        have hx := x_nsmul (hNr r) n hQ
        rw [hΦr] at hx
        have hx' : x' = t := mul_right_cancel₀ hΨr hx
        subst hx'
        exact some_eq_or_neg h0 h'
      cases b
      · simp only [Pt, cond_false, smul_neg, neg_inj]
        rcases key with e | e
        · right; rw [e]
        · left; rw [e, neg_neg]
      · simp only [Pt, cond_true]; exact key
  have hTc : Nat.card (Set.range Pt) = 2 * N := by
    rw [Nat.card_range_of_injective hPt_inj, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_bool, hScard]; ring
  have := card_ker_of_fibres n (Point.some t y0 h0) hR0 (Set.range Pt) (fun P => (fibre P).symm) hTc
    (by rw [hNdef]; exact pow_pos (by omega) 2)
  rw [← hNdef, ← this]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun P => mem_tors))

end SepClosed

/-! ## Part F: `E[n] ≃+ (ℤ/n)²` (O6) -/

section GroupStructure

end GroupStructure

section TorsStructure

variable {F : Type*} [Field F] [DecidableEq F]

variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K] {W : WeierstrassCurve K}

lemma finite_tors [W.IsElliptic] (n : ℕ) (hnK : (n : K) ≠ 0) : Finite (tors W n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hnK Nat.cast_zero
  exact Nat.finite_of_card_ne_zero (by rw [card_tors n hnK]; exact pow_ne_zero 2 hn0)

/-- **O6.** Over a separably closed field, `E[n] ≃+ (ℤ/n)²` when `n ≠ 0` in the field. -/
theorem tors_equiv [W.IsElliptic] (n : ℕ) (hnK : (n : K) ≠ 0) :
    Nonempty (tors W n ≃+ ZMod n × ZMod n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hnK Nat.cast_zero)
  haveI := finite_tors (W := W) n hnK
  refine nonempty_equiv_zmod_sq n hn0 (fun g => Subtype.ext ?_) (fun d hd => ?_)
  · rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    exact mem_tors.mp g.2
  · have hdK : (d : K) ≠ 0 := by
      obtain ⟨c, rfl⟩ := hd
      rw [Nat.cast_mul] at hnK
      exact left_ne_zero_of_mul hnK
    rw [card_sub_tors hd, card_tors d hdK]

end TorsStructure

/-! ## Part G: torsion over a separable closure (O7) -/

section SepCoords

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

variable (L : Type*) [Field L] [Algebra K L] [IsSepClosed L] [DecidableEq L]

/-- `#E(L)[n] = n²` for the base change to any separably closed extension `L`. -/
theorem card_tors_baseChange [W.IsElliptic] (n : ℕ) (hnK : (n : K) ≠ 0) :
    Nat.card (tors (W.baseChange L) n) = n ^ 2 :=
  card_tors n (natCast_ne_zero_of_algebra L hnK)

/-- **O7.** If `L ⊇ K` is separably closed and `n ≠ 0` in `K`, every `n`-torsion point of `E(L)`
has both coordinates separable over `K` (they lie in the separable closure of `K` in `L`).
Proof: `E(K^sep)[n] → E(L)[n]` is injective and both sides have `n²` points. -/
theorem tors_coords_separable [W.IsElliptic] (n : ℕ) (hnK : (n : K) ≠ 0) {x y : L}
    (h : (W.baseChange L).toAffine.Nonsingular x y)
    (hP : (Point.some x y h : (W.baseChange L).toAffine.Point) ∈ tors (W.baseChange L) n) :
    IsSeparable K x ∧ IsSeparable K y := by
  classical
  let S := separableClosure K L
  haveI : IsSepClosed S := IsSepClosure.sep_closed K
  let φ := Point.map (W' := W.toAffine) S.val
  let g : tors (W.baseChange S) n → tors (W.baseChange L) n := fun Q =>
    ⟨φ Q.1, by
      rw [mem_tors, ← map_nsmul, mem_tors.mp Q.2]
      exact map_zero φ⟩
  have hginj : Function.Injective g := by
    intro Q₁ Q₂ hQ
    exact Subtype.ext (Point.map_injective (W' := W.toAffine) S.val (congrArg Subtype.val hQ))
  haveI : Finite (tors (W.baseChange L) n) := finite_tors n (natCast_ne_zero_of_algebra L hnK)
  have hgbij : Function.Bijective g := hginj.bijective_of_nat_card_le (by
    rw [card_tors_baseChange W L n hnK, card_tors_baseChange W S n hnK])
  obtain ⟨⟨Q, hQm⟩, hQ⟩ := hgbij.2 ⟨Point.some x y h, hP⟩
  have hQ' := congrArg Subtype.val hQ
  rcases Q with _ | ⟨x', y', h'⟩
  · exact absurd hQ'.symm (Point.some_ne_zero h)
  · change Point.some _ _ _ = Point.some x y h at hQ'
    rw [Point.some.injEq] at hQ'
    obtain ⟨hx, hy⟩ := hQ'
    refine ⟨?_, ?_⟩
    · rw [← mem_separableClosure_iff, ← hx]
      exact x'.2
    · rw [← mem_separableClosure_iff, ← hy]
      exact y'.2

end SepCoords

section SepClosureK

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

open scoped Classical in
/-- `n`-torsion points over an algebraic closure have coordinates in `K^sep`. -/
theorem tors_coords_separable_algClosure [W.IsElliptic] (n : ℕ) (hnK : (n : K) ≠ 0)
    {x y : AlgebraicClosure K} (h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x y)
    (hP : (Point.some x y h : (W.baseChange (AlgebraicClosure K)).toAffine.Point) ∈
      tors (W.baseChange (AlgebraicClosure K)) n) :
    IsSeparable K x ∧ IsSeparable K y :=
  tors_coords_separable W _ n hnK h hP

end SepClosureK

end RPLib.Torsion


end

-- ===== S2.GoodRedTorsion_A =====
section

/-! # S2-GoodRedTorsion, part A: abstract reduction of `N`-torsion (O1-O3)

`R` a ring, `W/R` elliptic, `L` a field over `R`, `O ⊆ L` an `R`-subalgebra, `π : O → k` to an algebraically
closed field.  Under the standing hypotheses `Good` (torsion coordinates in `O`, `#E[N](L) = N²`, `ΨSq_N` splits over
`L` and its roots lift to points) the coordinatewise reduction `E[N](L) → E[N](k)` is a bijective group
homomorphism, compatible with automorphisms preserving `O`. -/

set_option autoImplicit false

open Polynomial WeierstrassCurve WeierstrassCurve.Affine RPLib.Torsion

namespace RamanujanPetersson.GoodRed

section Reduction

variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
  {L : Type} [Field L] [Algebra R L] [DecidableEq L] (O : Subalgebra R L)
  {k : Type} [Field k] [IsAlgClosed k] [Algebra R k] [DecidableEq k] (π : O →ₐ[R] k)
  (N : ℕ) [NeZero N]

/-- O1: reduction maps `N`-torsion to `N`-torsion. -/
lemma red_mem (hG : Good W O N) {P : (W.baseChange L).toAffine.Point}
    (hP : P ∈ tors (W.baseChange L) N) : red W O π P ∈ tors (W.baseChange k) N := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (tors (W.baseChange k) N).zero_mem
  · obtain ⟨hx, hy⟩ := hG.coords x y h hP
    rw [red_some W O π h hx hy, mem_tors, RPLib.Torsion.nsmul_eq_zero_iff, eval_ΨSq_bc]
    rw [mem_tors, RPLib.Torsion.nsmul_eq_zero_iff, eval_ΨSq_bc] at hP
    have h0 : aeval (⟨x, hx⟩ : O) (W.ΨSq N) = 0 := by
      apply Subtype.val_injective
      have e := Polynomial.aeval_algHom_apply O.val (⟨x, hx⟩ : O) (W.ΨSq N)
      simp only [Subalgebra.coe_val] at e
      rw [ZeroMemClass.coe_zero, ← hP]
      exact e.symm
    rw [Polynomial.aeval_algHom_apply, h0, map_zero]

/-- Reduction on `N`-torsion, as a function. -/
noncomputable def redF (hG : Good W O N) :
    tors (W.baseChange L) N → tors (W.baseChange k) N :=
  fun P => ⟨red W O π P.1, red_mem W O π N hG P.2⟩

lemma red_surj (hG : Good W O N) : Function.Surjective (redF W O π N hG) := by
  rintro ⟨Q, hQ⟩
  rcases Q with _ | ⟨xb, yb, hb⟩
  · exact ⟨0, rfl⟩
  have hQ' := hQ
  rw [mem_tors, RPLib.Torsion.nsmul_eq_zero_iff, eval_ΨSq_bc] at hQ'
  -- the polynomial over `O`
  set f : R[X] := W.ΨSq N with hf
  set fO : O[X] := f.map (algebraMap R O) with hfO
  have hmapL : fO.map (algebraMap O L) = f.map (algebraMap R L) := by
    rw [hfO, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  -- roots over `L` are torsion `x`-coordinates, hence in `O`
  have hrootO : ∀ v : L, (f.map (algebraMap R L)).eval v = 0 →
      v ∈ O ∧ ∃ (y : L) (h : (W.baseChange L).toAffine.Nonsingular v y),
        N • (Point.some v y h : (W.baseChange L).toAffine.Point) = 0 ∧ y ∈ O := by
    intro v hv
    obtain ⟨y, hy⟩ := hG.lift v hv
    have hns : (W.baseChange L).toAffine.Nonsingular v y := equation_iff_nonsingular.mp hy
    have htor : N • (Point.some v y hns : (W.baseChange L).toAffine.Point) = 0 := by
      rw [RPLib.Torsion.nsmul_eq_zero_iff, eval_ΨSq_bc, ← eval_map_algebraMap]
      exact hv
    obtain ⟨h1, h2⟩ := hG.coords v y hns htor
    exact ⟨h1, y, hns, htor, h2⟩
  have hsplitO : fO.Splits := by
    refine Splits.of_splits_map_of_injective (i := algebraMap O L) Subtype.val_injective ?_ ?_
    · rw [hmapL]; exact hG.splits
    · intro a ha
      rw [hmapL] at ha
      have hne : f.map (algebraMap R L) ≠ 0 := by
        intro h0; rw [h0] at ha; simp at ha
      have hv := (mem_roots hne).mp ha
      exact ⟨⟨a, (hrootO a hv).1⟩, rfl⟩
  have hprod := hsplitO.eq_prod_roots
  -- map to `k`
  have hk : f.map (algebraMap R k) = fO.map (π : O →+* k) := by
    rw [hfO, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hk2 : f.map (algebraMap R k) =
      C (π fO.leadingCoeff) * (fO.roots.map (fun r => X - C (π r))).prod := by
    rw [hk]
    conv_lhs => rw [hprod]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have hfk0 : f.map (algebraMap R k) ≠ 0 := by
    have := (W.baseChange k).ΨSq_ne_zero (n := (N : ℤ)) (by exact_mod_cast natCast_ne_zero_of_good W O N hG k)
    rwa [WeierstrassCurve.baseChange, map_ΨSq] at this
  have hev : (f.map (algebraMap R k)).eval xb = 0 := by rw [eval_map_algebraMap]; exact hQ'
  rw [hk2, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at hev
  have hlc : π fO.leadingCoeff ≠ 0 := by
    intro h0; apply hfk0; rw [hk2, h0, C_0, zero_mul]
  have hz := (mul_eq_zero.mp hev).resolve_left hlc
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hz
  obtain ⟨r, hr, hr0⟩ := hz
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hr0
  have hxb : xb = π r := sub_eq_zero.mp hr0
  -- `r` is a root over `L`
  have hfO0 : fO ≠ 0 := by
    intro h0; apply hfk0; rw [hk, h0, Polynomial.map_zero]
  have hrL : (f.map (algebraMap R L)).eval (r : L) = 0 := by
    have h1 : aeval r f = 0 := by
      have := (mem_roots hfO0).mp hr
      rwa [IsRoot.def, hfO, eval_map_algebraMap] at this
    rw [eval_map_algebraMap]
    have e := Polynomial.aeval_algHom_apply O.val r f
    simp only [Subalgebra.coe_val] at e
    rw [e, h1, ZeroMemClass.coe_zero]
  obtain ⟨-, y, hy, htor, hyO⟩ := hrootO (r : L) hrL
  have hPm : (Point.some (r : L) y hy : (W.baseChange L).toAffine.Point) ∈ tors (W.baseChange L) N := htor
  subst hxb
  rcases some_eq_or_neg (redNS (a := r) (b := ⟨y, hyO⟩) hy) hb with e | e
  · refine ⟨⟨_, hPm⟩, Subtype.ext ?_⟩
    show red W O π (Point.some (r : L) y hy) = _
    rw [red_some W O π hy r.2 hyO]
    exact e.symm
  · refine ⟨⟨_, (tors _ N).neg_mem hPm⟩, Subtype.ext ?_⟩
    show red W O π (-(Point.some (r : L) y hy)) = _
    rw [red_neg_some W O π hy r.2 hyO, red_some W O π hy r.2 hyO]
    exact e.symm

/-- O2: reduction is a bijection on `N`-torsion. -/
theorem redF_bijective (hG : Good W O N) : Function.Bijective (redF W O π N hG) := by
  haveI : Finite (tors (W.baseChange L) N) :=
    Nat.finite_of_card_ne_zero (by rw [hG.card]; exact pow_ne_zero 2 (NeZero.ne N))
  refine (red_surj W O π N hG).bijective_of_nat_card_le ?_
  rw [hG.card, card_tors N (natCast_ne_zero_of_good W O N hG k)]

/-- O3: reduction is additive on `N`-torsion. -/
lemma red_add (hG : Good W O N) (P1 P2 : tors (W.baseChange L) N) :
    redF W O π N hG (P1 + P2) = redF W O π N hG P1 + redF W O π N hG P2 := by
  have inj := (redF_bijective W O π N hG).1
  obtain ⟨P1, m1⟩ := P1
  obtain ⟨P2, m2⟩ := P2
  apply Subtype.ext
  show red W O π (P1 + P2) = red W O π P1 + red W O π P2
  rcases P1 with _ | ⟨x1, y1, h1⟩
  · change red W O π (0 + P2) = 0 + red W O π P2
    rw [zero_add, zero_add]
  rcases P2 with _ | ⟨x2, y2, h2⟩
  · change red W O π (Point.some x1 y1 h1 + 0) = red W O π (Point.some x1 y1 h1) + 0
    rw [add_zero, add_zero]
  obtain ⟨hx1, hy1⟩ := hG.coords x1 y1 h1 m1
  obtain ⟨hx2, hy2⟩ := hG.coords x2 y2 h2 m2
  by_cases hA : x1 = x2 ∧ y1 = (W.baseChange L).toAffine.negY x2 y2
  · rw [Point.add_of_Y_eq hA.1 hA.2, red_zero, red_some W O π h1 hx1 hy1, red_some W O π h2 hx2 hy2,
      Point.add_of_Y_eq]
    · exact congrArg π (Subtype.ext hA.1)
    · exact pi_negY (a := ⟨x2, hx2⟩) (b := ⟨y2, hy2⟩) (c := ⟨y1, hy1⟩) hA.2
  have hA' : ¬(π ⟨x1, hx1⟩ = π ⟨x2, hx2⟩ ∧
      π ⟨y1, hy1⟩ = (W.baseChange k).toAffine.negY (π ⟨x2, hx2⟩) (π ⟨y2, hy2⟩)) := by
    rintro ⟨ex, ey⟩
    have e0 : redF W O π N hG ⟨_, m1⟩ = redF W O π N hG ⟨_, (tors _ N).neg_mem m2⟩ := by
      apply Subtype.ext
      show red W O π (Point.some x1 y1 h1) = red W O π (-(Point.some x2 y2 h2))
      rw [red_neg_some W O π h2 hx2 hy2, red_some W O π h1 hx1 hy1, red_some W O π h2 hx2 hy2,
        Point.neg_some]
      exact some_congr' ex ey
    have e1 : Point.some x1 y1 h1 = -Point.some x2 y2 h2 := congrArg Subtype.val (inj e0)
    rw [Point.neg_some] at e1
    exact hA (Point.some.inj e1)
  have m3 := (tors (W.baseChange L) N).add_mem m1 m2
  rw [Point.add_some hA] at m3
  obtain ⟨hx3, hy3⟩ := hG.coords _ _ _ m3
  rw [Point.add_some hA, red_some W O π _ hx3 hy3, red_some W O π h1 hx1 hy1,
    red_some W O π h2 hx2 hy2, Point.add_some hA']
  by_cases hx : x1 = x2
  · have hy : y1 ≠ (W.baseChange L).toAffine.negY x2 y2 := fun hy => hA ⟨hx, hy⟩
    have hyy : y1 = y2 := Y_eq_of_Y_ne h1.1 h2.1 hx hy
    subst hx hyy
    have hyk : π ⟨y1, hy1⟩ ≠ (W.baseChange k).toAffine.negY (π ⟨x1, hx1⟩) (π ⟨y1, hy1⟩) :=
      fun h => hA' ⟨rfl, h⟩
    set n : O := 3 * ⟨x1, hx1⟩ ^ 2 + 2 * algebraMap R O W.a₂ * ⟨x1, hx1⟩ + algebraMap R O W.a₄ -
      algebraMap R O W.a₁ * ⟨y1, hy1⟩ with hn
    set d : O := ⟨y1, hy1⟩ - (-⟨y1, hy1⟩ - algebraMap R O W.a₁ * ⟨x1, hx1⟩ - algebraMap R O W.a₃)
      with hd
    have h3 : ((3 : O) : L) = 3 := map_ofNat O.val 3
    have h2' : ((2 : O) : L) = 2 := map_ofNat O.val 2
    have hdL : (d : L) = y1 - (W.baseChange L).toAffine.negY x1 y1 := by
      rw [hd]; push_cast
      simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]
    have hdk : π d = π ⟨y1, hy1⟩ - (W.baseChange k).toAffine.negY (π ⟨x1, hx1⟩) (π ⟨y1, hy1⟩) := by
      rw [hd]
      simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃, map_sub, map_neg, map_mul,
        AlgHom.commutes]
    have hd0 : (d : L) ≠ 0 := by rw [hdL]; exact sub_ne_zero.mpr hy
    have hπd : π d ≠ 0 := by rw [hdk]; exact sub_ne_zero.mpr hyk
    obtain ⟨ex, ey⟩ := red_addXY (x1 := ⟨x1, hx1⟩) (x2 := ⟨x1, hx1⟩) (y1 := ⟨y1, hy1⟩)
      (x3 := ⟨_, hx3⟩) (y3 := ⟨_, hy3⟩) (n := n) (d := d)
      (ℓ := (W.baseChange L).toAffine.slope x1 x1 y1 y1)
      (ℓk := (W.baseChange k).toAffine.slope (π ⟨x1, hx1⟩) (π ⟨x1, hx1⟩) (π ⟨y1, hy1⟩) (π ⟨y1, hy1⟩))
      hd0 hπd
      (by rw [slope_of_Y_ne rfl hy, hdL, hn]; push_cast
          simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₄, h3, h2'])
      (by rw [slope_of_Y_ne rfl hyk, hdk, hn]
          simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₄, map_sub, map_add, map_mul,
            map_pow, map_ofNat, AlgHom.commutes])
      rfl rfl
    exact some_congr' ex ey
  · have hxk : π ⟨x1, hx1⟩ ≠ π ⟨x2, hx2⟩ := by
      intro ex
      rcases Y_eq_of_X_eq (redNS (π := π) (a := ⟨x1, hx1⟩) (b := ⟨y1, hy1⟩) h1).1
        (redNS (π := π) (a := ⟨x2, hx2⟩) (b := ⟨y2, hy2⟩) h2).1 ex with ey | ey
      · have e0 : redF W O π N hG ⟨_, m1⟩ = redF W O π N hG ⟨_, m2⟩ := by
          apply Subtype.ext
          show red W O π (Point.some x1 y1 h1) = red W O π (Point.some x2 y2 h2)
          rw [red_some W O π h1 hx1 hy1, red_some W O π h2 hx2 hy2]
          exact some_congr' ex ey
        have e1 := congrArg Subtype.val (inj e0)
        simp only [Point.some.injEq] at e1
        exact hx e1.1
      · exact hA' ⟨ex, ey⟩
    obtain ⟨ex, ey⟩ := red_addXY (x1 := ⟨x1, hx1⟩) (x2 := ⟨x2, hx2⟩) (y1 := ⟨y1, hy1⟩)
      (x3 := ⟨_, hx3⟩) (y3 := ⟨_, hy3⟩) (n := ⟨y1, hy1⟩ - ⟨y2, hy2⟩) (d := ⟨x1, hx1⟩ - ⟨x2, hx2⟩)
      (ℓ := (W.baseChange L).toAffine.slope x1 x2 y1 y2)
      (ℓk := (W.baseChange k).toAffine.slope (π ⟨x1, hx1⟩) (π ⟨x2, hx2⟩) (π ⟨y1, hy1⟩) (π ⟨y2, hy2⟩))
      (by push_cast; exact sub_ne_zero.mpr hx) (by rw [map_sub]; exact sub_ne_zero.mpr hxk)
      (by rw [slope_of_X_ne hx]; push_cast; rfl)
      (by rw [slope_of_X_ne hxk, map_sub, map_sub])
      rfl rfl
    exact some_congr' ex ey

/-- O1-O3: the reduction homomorphism on `N`-torsion. -/
noncomputable def redT (hG : Good W O N) : tors (W.baseChange L) N →+ tors (W.baseChange k) N :=
  AddMonoidHom.mk' (redF W O π N hG) (red_add W O π N hG)

lemma redT_apply (hG : Good W O N) (P : tors (W.baseChange L) N) :
    (redT W O π N hG P : (W.baseChange k).toAffine.Point) = red W O π P.1 := rfl

theorem redT_bijective (hG : Good W O N) : Function.Bijective (redT W O π N hG) :=
  redF_bijective W O π N hG

end Reduction

end RamanujanPetersson.GoodRed


end

-- ===== S2.GoodRedTorsion_B =====
section

/-! # S2-GoodRedTorsion, part B: the `N`-division field, its cover and the lisse sheaf `E[N]` (O4-O7)

`A` an integrally closed noetherian domain with fraction field `K`, `W/A` elliptic (good reduction at every prime),
`N` a unit of `A`.  The field `K(E[N]) ⊆ K̄` generated by the `N`-torsion coordinates is finite Galois over `K`, its
torsion coordinates are integral over `A`, and every inertia group of the integral closure of `A` in it is trivial
(reduction of torsion is injective, part A).  So it is a `GalCover` of `Spec A`, carrying the lisse `ℤ/N`-sheaf
`E[N]`. -/

set_option autoImplicit false

open Polynomial WeierstrassCurve WeierstrassCurve.Affine RPLib.Torsion

namespace RamanujanPetersson.GoodRed

/-! ## O4: torsion coordinates are integral -/

section Integral

end Integral

/-! ## Torsion maps between base changes -/

section TorsMap

end TorsMap

/-! ## O5: the division field -/

section Cover

open scoped Classical

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  (W : WeierstrassCurve A) [W.IsElliptic] (N : ℕ) [NeZero N]

variable {K W N}

lemma tors_iff_Ω {x y : AlgebraicClosure K}
    (h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x y) :
    N • (Point.some x y h : (W.baseChange (AlgebraicClosure K)).toAffine.Point) = 0 ↔
      aeval x (W.ΨSq N) = 0 := by
  rw [RPLib.Torsion.nsmul_eq_zero_iff, eval_ΨSq_bc]

lemma mem_torsCoords {x y : AlgebraicClosure K}
    (h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x y) (hP : aeval x (W.ΨSq N) = 0) :
    x ∈ torsCoords K W N ∧ y ∈ torsCoords K W N :=
  ⟨⟨x, y, h, (tors_iff_Ω h).mpr hP, Or.inl rfl⟩, ⟨x, y, h, (tors_iff_Ω h).mpr hP, Or.inr rfl⟩⟩

lemma torsCoords_finite (hN : IsUnit (N : A)) : (torsCoords K W N).Finite := by
  have hNΩ := natCast_ne_zero_of_unit hN (AlgebraicClosure K)
  haveI := finite_tors (W := W.baseChange (AlgebraicClosure K)) N hNΩ
  have hfin : (⋃ P : tors (W.baseChange (AlgebraicClosure K)) N, ptCoords P.1).Finite := by
    refine Set.finite_iUnion (fun P => ?_)
    rcases P with ⟨_ | ⟨x, y, h⟩, hP⟩
    · exact Set.finite_empty
    · exact (Set.finite_singleton y).insert x
  refine hfin.subset ?_
  rintro z ⟨x, y, h, hP, hz⟩
  refine Set.mem_iUnion.mpr ⟨⟨Point.some x y h, hP⟩, ?_⟩
  rcases hz with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

theorem torsField_finiteDimensional (hN : IsUnit (N : A)) : FiniteDimensional K (torsField K W N) := by
  haveI := (torsCoords_finite (K := K) (W := W) hN).to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)

theorem torsField_isSeparable (hN : IsUnit (N : A)) : Algebra.IsSeparable K (torsField K W N) := by
  rw [torsField, IntermediateField.isSeparable_adjoin_iff_isSeparable]
  rintro z ⟨x, y, h, hP, hz⟩
  have hNK : (N : K) ≠ 0 := natCast_ne_zero_of_unit hN K
  have hbc : (W.baseChange K).baseChange (AlgebraicClosure K) = W.baseChange (AlgebraicClosure K) :=
    W.map_baseChange (Algebra.ofId K (AlgebraicClosure K))
  have h' : ((W.baseChange K).baseChange (AlgebraicClosure K)).toAffine.Nonsingular x y := by
    rw [hbc]; exact h
  have hP' : (Point.some x y h' : ((W.baseChange K).baseChange (AlgebraicClosure K)).toAffine.Point) ∈
      tors ((W.baseChange K).baseChange (AlgebraicClosure K)) N := by
    rw [mem_tors, RPLib.Torsion.nsmul_eq_zero_iff, hbc]
    exact (RPLib.Torsion.nsmul_eq_zero_iff h N).mp hP
  have hs := tors_coords_separable_algClosure (W.baseChange K) N hNK h' hP'
  rcases hz with rfl | rfl
  exacts [hs.1, hs.2]

theorem torsField_isGalois (hN : IsUnit (N : A)) : IsGalois K (torsField K W N) :=
  haveI := torsField_isSeparable (K := K) (W := W) hN
  haveI := torsField_normal (K := K) (W := W) (N := N)
  IsGalois.mk

/-- Points of `E[N](K̄)` come from `E[N](K(E[N]))`. -/
lemma exists_torsT {x y : AlgebraicClosure K}
    (h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x y)
    (hP : N • (Point.some x y h : (W.baseChange (AlgebraicClosure K)).toAffine.Point) = 0) :
    ∃ (hx : x ∈ torsField K W N) (hy : y ∈ torsField K W N)
      (h' : (W.baseChange (torsField K W N)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩),
      (Point.some _ _ h' : (W.baseChange (torsField K W N)).toAffine.Point) ∈
        tors (W.baseChange (torsField K W N)) N := by
  have hP' : aeval x (W.ΨSq N) = 0 := (tors_iff_Ω h).mp hP
  obtain ⟨hx, hy⟩ := mem_torsCoords h hP'
  have hxT := mem_torsField hx
  have hyT := mem_torsField hy
  have h' : (W.baseChange (torsField K W N)).toAffine.Nonsingular ⟨x, hxT⟩ ⟨y, hyT⟩ :=
    (W.toAffine.baseChange_nonsingular (f := (torsField K W N).val.restrictScalars A)
      ((torsField K W N).val.restrictScalars A).injective ⟨x, hxT⟩ ⟨y, hyT⟩).mp h
  refine ⟨hxT, hyT, h', ?_⟩
  rw [mem_tors, RPLib.Torsion.nsmul_eq_zero_iff, eval_ΨSq_bc]
  have e := Polynomial.aeval_algHom_apply ((torsField K W N).val.restrictScalars A)
    (⟨x, hxT⟩ : torsField K W N) (W.ΨSq N)
  apply Subtype.val_injective
  exact e.symm.trans hP'

/-- `E[N](K(E[N])) → E[N](K̄)` is bijective. -/
theorem torsMap_val_bijective (hN : IsUnit (N : A)) :
    Function.Bijective (torsMap W N ((torsField K W N).val.restrictScalars A)) := by
  constructor
  · intro P Q hPQ
    exact Subtype.ext (Point.map_injective (W' := W.toAffine) _ (congrArg Subtype.val hPQ))
  · rintro ⟨_ | ⟨x, y, h⟩, hP⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨hx, hy, h', hT⟩ := exists_torsT h hP
      exact ⟨⟨_, hT⟩, Subtype.ext (some_congr' rfl rfl)⟩

theorem card_torsT (hN : IsUnit (N : A)) :
    Nat.card (tors (W.baseChange (torsField K W N)) N) = N ^ 2 := by
  rw [Nat.card_eq_of_bijective _ (torsMap_val_bijective hN)]
  exact card_tors (W := W.baseChange (AlgebraicClosure K)) N (natCast_ne_zero_of_unit hN _)

/-- The standing hypotheses of part A hold for `O = ` the integral closure of `A` in `K(E[N])`. -/
theorem good (hN : IsUnit (N : A)) : Good W (integralClosure A (torsField K W N)) N where
  unit := hN
  coords x y h hP := by
    rw [RPLib.Torsion.nsmul_eq_zero_iff, eval_ΨSq_bc] at hP
    have hx := isIntegral_of_ΨSq W N hN hP
    exact ⟨hx, isIntegral_y W h.1 hx⟩
  card := card_torsT hN
  splits := by
    have hroots : ∀ z ∈ ((W.ΨSq N).map (algebraMap A K)).rootSet (AlgebraicClosure K),
        z ∈ torsField K W N := by
      intro z hz
      rw [mem_rootSet'] at hz
      have hz' : aeval z (W.ΨSq N) = 0 := by rw [← hz.2, aeval_map_algebraMap]
      obtain ⟨y, hy⟩ := exists_y_alg (W.baseChange (AlgebraicClosure K)) z
      exact mem_torsField (mem_torsCoords (equation_iff_nonsingular.mp hy) hz').1
    have hT := IntermediateField.splits_of_splits (F := torsField K W N) (IsAlgClosed.splits _) hroots
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hT
  lift v hv := by
    have hv' : aeval (v : AlgebraicClosure K) (W.ΨSq N) = 0 := by
      rw [eval_map_algebraMap] at hv
      have e := Polynomial.aeval_algHom_apply ((torsField K W N).val.restrictScalars A) v (W.ΨSq N)
      rw [hv, map_zero] at e
      exact e
    obtain ⟨y, hy⟩ := exists_y_alg (W.baseChange (AlgebraicClosure K)) (v : AlgebraicClosure K)
    have hyT := mem_torsField (mem_torsCoords (equation_iff_nonsingular.mp hy) hv').2
    exact ⟨⟨y, hyT⟩, (W.toAffine.baseChange_equation (f := (torsField K W N).val.restrictScalars A)
      ((torsField K W N).val.restrictScalars A).injective v ⟨y, hyT⟩).mp hy⟩

/-! ## O6: unramified at every prime -/

theorem torsField_unram (hN : IsUnit (N : A)) : IsUnramifiedSub A K (torsField K W N) := by
  intro Q hQ
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  have hσQ : ∀ b : integralClosure A (torsField K W N), σ • b - b ∈ Q := hσ
  let k := AlgebraicClosure (FractionRing (integralClosure A (torsField K W N) ⧸ Q))
  let π0 : integralClosure A (torsField K W N) →+* k :=
    (algebraMap (FractionRing (integralClosure A (torsField K W N) ⧸ Q)) k).comp
      ((algebraMap (integralClosure A (torsField K W N) ⧸ Q)
        (FractionRing (integralClosure A (torsField K W N) ⧸ Q))).comp (Ideal.Quotient.mk Q))
  letI : Algebra A k := (π0.comp (algebraMap A (integralClosure A (torsField K W N)))).toAlgebra
  let π : integralClosure A (torsField K W N) →ₐ[A] k := { π0 with commutes' := fun _ => rfl }
  have hπQ : ∀ b ∈ Q, π b = 0 := fun b hb => by
    show π0 b = 0
    simp only [π0, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  let σA : torsField K W N →ₐ[A] torsField K W N := (σ : torsField K W N →ₐ[K] torsField K W N).restrictScalars A
  have hσO : ∀ a ∈ integralClosure A (torsField K W N), σA a ∈ integralClosure A (torsField K W N) :=
    fun a ha => IsIntegral.map σA ha
  have hf : ∀ a : integralClosure A (torsField K W N),
      π ⟨σA a, hσO a a.2⟩ = (AlgHom.id A k) (π a) := by
    intro a
    have h1 : (⟨σA a, hσO a a.2⟩ : integralClosure A (torsField K W N)) = σ • a := rfl
    rw [AlgHom.id_apply, h1, ← sub_eq_zero, ← map_sub]
    exact hπQ _ (hσQ a)
  have hG := good (K := K) (W := W) (N := N) hN
  have hfix : ∀ P ∈ tors (W.baseChange (torsField K W N)) N, Point.map (W' := W.toAffine) σA P = P := by
    intro P hP
    have hPσ : Point.map (W' := W.toAffine) σA P ∈ tors (W.baseChange (torsField K W N)) N := by
      rw [mem_tors, ← map_nsmul, mem_tors.mp hP, map_zero]
    have e := red_map W (integralClosure A (torsField K W N)) π N hG σA hσO (AlgHom.id A k) hf hP
    rw [map_algHom_id] at e
    have hinj := (redT_bijective W (integralClosure A (torsField K W N)) π N hG).1
    exact congrArg Subtype.val (hinj (a₁ := ⟨_, hPσ⟩) (a₂ := ⟨P, hP⟩) (Subtype.ext e))
  have hfixC : ∀ z (hz : z ∈ torsCoords K W N),
      (σ : torsField K W N →ₐ[K] torsField K W N) ⟨z, IntermediateField.subset_adjoin K _ hz⟩ =
        AlgHom.id K (torsField K W N) ⟨z, IntermediateField.subset_adjoin K _ hz⟩ := by
    intro z hz
    obtain ⟨x, y, h, hP, hzxy⟩ := id hz
    obtain ⟨hx, hy, h', hT⟩ := exists_torsT h hP
    have e := hfix _ hT
    rw [Point.map_some] at e
    have e2 := Point.some.inj e
    rcases hzxy with rfl | rfl
    · exact e2.1
    · exact e2.2
  have hext : (σ : torsField K W N →ₐ[K] torsField K W N) = AlgHom.id K (torsField K W N) :=
    IntermediateField.algHom_ext_of_eq_adjoin K (S := torsField K W N) (s := torsCoords K W N) rfl hfixC
  exact AlgEquiv.ext fun t => DFunLike.congr_fun hext t

theorem torsField_mem_unramSet (hN : IsUnit (N : A)) : torsField K W N ∈ unramSet A K :=
  ⟨torsField_finiteDimensional hN, torsField_isGalois hN, torsField_unram hN⟩

/-! ## O7: the lisse sheaf `E[N]` -/

end Cover

end RamanujanPetersson.GoodRed


end

-- ===== S4.Def_RP_JLine_Pts =====
section

/-!
# Points over `K̄`, the Galois action and the Tate representation (unit S4-JLine, part J3)

For an elliptic curve `W` over a domain `A` with fraction field `K`, the absolute Galois group `Gal(K̄/K)` acts on
`E(K̄)` (`ptRep`); `E[l^n](K̄) ≃ (ℤ/l^n)²` for `l` a unit in `A` (`hA`), so `RPLib.Tate` gives the `l`-adic
representation `tateK` and its levels `levelK n`. Kernel facts: `σ` fixing `K(E[N])` fixes `E[N](K̄)` (`ptRep_fix`),
`K(E[N]) ≤ K(E[N'])` for `N ∣ N'`. Comparison with the `GoodRed` model: `torsMap` along `K(E[N]) → K̄` intertwines
`torsRep (σ|_{K(E[N])})` with `ptRep σ` (`torsMap_torsRep`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

section Pts

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  (W : WeierstrassCurve A) [W.IsElliptic]

/-- `σ` fixing `K(E[N])` pointwise fixes `E[N](K̄)`. -/
theorem ptRep_fix (N : ℕ) [NeZero N] (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hσ : ∀ z ∈ GoodRed.torsField K W N, σ z = z) (P : PtK K W) (hP : N • P = 0) : ptRep K W σ P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · obtain ⟨hx, hy, -, -⟩ := GoodRed.exists_torsT h hP
    obtain ⟨h', e⟩ := ptRep_some K W σ h
    rw [e]
    exact GoodRed.some_congr' (hσ x hx) (hσ y hy)

variable {l : ℕ} [Fact l.Prime]

/-- `E[l^n](K̄) ≃+ (ℤ/l^n)²` (`l` a unit in `A`). -/
theorem hA (hl : IsUnit (l : A)) (n : ℕ) :
    Nonempty (RPLib.Tate.tor (PtK K W) (l ^ n) ≃+ ZMod (l ^ n) × ZMod (l ^ n)) :=
  RPLib.Torsion.tors_equiv (W := W.baseChange (AlgebraicClosure K)) (l ^ n)
    (GoodRed.natCast_ne_zero_of_unit (isUnit_pow_cast hl n) _)

/-- Its level `n`: the action on `E[l^n]` in the compatible basis. -/
noncomputable def levelK (hl : IsUnit (l : A)) (n : ℕ) :
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL (Fin 2) (ZMod (l ^ n)) :=
  RPLib.Tate.levelMat (hA K W hl) (ptRep K W) n

/-- Kernel: `σ` fixing `K(E[N])` with `l^n ∣ N` acts trivially at level `n`. -/
theorem levelK_eq_one (hl : IsUnit (l : A)) (n N : ℕ) [NeZero N] (hd : l ^ n ∣ N)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (hσ : ∀ z ∈ GoodRed.torsField K W N, σ z = z) :
    levelK K W hl n σ = 1 :=
  RPLib.Tate.levelMat_eq_one _ _ n σ fun P hP => ptRep_fix K W N σ hσ P (nsmul_eq_zero_of_dvd hd hP)

end Pts

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_JLine_W =====
section

/-!
# The induced level-`M` system `W_(k,M)` and its stalk traces (unit S4-JLine, part J5)

`P_M` = points of exact order `M` of `E(K̄)` (`PtM`), a finite `Gal(K̄/K)`-set with the free involution `P ↦ -P`
(`M ≥ 3`); `pmPtM` is the `±`-system (representatives from `PmSystem.ofInv`). The coefficient system is the
contragredient `Sym^(k-2)` of the Tate module, `gK n σ = Sym^(k-2) ((levelK n σ)⁻¹)ᵀ`, and
`W_(k,M)` (`Wsys`) is the `GalSys` with covers `K(E[M l^n])` and level-`n` matrices the signed induced
`indGL ((-1)^k) (gK n)`. Its geometric Frobenius traces (`geomTrace_Wsys`): for a Frobenius lift `σ`,
`tr(Frob_Q⁻¹ | W_(k,M)) = (n₊(σ) + (-1)^k n₋(σ)) · U_(k-2)(a_𝔭, q_𝔭)`, `n₊` (`n₋`) the number of `±`-classes of
`P_M` fixed (negated) by `σ`, `𝔭 = Q ∩ A`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical Matrix

attribute [local instance] GoodRed.torsField_normal

section OfInv

end OfInv

section PtM

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  (W : WeierstrassCurve A) [W.IsElliptic]

theorem finite_PtM {M : ℕ} [NeZero M] (hM : IsUnit (M : A)) : Finite (PtM K W M) := by
  obtain ⟨e⟩ := RPLib.Torsion.tors_equiv (W := W.baseChange (AlgebraicClosure K)) M
    (GoodRed.natCast_ne_zero_of_unit hM _)
  haveI : Finite (RPLib.Torsion.tors (W.baseChange (AlgebraicClosure K)) M) := Finite.of_equiv _ e.symm.toEquiv
  exact Finite.of_injective
    (fun P : PtM K W M => (⟨P.1, RPLib.Torsion.mem_tors.mpr (nsmul_PtM K W P)⟩ :
      RPLib.Torsion.tors (W.baseChange (AlgebraicClosure K)) M))
    (fun P Q h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h')

/-- The `±`-system on `P_M` (`M ≥ 3`, so `-P ≠ P`). -/
noncomputable def pmPtM {M : ℕ} [NeZero M] (hM : IsUnit (M : A)) (hM3 : 3 ≤ M) :
    PmSystem (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (PtM K W M) :=
  haveI := finite_PtM K W hM
  PmSystem.ofInv (fun P => ⟨-P.1, (addOrderOf_neg P.1).trans P.2⟩)
    (fun P => Subtype.ext (neg_neg P.1))
    (fun P h => by
      have h1 : -P.1 = P.1 := congrArg Subtype.val h
      have h2 : 2 • P.1 = 0 := by
        calc 2 • P.1 = -P.1 + P.1 := by rw [two_nsmul, h1]
          _ = 0 := neg_add_cancel P.1
      have h3 : M ∣ 2 := by
        rw [← P.2]
        exact addOrderOf_dvd_of_nsmul_eq_zero h2
      have := Nat.le_of_dvd two_pos h3
      omega)
    (fun σ P => Subtype.ext (map_neg (ptRep K W σ) P.1))

theorem pmPtM_ι {M : ℕ} [NeZero M] (hM : IsUnit (M : A)) (hM3 : 3 ≤ M) (P : PtM K W M) :
    ((pmPtM K W hM hM3).ι P).1 = -P.1 := rfl

end PtM

section Contra

end Contra

section W

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  (W : WeierstrassCurve A) [W.IsElliptic] {l : ℕ} [Fact l.Prime]

theorem levelK_succ (hl : IsUnit (l : A)) (n : ℕ) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    levelK K W hl n σ = Units.map (ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))).mapMatrix.toMonoidHom
      (levelK K W hl (n + 1) σ) :=
  Units.ext (RPLib.Tate.levelMat_compat (hA K W hl) (ptRep K W) n σ)

/-- The coefficient representation at level `n`: `Sym^(k-2)` of the contragredient Tate module. -/
noncomputable def gK (hl : IsUnit (l : A)) (k n : ℕ) :
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL (Fin (k - 2 + 1)) (ZMod (l ^ n)) :=
  (SymTrace.symRep (k - 2)).comp (contra.comp (levelK K W hl n))

theorem gK_val (hl : IsUnit (l : A)) (k n : ℕ) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    ((gK K W hl k n σ : GL (Fin (k - 2 + 1)) (ZMod (l ^ n))) : Matrix (Fin (k - 2 + 1)) (Fin (k - 2 + 1)) (ZMod (l ^ n))) =
      SymTrace.symMat (k - 2) ((contra (levelK K W hl n σ) : GL (Fin 2) (ZMod (l ^ n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) := rfl

theorem gK_compat (hl : IsUnit (l : A)) (k n : ℕ) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    ((gK K W hl k n σ : GL (Fin (k - 2 + 1)) (ZMod (l ^ n))) : Matrix (Fin (k - 2 + 1)) (Fin (k - 2 + 1)) (ZMod (l ^ n))) =
      ((gK K W hl k (n + 1) σ : GL (Fin (k - 2 + 1)) (ZMod (l ^ (n + 1)))) :
        Matrix (Fin (k - 2 + 1)) (Fin (k - 2 + 1)) (ZMod (l ^ (n + 1)))).map
        (ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))) := by
  rw [gK_val, gK_val, ← SymTrace.symMat_map, levelK_succ K W hl n σ, contra_map]

theorem gK_eq_one (hl : IsUnit (l : A)) (k n : ℕ) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (h : levelK K W hl n σ = 1) : gK K W hl k n σ = 1 := by
  apply Units.ext
  rw [gK_val, h, map_one, Units.val_one, SymTrace.symMat_one, Units.val_one]

variable [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **`W_(k,M)`**: the induced level-`M` system with coefficients `Sym^(k-2) T_l(E)^∨`, as a `GalSys` over
`Gal(K̄/K)` with covers `K(E[M l^n])`. -/
noncomputable def Wsys {M : ℕ} [NeZero M] (hl : IsUnit (l : A)) (hM : IsUnit (M : A)) (hM3 : 3 ≤ M) (k : ℕ) :
    GalSys A K (CoeffTower.zl l) ((pmPtM K W hM hM3).rank (k - 2 + 1))
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) where
  L n := GoodRed.torsField K W (M * l ^ n)
  mem n := GoodRed.torsField_mem_unramSet (isUnit_ML hl hM n)
  mono n := torsField_mono K W (mul_dvd_mul_left M (pow_dvd_pow l (Nat.le_succ n)))
  res n := resAbs K _
  res_surj n := resAbs_surjective K _
  res_compat n g := resLE_resAbs K _ g
  ρ n := (pmPtM K W hM hM3).indGL ((-1 : ZMod (l ^ n)) ^ k) (neg_one_pow_mul_self k) (gK K W hl k n)
  ker n σ h := by
    have hσ := (resAbs_eq_one_iff K _ σ).mp h
    exact (pmPtM K W hM hM3).indGL_eq_one _ _ _ σ
      (fun P => Subtype.ext (ptRep_fix K W (M * l ^ n) σ hσ P.1
        (nsmul_eq_zero_of_dvd (dvd_mul_right M (l ^ n)) (nsmul_PtM K W P))))
      (gK_eq_one K W hl k n σ (levelK_eq_one K W hl n (M * l ^ n) (dvd_mul_left (l ^ n) M) σ hσ))
  compat n σ := PmSystem.map_indGL_eq (pmPtM K W hM hM3)
    (ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))) _ (neg_one_pow_mul_self k) _
    (neg_one_pow_mul_self k) (by rw [map_pow, map_neg, map_one]) (gK K W hl k (n + 1)) (gK K W hl k n) (gK_compat K W hl k n) σ

theorem Wsys_ρ {M : ℕ} [NeZero M] (hl : IsUnit (l : A)) (hM : IsUnit (M : A)) (hM3 : 3 ≤ M) (k n : ℕ) :
    (Wsys K W hl hM hM3 k).ρ n =
      (pmPtM K W hM hM3).indGL ((-1 : ZMod (l ^ n)) ^ k) (neg_one_pow_mul_self k) (gK K W hl k n) := rfl

end W

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_JLine_H2 =====
section

/-!
# The `k = 2` class in `H²_c(U ⊗ 𝔽̄_q, W_(2,M))` (unit S4-JLine, part J7)

* Signed permutation matrices are orthogonal (`sMat_inv_apply`); for `ε = 1` every row and every column of
  `sMat` sums to `1` (`sum_sMat_row`, `sum_sMat_col`), so an induced matrix with trivial coefficients fixes the
  all-ones vector from both sides (`indGL_mulVec_ones`, `indGL_vecMul_ones`).
* A `GalSys` gives at every level a matrix representation of `π₁(U)` (`GalSys.pi1Mat = descend n ∘ resHom`) and a
  `Representation` on `Λ_n^r` (`GalSys.pi1Rep`), the input of S4-CurveCoh.
* For `k = 2` (`Sym^0 = 1`: `gK_two`; `ε = (-1)^2 = 1`) the representation `W_(2,M)` fixes the all-ones vector
  (`W2_ones_fixed`): it is the permutation module `Λ_n[P_M/±]`. Its class `onesClass` in
  `H²_c(U ⊗ 𝔽̄_q, W_(2,M)) = (Λ_n[P_M/±])_{π₁^geo}` is an eigenvector of the geometric Frobenius with eigenvalue
  `q` (`geomFrobH2c_onesClass`, the Tate twist `(-1)`). The coordinate sum descends to a Frobenius-equivariant
  map `sumH2c : H²_c → Λ_n(-1)` (`sumH2c_geomFrob`) with `sumH2c onesClass = #(P_M/±)` (`sumH2c_onesClass`), so the
  class is nonzero as soon as `lⁿ ∤ #(P_M/±)` (`onesClass_ne_zero`), e.g. for every `n` with `#(P_M/±) < lⁿ`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson RamanujanPetersson.CurveCoh
open scoped Classical Matrix

attribute [local instance] GoodRed.torsField_normal

namespace PmSystem

end PmSystem

section Pi1Rep

namespace GalSys

end GalSys

end Pi1Rep

section W2

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (W : WeierstrassCurve A) [W.IsElliptic] {l : ℕ} [Fact l.Prime] {M : ℕ} [NeZero M]
  (hl : IsUnit (l : A)) (hM : IsUnit (M : A)) (hM3 : 3 ≤ M)

/-- For `k = 2` the coefficient representation `Sym^0 (T_l^∨)` is trivial. -/
theorem gK_two (n : ℕ) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : gK K W hl 2 n σ = 1 := by
  apply Units.ext
  rw [gK_val, Units.val_one]
  exact symMat_zero _

/-- **`W_(2,M)` fixes the all-ones vector**: at weight `k = 2` it is the permutation module `Λ_n[P_M/±]`. -/
theorem W2_ones_fixed (n : ℕ) (g : Pi1 A K) :
    (Wsys K W hl hM hM3 2).pi1Rep n g (fun _ => 1) = fun _ => 1 := by
  obtain ⟨σ, -, hσ⟩ := (Wsys K W hl hM hM3 2).exists_pi1Mat_eq n g
  rw [GalSys.pi1Rep_apply, hσ, Wsys_ρ]
  have h := (pmPtM K W hM hM3).indGL_mulVec_ones ((-1 : ZMod (l ^ n)) ^ 2) (neg_one_pow_mul_self 2) neg_one_sq
    (gK K W hl 2 n) σ (gK_two K W hl n σ)
  exact h

/-- The coordinate sum is `π₁(U)`-invariant on `W_(2,M)` (column sums `1`). -/
theorem W2_coordSum_inv (n : ℕ) (g : Pi1 A K) :
    coordSum _ _ ∘ₗ (Wsys K W hl hM hM3 2).pi1Rep n g = coordSum _ _ := by
  obtain ⟨σ, -, hσ⟩ := (Wsys K W hl hM hM3 2).exists_pi1Mat_eq n g
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, coordSum_apply, coordSum_apply, GalSys.pi1Rep_apply, hσ, Wsys_ρ,
    Matrix.dotProduct_mulVec]
  exact congrArg (fun w => w ⬝ᵥ v)
    ((pmPtM K W hM hM3).indGL_vecMul_ones _ _ neg_one_sq _ σ (gK_two K W hl n σ))

variable (q : ℕ)

/-- `H²_c(U ⊗ 𝔽̄_q, W_(2,M))` at level `n` (coinvariants of `π₁^geo`, S4-CurveCoh). -/
abbrev H2W2 (n : ℕ) : Type := curveH2c q ((Wsys K W hl hM hM3 2).pi1Rep n)

/-- **The all-ones class** in `H²_c(U ⊗ 𝔽̄_q, W_(2,M)) = (Λ_n[P_M/±])_{π₁^geo}`. -/
noncomputable def onesClass (n : ℕ) : H2W2 K W hl hM hM3 q n :=
  Representation.Coinvariants.mk _ (fun _ => 1)

/-- **The geometric Frobenius acts on the all-ones class by `q`** (the twist `(-1)`), for every Frobenius
lift `φ` (indeed for every `φ ∈ π₁(U)`). -/
theorem geomFrobH2c_onesClass (n : ℕ) (φ : Pi1 A K) :
    geomFrobH2c q ((Wsys K W hl hM hM3 2).pi1Rep n) φ (onesClass K W hl hM hM3 q n) =
      (q : (CoeffTower.zl l).Λ n) • onesClass K W hl hM hM3 q n := by
  rw [onesClass, geomFrobH2c, frobH2c_mk, W2_ones_fixed]

/-- The coordinate sum on `H²_c(U ⊗ 𝔽̄_q, W_(2,M))`. -/
noncomputable def sumH2c (n : ℕ) : H2W2 K W hl hM hM3 q n →ₗ[(CoeffTower.zl l).Λ n] (CoeffTower.zl l).Λ n :=
  Representation.Coinvariants.lift _ (coordSum _ _) (fun g => W2_coordSum_inv K W hl hM hM3 n g)

theorem sumH2c_mk (n : ℕ) (v : Fin ((pmPtM K W hM hM3).rank (2 - 2 + 1)) → (CoeffTower.zl l).Λ n) :
    sumH2c K W hl hM hM3 q n (Representation.Coinvariants.mk _ v) = (fun _ => 1) ⬝ᵥ v := rfl

/-- `sumH2c (onesClass) = #(P_M/±)`. -/
theorem sumH2c_onesClass (n : ℕ) :
    sumH2c K W hl hM hM3 q n (onesClass K W hl hM hM3 q n) =
      ((Fintype.card (pmPtM K W hM hM3).R : ℕ) : (CoeffTower.zl l).Λ n) := by
  rw [onesClass, sumH2c_mk]
  have hr : (pmPtM K W hM hM3).rank (2 - 2 + 1) = Fintype.card (pmPtM K W hM hM3).R :=
    (pmPtM K W hM hM3).rank_one
  simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr]

/-- **The all-ones class is nonzero** as soon as `lⁿ ∤ #(P_M/±)`. -/
theorem onesClass_ne_zero (n : ℕ) (h : ¬ l ^ n ∣ Fintype.card (pmPtM K W hM hM3).R) :
    onesClass K W hl hM hM3 q n ≠ 0 := by
  intro h0
  have h1 := sumH2c_onesClass K W hl hM hM3 q n
  rw [h0, map_zero] at h1
  exact h ((ZMod.natCast_eq_zero_iff _ _).mp h1.symm)

end W2

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_JLine =====
section

/-!
# S4-JLine (S4i): the j-line family, `W_(k,M)` and the `k = 2` `H²_c` class (umbrella)

Namespace `RamanujanPetersson.JLine`. The constructions are generic in a Dedekind-type base `A ⊆ K` with an elliptic
curve `W` over `A` (`l`, `M` units of `A`, `M ≥ 3`); the j-line instance is `A = Aj p`, `K = Kj p`, `W = Ej p` (`VjSys`,
`WjSys`, `jline_H2_k2` below).

Goal item -> declarations:
* `E_j` over `U_j = Spec 𝔽_p[j, 1/(j(j-1728))]`: `Aj`, `Kj`, `Ej` (`ofJNe0Or1728 j`), `j_Ej`, `Δ_Ej`, unit levels
  `isUnit_natCast`, division covers `torsCoverJ` (`_Base`).
* Galois systems -> lisse systems: `GalSys`, `GalSys.toLisse`, `frobMat_toLisse`, `geomMat_toLisse`, `exists_lift`,
  restriction `resLE`/`resAbs`/`resHom` (`_Sys`); the level-`n` `π₁(U)`-representation `GalSys.pi1Rep` (`_H2`).
* `V = T_l(E_j)^∨` as a lisse `ℤ_l`-system from the covers `E_j[lⁿ]`: `Vsys`, `geomTrace_Vsys` (trace `a`, det `q`)
  (`_V`); over `ℤ_l`: `tateK`, `levelK` (`_Pts`), `charpoly_geom_V`, `det_geom_V`, `isPure_geom_V` (`_Pure`).
* `W_(k,M)`, the induced level-`M` representation with the `±P` bookkeeping: `PmSystem`, `sMat`, `indGL`,
  `trace_indGL` (`_Ind`), `PtM`, `pmPtM`, `contra`, `gK`, `Wsys` (`_W`), `WZl` over `ℤ_l` (`_Pure`).
* Stalk traces `= (n₊ + (-1)^k n₋) U_(k-2)(a_x, q_x)`: `geomTrace_Wsys` (`_W`), built on `levelK_frob`,
  `levelK_frob_of_dvd` (Frobenius on `E[lⁿ]` via S2-GoodRedTorsion, `_Cmp`).
* Pointwise purity of weight `k - 2` (Hasse): `isPure_WZl`, `IsFrobTower` (`_Pure`).
* Explicit determinant (Weil pairing): `det_tateK` (`det T_l = χ_l`), `det_contra_tateK` (`det V = χ_l⁻¹ = ℤ_l(-1)`)
  (`_Pure`); stalkwise `det_geom_V`, `geomTrace_Vsys` (`det = q`).
* `k = 2`: `W2_ones_fixed` (`W_(2,M) = Λ[P_M/±]` fixes the all-ones vector), `onesClass`,
  `geomFrobH2c_onesClass` (geometric Frobenius acts by `q`, the twist `(-1)`), `sumH2c` (Frobenius-equivariant
  `H²_c → Λ(-1)`, `sumH2c_geomFrob`), `sumH2c_onesClass`, `onesClass_ne_zero` (`_H2`); on `U_j`: `jline_H2_k2`.
* Interface notes (not proved here): a single `σ` lifting a whole `PrimeTower` (compactness) to identify
  `charpolyO` with `charpoly (WZl σ)`; the identification of `H²_c(U_j, W_(2,M))` with all of `Λ[P_M/±](-1)`
  (only the all-ones class and the coordinate-sum functional are constructed).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson RamanujanPetersson.CurveCoh

section Jline

variable (p : ℕ) [Fact p.Prime] {l : ℕ} [Fact l.Prime] {M : ℕ} [NeZero M]

/-- `W_(k,M)` on the j-line `U_j` (`p ∤ l M`, `M ≥ 3`). -/
noncomputable abbrev WjSys (hl : (l : ZMod p) ≠ 0) (hM : (M : ZMod p) ≠ 0) (hM3 : 3 ≤ M) (k : ℕ) :
    GalSys (Aj p) (Kj p) (CoeffTower.zl l)
      ((pmPtM (Kj p) (Ej p) (isUnit_natCast p M hM) hM3).rank (k - 2 + 1))
      (AlgebraicClosure (Kj p) ≃ₐ[Kj p] AlgebraicClosure (Kj p)) :=
  Wsys (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 k

/-- **The `k = 2` class on the j-line**: in `H²_c(U_j ⊗ 𝔽̄_p, W_(2,M))` (level `n`) the all-ones class is an
eigenvector of every geometric Frobenius `T_{φ⁻¹}` with eigenvalue `p` (the twist `(-1)`), and it is nonzero
whenever `lⁿ ∤ #(P_M/±)`. -/
theorem jline_H2_k2 (hl : (l : ZMod p) ≠ 0) (hM : (M : ZMod p) ≠ 0) (hM3 : 3 ≤ M) (n : ℕ)
    (φ : Pi1 (Aj p) (Kj p)) :
    geomFrobH2c p ((WjSys p hl hM hM3 2).pi1Rep n) φ
        (onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n) =
      (p : (CoeffTower.zl l).Λ n) •
        onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n ∧
    (¬ l ^ n ∣ Fintype.card (pmPtM (Kj p) (Ej p) (isUnit_natCast p M hM) hM3).R →
      onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n ≠ 0) :=
  ⟨geomFrobH2c_onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n φ,
    onesClass_ne_zero (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n⟩

end Jline

end RamanujanPetersson.JLine


end


