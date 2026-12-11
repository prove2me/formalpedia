-- Prove2me | Definitions.hex_74.hex_19.Def_RPLib_FX_FourA_001
-- name    : RPLib_FX_FourA_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T19:50:48.829242+00:00
-- url     : https://prove2.me/theorems/74198607-30be-5d49-aed7-8ce540300077
-- title:
--   The naive Fourier transform on the affine line, library file 001
-- statement:
--   File 001 of the library for the naive Fourier transform on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
--   * `S4.Def_RP_EtH2W_BrkC`: S4-EtH2-W, phase 3 (BrkC): Herbrand lifts into the absolute wild inertia `Pw0`
--   * `S4.Def_RP_EtH2W_Brk2`: S4-EtH2-W (f4), `Brk2`: `G ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `G` are `> deg f`
--   * `S4.Def_RP_EtH2W_Brk3`: S4-EtH2-W (f4, the fibre `y = 0` of Class (1)): `G` and `G ⊗ L_ψ(d)` are totally wild when all breaks `> v0 ≥ 0`
--   * `S4.Def_RP_FourierA_NftDef`: S4-FourierA, part N1: the naive Fourier transform on `A^1` and its fibres
--   * `S4.Def_RP_FourierA_NftVan`: S4-FourierA, part N3: **NFT-VAN** on Katz Class (1)
--
--   **Formalization note.** One file of a library formalizing the naive Fourier transform for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over the algebraic closure $K$ of a finite field $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ on the second line (`NFT`), its fibres $G \otimes \mathcal L_\psi(ax)$ over $K$-points (`nftFibIso`), and its vanishing for $q \ne 1$ when $G$ is lisse with all breaks at $\infty$ greater than $1$ (`nft_isZero`), through the vanishing of $H^2_c(\mathbb A^1_K, G \otimes \mathcal L_\psi(ax))$ (`EtH2W.hc2_eq_zero_tens_Lpsi_lin_brkGT'`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf and auxiliary sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_3a.hex_c5.Def_RPLib_FX_AuxSheaf_016

/-!
# The naive Fourier transform on the affine line, library file 001

Declarations of the formalization of the naive Fourier transform
NFT_q(G) = R^q pr_2! (pr_1^* G tensor L_psi(x y)) on the affine line over the algebraic closure of a
finite field and of its vanishing in degrees q != 1 for lisse G whose breaks at infinity are all > 1
(nft_isZero), with the break computations for G tensor L_psi(a x) behind it (EtH2W Brk2/Brk3),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Artin-Schreier sheaf and auxiliary sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtLpsi_*, RPLib_FX_EtFinite_*, RPLib_FX_EtOrth_*,
RPLib_FX_Lisse2D_* and RPLib_FX_AuxSheaf_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
* `S4.Def_RP_EtH2W_BrkC`: S4-EtH2-W, phase 3 (BrkC): Herbrand lifts into the absolute wild inertia `Pw0`
* `S4.Def_RP_EtH2W_Brk2`: S4-EtH2-W (f4), `Brk2`: `G ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `G` are `> deg f`
* `S4.Def_RP_EtH2W_Brk3`: S4-EtH2-W (f4, the fibre `y = 0` of Class (1)): `G` and `G ⊗ L_ψ(d)` are totally wild when all breaks `> v0 ≥ 0`
* `S4.Def_RP_FourierA_NftDef`: S4-FourierA, part N1: the naive Fourier transform on `A^1` and its fibres
* `S4.Def_RP_FourierA_NftVan`: S4-FourierA, part N3: **NFT-VAN** on Katz Class (1)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2W_ASU =====
section

/-!
# S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)

For `L ⊆ Ω` generated over `K` by a root `y` of `y^q - y = g` with `v_P(g) = -N`, `1 ≤ N`, `(N, q) = 1`
(K-model copy of `Swan.infRamFn_constI_as`):

* `as_card_inertia_val`: `|I(Q_L)| = |Gal(L/K)| = q` and `v_{Q_L}(y) = -N`;
* `adicAdd_const`: nonzero constants `ιq c` have valuation `0`;
* **`as_constI`**: every `σ ≠ 1` in `I(Q_L)` has `i(σ) = N + 1` (`Swan.ramFn_i_of_as` with the uniformizer
  `t^m y^b`, `q m = 1 + N b`);
* `as_upper_top`, `as_upper_bot`: `I(Q_L)^v = ⊤` for `v ≤ N` and `= ⊥` for `v > N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W

section ASU

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

include hk ιq in
/-- `I(Q_L)^v = ⊥` for `v > N` at an Artin-Schreier level. -/
theorem as_upper_bot (L : FiniteGaloisIntermediateField K Ω) {y : L} {g : K} {N : ℕ}
    (hy : y ^ Fintype.card Fq - y = algebraMap K L g)
    (hg : Swan.adicAdd ((AbsWild.QLh h0 L).under A) g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (hgen : ∀ σ : L ≃ₐ[K] L, σ y = y → σ = 1)
    [Fintype ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L))] {v : ℚ} (hv : (N : ℚ) < v) :
    (AbsWild.locData k h0 hk L).ramFn.upper v = ⊥ :=
  (as_constI k h0 hk Fq ιq L hy hg hN hcop hgen).upper_of_lt hv

end ASU

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_BrkC =====
section

/-!
# S4-EtH2-W, phase 3 (BrkC): Herbrand lifts into the absolute wild inertia `Pw0`

Setting of `AbsWild` (`Ω / K` Galois, `char K = p`).

* `exists_pw0_upper`: for `v > 0`, every `τ1 ∈ I(Q_L1)^v` is `rst L1 π` for some `π ∈ Pw0` whose image at any other
  level `L0` lies in `I(Q_L0)^v` (Herbrand `map_upper12` at `L0 ⊔ L1`, then `exists_pw0_rst`);
* `exists_pw0_shift_upper` (core of f3): for an Artin-Schreier root `y` (`v(g) = -N`, `(N, q) = 1`) and `c ∈ F_q`,
  some `π ∈ Pw0` has `π y = y + c` and `rst L0 π ∈ I(Q_L0)^N`;
* `exists_pw0_upper_fix` (core of f4): for `v > N`, every `τ0 ∈ I(Q_L0)^v` is `rst L0 π` with `π ∈ Pw0`, `π y = y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W.Tw

open AbsWild

section Core

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  {p : ℕ} [Fact p.Prime] [CharP K p]

variable (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

include p ιq in
/-- **Core of f4**: for `v > N`, every `τ0 ∈ I(Q_L0)^v` is `rst L0 π` for some `π ∈ Pw0` fixing `y`. -/
theorem exists_pw0_upper_fix {y : Ω} {g : K} {N : ℕ}
    (hy : y ^ Fintype.card Fq - y = algebraMap K Ω g) (P : HeightOneSpectrum A)
    (hP : P.asIdeal = Q.comap (algebraMap A (integralClosure A Ω)))
    (hg : Swan.adicAdd P g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (L0 : FiniteGaloisIntermediateField K Ω)
    [Fintype ((QL Q L0).inertia (L0 ≃ₐ[K] L0))] {v : ℚ} (hv : (N : ℚ) < v)
    {τ0 : (QL Q L0).inertia (L0 ≃ₐ[K] L0)} (hτ0 : τ0 ∈ (locData k h0 hk L0).ramFn.upper v) :
    ∃ π ∈ Pw0 K k h0 hk, rst L0 π = τ0 ∧ π y = y := by
  set L := asFld Fq ιq hy with hL
  set yL : L := ⟨y, mem_asFld Fq ιq hy⟩ with hyL_def
  have hyL : yL ^ Fintype.card Fq - yL = algebraMap K L g := by
    apply (algebraMap L Ω).injective
    rw [map_sub, map_pow, ← IsScalarTower.algebraMap_apply K L Ω]
    exact hy
  have hgen : ∀ σ : L ≃ₐ[K] L, σ yL = yL → σ = 1 := fun σ hσ => asFld_gen Fq ιq hy σ hσ
  have hPu : (QLh h0 L).under A = P := by
    refine HeightOneSpectrum.ext ?_
    rw [HeightOneSpectrum.under_asIdeal, hP]
    exact QL_under Q L
  letI : Fintype ((QL Q L).inertia (L ≃ₐ[K] L)) := Fintype.ofFinite _
  have hv0 : (0 : ℚ) < v := lt_of_le_of_lt (Nat.cast_nonneg N) hv
  obtain ⟨π, hπ, hπL, τ1, hτ1, hτ1π⟩ := exists_pw0_upper k h0 hk (p := p) L L0 hv0 hτ0
  rw [as_upper_bot k h0 hk Fq ιq L hyL (hPu ▸ hg) hN hcop hgen hv, Subgroup.mem_bot] at hτ1
  rw [hτ1] at hτ1π
  refine ⟨π, hπ, hπL, ?_⟩
  have h1 := rst_coe L π yL
  rw [← hτ1π] at h1
  exact h1.symm

end Core
end RamanujanPetersson.EtH2W.Tw
end

end

-- ===== S4.Def_RP_EtH2W_Brk2 =====
section

/-!
# S4-EtH2-W (f4), `Brk2`: `G ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `G` are `> deg f`

* `noFix_tens_one` (generic): if `σ ∈ S` acts trivially on `L_x̄ ≅ Λ` and `F_x̄` has no nonzero `S`-fixed vector,
  then neither has `(F ⊗ L)_x̄`;
* `UpperNoFix k G v0` (the `hbrk` form, K-model): for every `Q` over `t∞` there are a finite level `L0` through which
  `G` factors and `v > v0` such that no nonzero vector of `G_η̄` is fixed by all `x` with
  `rst L0 (conjK x) ∈ I(Q_L0)^v` (all breaks `> v0`);
* `exists_pw_upper_fix`, `exists_pwT_upper_fix`: Herbrand lifts into `Pw` that fix the AS root (`v > deg f`);
* **`wInf_tens_Lpsi_brkGT`** (f4, any degree) and **`wInf_tens_Lpsi_lin_brkGT`** (`f = c t + d`, breaks `> 1`);
* `hc2_eq_zero_tens_Lpsi_brkGT`, `hc2_eq_zero_tens_Lpsi_lin_brkGT`: `H²_c(A¹_k, G ⊗ L_ψ(f)) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

/-- **Fixed vectors of a trivial rank-one twist** (generic): if every `σ ∈ S` acts trivially on `L_x̄ ≅ Λ`, then
`NoFix F x S` implies `NoFix (F ⊗ L) x S`. -/
theorem noFix_tens_one {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (F L : EtSh Λ X) (x : X) (S : Set (Gal x))
    (e : ((geomPtAt x).stalkF Λ).obj L ≅ ModuleCat.of Λ Λ) (χ : Gal x → Λ)
    (hχ : ∀ σ, ((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L ≫ e.hom =
      e.hom ≫ smulHom Λ (χ σ))
    (h1 : ∀ σ ∈ S, χ σ = 1) (hF : NoFix F x S) : NoFix (F ⊗ L) x S := by
  intro v hv
  let Φ : TensorProduct Λ (((geomPtAt x).stalkF Λ).obj F) (((geomPtAt x).stalkF Λ).obj L) ≃ₗ[Λ]
      ((geomPtAt x).stalkF Λ).obj F :=
    (TensorProduct.congr (LinearEquiv.refl Λ _) e.toLinearEquiv).trans (TensorProduct.rid Λ _)
  have hΦ : ∀ (a : ((geomPtAt x).stalkF Λ).obj F) (b : ((geomPtAt x).stalkF Λ).obj L),
      Φ (a ⊗ₜ b) = e.hom.hom b • a := fun a b => by
    show TensorProduct.rid Λ _ (TensorProduct.congr (LinearEquiv.refl Λ _) e.toLinearEquiv (a ⊗ₜ b)) = _
    rw [TensorProduct.congr_tmul, TensorProduct.rid_tmul]
    rfl
  have key : ∀ σ ∈ S, ∀ z : TensorProduct Λ (((geomPtAt x).stalkF Λ).obj F) (((geomPtAt x).stalkF Λ).obj L),
      Φ ((((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F ⊗ₘ
        ((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L).hom z) =
      (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F).hom (Φ z) := by
    intro σ hσ z
    have hL : ∀ b, e.hom.hom ((((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L).hom b) =
        e.hom.hom b := by
      intro b
      rw [apply_of_aut e (hχ σ) b, h1 σ hσ, one_mul]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => rw [ModuleCat.hom_tensorHom, TensorProduct.map_tmul, hΦ, hΦ, hL, map_smul]
    | add z1 z2 hz1 hz2 => simp only [map_add, hz1, hz2]
  have hfix : ∀ σ ∈ S, galRep Λ F x σ (Φ ((tensStalk (geomPtAt x) F L).hom.hom v)) =
      Φ ((tensStalk (geomPtAt x) F L).hom.hom v) := by
    intro σ hσ
    have hT := stalkAut_tensStalk_apply (geomPtAt x) (galSpec_comp x σ) F L v
    have hv' := hv σ hσ
    rw [galRep_apply] at hv'
    rw [hv'] at hT
    rw [galRep_apply, ← key σ hσ, ← hT]
  have h0 := hF _ hfix
  exact (tensStalk (geomPtAt x) F L).toLinearEquiv.map_eq_zero_iff.1 (Φ.map_eq_zero_iff.1 h0)

section Defs

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **All `∞`-breaks of `G` are `> v0`** (K-model): for every prime `Q` over `t∞` there are a finite level `L0`
through which `G` factors and `v > v0` such that `G_η̄` has no nonzero vector fixed by every `x` with
`rst L0 (conjK x) ∈ I(Q_L0)^v`. -/
def UpperNoFix (G : EtSh Λ (A1 k)) (v0 : ℚ) : Prop :=
  ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime) (hQt : OverInf k Q),
    haveI := hQ
    ∃ L0 : FiniteGaloisIntermediateField (κ0 k[X]) (GenPt.genS k[X]).Ω,
      letI := Fintype.ofFinite ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 k[X]] L0))
      (∀ x : Gal (GenBr.genPt k[X]), AbsWild.rst L0 (AbsWild.conjK k[X] x) = 1 →
        galRep Λ G (GenBr.genPt k[X]) (thInf k x) = 1) ∧
      ∃ v : ℚ, v0 < v ∧ ∀ m : stalk Λ G (GenBr.genPt k[X]),
        (∀ x : Gal (GenBr.genPt k[X]), AbsWild.rst L0 (AbsWild.conjK k[X] x) ∈
          ((AbsWild.locData k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
            (AbsWild.hk_of_over k (isClosed_tInf k) hQt) L0).ramFn.upper v).map (Subgroup.subtype _) →
          galRep Λ G (GenBr.genPt k[X]) (thInf k x) m = m) → m = 0

end Defs

section Cnj

variable (A : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k]
  [Algebra k A] {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* κ0 A)

include hk ιq in
/-- **Herbrand lifts into `Pw` fixing the AS root**: for `v > N`, `τ0 ∈ I(Q_L0)^v` is `rst L0 (conjK σ)` with
`σ ∈ Pw`, `conjK σ y = y`. -/
theorem exists_pw_upper_fix {p : ℕ} [Fact p.Prime] [CharP (κ0 A) p] {y : (EtCompact.GenPt.genS A).Ω}
    {g : κ0 A} {N : ℕ} (hy : y ^ Fintype.card Fq - y = algebraMap (κ0 A) (EtCompact.GenPt.genS A).Ω g)
    (P : HeightOneSpectrum A) (hP : P.asIdeal = Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))
    (hg : Swan.adicAdd P g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq))
    (L0 : FiniteGaloisIntermediateField (κ0 A) (EtCompact.GenPt.genS A).Ω)
    [Fintype ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 A] L0))] {v : ℚ} (hv : (N : ℚ) < v)
    {τ0 : (AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 A] L0)} (hτ0 : τ0 ∈ (AbsWild.locData k h0 hk L0).ramFn.upper v) :
    ∃ σ ∈ AbsWild.Pw A k h0 hk, AbsWild.rst L0 (AbsWild.conjK A σ) = τ0 ∧ AbsWild.conjK A σ y = y := by
  obtain ⟨σ0, hσ0, h1, h2⟩ := Tw.exists_pw0_upper_fix k h0 hk (p := p) Fq ιq hy P hP hg hN hcop L0 hv hτ0
  refine ⟨(AbsWild.conjK A).symm σ0, ?_, ?_, ?_⟩
  · rw [AbsWild.mem_Pw, MulEquiv.apply_symm_apply]
    exact hσ0
  · rw [MulEquiv.apply_symm_apply]
    exact h1
  · rw [MulEquiv.apply_symm_apply]
    exact h2

end Cnj

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

/-- Herbrand lifts into `PwT` with `asVal f = 0`, for `v > deg f`. -/
theorem exists_pwT_upper_fix (f : k[X]) (hN : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree)
    (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [hQ : Q.IsPrime] (hQt : OverInf k Q)
    (L0 : FiniteGaloisIntermediateField (κ0 k[X]) (GenPt.genS k[X]).Ω)
    [Fintype ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 k[X]] L0))] {v : ℚ} (hv : (f.natDegree : ℚ) < v)
    {τ0 : (AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 k[X]] L0)}
    (hτ0 : τ0 ∈ (AbsWild.locData k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
      (AbsWild.hk_of_over k (isClosed_tInf k) hQt) L0).ramFn.upper v) :
    ∃ π ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt,
      AbsWild.rst L0 (AbsWild.conjK k[X] π) = τ0 ∧
      asVal Fq k[X] (FractionRing k[X]) f (GenBr.genToPi1 k[X] (FractionRing k[X]) (thInf k π)) = 0 := by
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have := AbsWild.charP_κ0 k[X] k (ringChar Fq)
  have hf : f ≠ 0 := fun h => by simp [h] at hN
  obtain ⟨π, hπ, hL, h⟩ := exists_pw_upper_fix k[X] k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
    (AbsWild.hk_of_over k (isClosed_tInf k) hQt) Fq (ιInf Fq k) (p := ringChar Fq) (yInf_root Fq k f)
    (PInf k) hQt.symm (adicAdd_gInf k f hf) hN (coprime_card Fq _ hpN) L0 hv hτ0
  refine ⟨π, hπ, hL, (ιInf Fq k).injective ((algebraMap (κ0 k[X]) (GenPt.genS k[X]).Ω).injective ?_)⟩
  have h4 : AbsWild.conjK k[X] π (yInf Fq k f) = GenPt.conj k[X] π (yInf Fq k f) := rfl
  rw [h4, conj_yInf] at h
  rw [map_zero, map_zero]
  linear_combination -h

end AS

section F4

variable (Fq : Type) [Field Fq] [Fintype Fq] {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
  (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]
  (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- **(f4, any degree) `G ⊗ L_ψ(f)` is totally wild at `∞`** when all `∞`-breaks of `G` are `> deg f`
(`UpperNoFix`), `1 ≤ deg f`, `p ∤ deg f`. -/
theorem wInf_tens_Lpsi_brkGT (G : EtSh Λ (A1 k)) (f : k[X]) (hN : 1 ≤ f.natDegree)
    (hpN : ¬ ringChar Fq ∣ f.natDegree) (hGb : UpperNoFix k G f.natDegree) :
    WInf k (G ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] f)) := by
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  rw [lpsi_eq_pullA1]
  refine wInf_of_wGen k (p := ringChar Fq) hl hΛ _ fun Q hQ hQt v hv => ?_
  have := hQ
  obtain ⟨L0, hfac, w, hw, hG0⟩ := hGb Q hQ hQt
  let : Fintype ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 k[X]] L0)) := Fintype.ofFinite _
  refine noFix_tens_one G ((pull (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f)) Λ).obj (Lu Fq Λ ψ))
    (GenBr.genPt k[X])
    {σ | ∃ π ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt,
      asVal Fq k[X] (FractionRing k[X]) f (GenBr.genToPi1 k[X] (FractionRing k[X]) (thInf k π)) = 0 ∧
        thInf k π = σ}
    (bridgeA1 Fq ψ k f)
    (fun σ => lpsiChar Fq k[X] (FractionRing k[X]) ψ f (GenBr.genToPi1 k[X] (FractionRing k[X]) σ))
    (bridgeA1_aut Fq ψ k f) ?_ ?_ v ?_
  · rintro σ ⟨π, -, hπ0, rfl⟩
    rw [lpsiChar_apply, hπ0, AddChar.map_zero_eq_one]
  · intro n hn
    refine hG0 n fun x hx => ?_
    obtain ⟨τ0, hτ0, hτ0e⟩ := Subgroup.mem_map.1 hx
    obtain ⟨π, hπ, hπL, hπ0⟩ := exists_pwT_upper_fix Fq k f hN hpN Q hQt L0 hw hτ0
    have e1 : AbsWild.rst L0 (AbsWild.conjK k[X] (π⁻¹ * x)) = 1 := by
      rw [map_mul, map_mul, map_inv, map_inv, hπL, ← hτ0e, Subgroup.coe_subtype, inv_mul_cancel]
    have h2 := hfac _ e1
    have hx : thInf k x = thInf k π * thInf k (π⁻¹ * x) := by rw [← map_mul, mul_inv_cancel_left]
    rw [hx, map_mul (galRep Λ G (GenBr.genPt k[X])), h2, mul_one]
    exact hn _ ⟨π, hπ, hπ0, rfl⟩
  · rintro σ ⟨π, hπ, -, rfl⟩
    exact hv π hπ

include hl hΛ in
/-- **(f4) `G ⊗ L_ψ(c t + d)` is totally wild at `∞`** for `c ≠ 0` and all `∞`-breaks of `G` `> 1`. -/
theorem wInf_tens_Lpsi_lin_brkGT (G : EtSh Λ (A1 k)) (c d : k) (hc : c ≠ 0) (hGb : UpperNoFix k G 1) :
    WInf k (G ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] (C c * X + C d))) := by
  have hp : (ringChar Fq).Prime := CharP.char_is_prime Fq _
  have h1 : (C c * X + C d : k[X]).natDegree = 1 := natDegree_linear hc
  refine wInf_tens_Lpsi_brkGT Fq ψ k l hl m hΛ G _ h1.ge
    (by rw [h1]; exact fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)) ?_
  rw [h1, Nat.cast_one]
  exact hGb

end F4

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Brk3 =====
section

/-!
# S4-EtH2-W (f4, the fibre `y = 0` of Class (1)): `G` and `G ⊗ L_ψ(d)` are totally wild when all breaks `> v0 ≥ 0`

* `asVal_C_eq_zero`: `L_ψ` of a constant `d ∈ k` is geometrically trivial (`k` algebraically closed);
* `wGen_of_upperNoFix`, **`wInf_of_upperNoFix`**: `UpperNoFix k G v0` with `0 ≤ v0` gives `W∞` for `G` itself;
* `wInf_tens_Lpsi_const_brkGT`: the same for `G ⊗ L_ψ(d)`;
* **`wInf_tens_Lpsi_lin_brkGT'`**: `G ⊗ L_ψ(c t + d)` is totally wild at `∞` for EVERY `c` (including `c = 0`) when all
  `∞`-breaks of `G` are `> 1` (all fibres of the Class (1) family `K ⊗ L_ψ(x y)`);
* `hc2_eq_zero_of_upperNoFix`, `hc2_eq_zero_tens_Lpsi_lin_brkGT'`: the `H²_c(A¹_k, -) = 0` corollaries.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

section Const

variable (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

/-- **`L_ψ` of a constant is geometrically trivial**: `asVal (C d) σ = 0` (`k` algebraically closed). -/
theorem asVal_C_eq_zero (d : k) (σ : Pi1 k[X] (FractionRing k[X])) :
    asVal Fq k[X] (FractionRing k[X]) (C d) σ = 0 := by
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hdeg : (X ^ Fintype.card Fq - X + C d : k[X]).natDegree = Fintype.card Fq := by
    rw [natDegree_add_C, FiniteField.X_pow_card_sub_X_natDegree_eq k hq]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (X ^ Fintype.card Fq - X + C d : k[X])
    (natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega)).ne'
  have hc' : c ^ Fintype.card Fq - c + d = 0 := by simpa using hc
  set z : FractionRing k[X] := algebraMap k[X] (FractionRing k[X]) (C c) with hzdef
  have hz : z ^ Fintype.card Fq - z + algebraMap k[X] (FractionRing k[X]) (C d) = 0 := by
    have h0 : (C c) ^ Fintype.card Fq - C c + C d = (0 : k[X]) := by
      rw [← C_pow, ← C_sub, ← C_add, hc', C_0]
    rw [hzdef, ← map_pow, ← map_sub, ← map_add, h0, map_zero]
  have hy : ((algebraMap (FractionRing k[X]) (maxUnram k[X] (FractionRing k[X])) z :
      maxUnram k[X] (FractionRing k[X])) : AlgebraicClosure (FractionRing k[X])) ∈
      (asPoly Fq k[X] (FractionRing k[X]) (C d)).rootSet (AlgebraicClosure (FractionRing k[X])) := by
    rw [mem_rootSet]
    refine ⟨asPoly_ne_zero Fq k[X] (FractionRing k[X]) _, ?_⟩
    have h1 : ((algebraMap (FractionRing k[X]) (maxUnram k[X] (FractionRing k[X])) z :
        maxUnram k[X] (FractionRing k[X])) : AlgebraicClosure (FractionRing k[X])) =
        algebraMap (FractionRing k[X]) (AlgebraicClosure (FractionRing k[X])) z := rfl
    rw [h1, asPoly, map_add, map_sub, map_pow, aeval_X, aeval_C, ← map_pow, ← map_sub, ← map_add, hz,
      map_zero]
  have h := asVal_eq_of_root Fq k[X] (FractionRing k[X]) (C d) σ hy
  rw [AlgEquiv.commutes, sub_self] at h
  exact (algebraMap Fq (AlgebraicClosure (FractionRing k[X]))).injective (h.trans (map_zero _).symm)

end Const

section Gen

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **All `∞`-breaks `> v0 ≥ 0` ⇒ no nonzero `θ∞(Pw)`-fixed vector** (generic-stalk form `WGen`). -/
theorem wGen_of_upperNoFix {p : ℕ} [Fact p.Prime] [CharP k p] (G : EtSh Λ (A1 k)) {v0 : ℚ} (hv0 : 0 ≤ v0)
    (hGb : UpperNoFix k G v0) : WGen k G := by
  have := AbsWild.charP_κ0 k[X] k p
  intro Q hQ hQt n hn
  have := hQ
  obtain ⟨L0, hfac, w, hw, hG0⟩ := hGb Q hQ hQt
  let : Fintype ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 k[X]] L0)) := Fintype.ofFinite _
  refine hG0 n fun x hx => ?_
  obtain ⟨τ0, hτ0, hτ0e⟩ := Subgroup.mem_map.1 hx
  obtain ⟨σ0, hσ0, hσL, -⟩ := Tw.exists_pw0_upper k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
    (AbsWild.hk_of_over k (isClosed_tInf k) hQt) (p := p) L0 L0 (hv0.trans_lt hw) hτ0
  have hπ : (AbsWild.conjK k[X]).symm σ0 ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt := by
    exact (AbsWild.mem_Pw k[X] k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
      (AbsWild.hk_of_over k (isClosed_tInf k) hQt)).2 (by rw [MulEquiv.apply_symm_apply]; exact hσ0)
  have hπL : AbsWild.rst L0 (AbsWild.conjK k[X] ((AbsWild.conjK k[X]).symm σ0)) = τ0 := by
    rw [MulEquiv.apply_symm_apply]
    exact hσL
  have e1 : AbsWild.rst L0 (AbsWild.conjK k[X] (((AbsWild.conjK k[X]).symm σ0)⁻¹ * x)) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, hπL, ← hτ0e, Subgroup.coe_subtype, inv_mul_cancel]
  have h2 := hfac _ e1
  have hx' : thInf k x = thInf k ((AbsWild.conjK k[X]).symm σ0) *
      thInf k (((AbsWild.conjK k[X]).symm σ0)⁻¹ * x) := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [hx', map_mul (galRep Λ G (GenBr.genPt k[X])), h2, mul_one]
  exact hn _ hπ

end Gen

section F4

variable (Fq : Type) [Field Fq] [Fintype Fq] {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
  (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]
  (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- **`G ⊗ L_ψ(d)` is totally wild at `∞`** for a constant `d` when all `∞`-breaks of `G` are `> v0 ≥ 0`. -/
theorem wInf_tens_Lpsi_const_brkGT (G : EtSh Λ (A1 k)) (d : k) {v0 : ℚ} (hv0 : 0 ≤ v0)
    (hGb : UpperNoFix k G v0) : WInf k (G ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] (C d))) := by
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  rw [lpsi_eq_pullA1]
  refine wInf_of_wGen k (p := ringChar Fq) hl hΛ _ fun Q hQ hQt v hv => ?_
  refine noFix_tens_one G ((pull (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] (C d))) Λ).obj (Lu Fq Λ ψ))
    (GenBr.genPt k[X]) {σ | ∃ π ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt, thInf k π = σ}
    (bridgeA1 Fq ψ k (C d))
    (fun σ => lpsiChar Fq k[X] (FractionRing k[X]) ψ (C d) (GenBr.genToPi1 k[X] (FractionRing k[X]) σ))
    (bridgeA1_aut Fq ψ k (C d)) ?_ ?_ v ?_
  · intro σ _
    rw [lpsiChar_apply, asVal_C_eq_zero, AddChar.map_zero_eq_one]
  · intro n hn
    exact wGen_of_upperNoFix k (p := ringChar Fq) G hv0 hGb Q hQ hQt n fun π hπ => hn _ ⟨π, hπ, rfl⟩
  · rintro σ ⟨π, hπ, rfl⟩
    exact hv π hπ

include hl hΛ in
/-- **(f4, every fibre of `K ⊗ L_ψ(x y)`) `G ⊗ L_ψ(c t + d)` is totally wild at `∞`** for EVERY `c` (`c = 0`
included) when all `∞`-breaks of `G` are `> 1`. -/
theorem wInf_tens_Lpsi_lin_brkGT' (G : EtSh Λ (A1 k)) (c d : k) (hGb : UpperNoFix k G 1) :
    WInf k (G ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] (C c * X + C d))) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [C_0, zero_mul, zero_add]
    exact wInf_tens_Lpsi_const_brkGT Fq ψ k l hl m hΛ G d zero_le_one hGb
  · exact wInf_tens_Lpsi_lin_brkGT Fq ψ k l hl m hΛ G c d hc hGb

include hl hΛ in
/-- **`H²_c(A¹_k, G ⊗ L_ψ(c t + d)) = 0`** for every `c, d` and `G` lisse with all `∞`-breaks `> 1`. -/
theorem hc2_eq_zero_tens_Lpsi_lin_brkGT' [Algebra.IsAlgebraic Fq k] (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (c d : k) (hGb : UpperNoFix k G 1)
    (e : (A1.cpt k).Hc Λ Set.univ (G ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] (C c * X + C d))) 2) :
    e = 0 :=
  hc2_eq_zero_of_wInf k Fq l hl m hΛ _ (hG.tens (isLisse_Lpsi Fq Λ ψ _ _ _))
    (wInf_tens_Lpsi_lin_brkGT' Fq ψ k l hl m hΛ G c d hGb) e

end F4

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_FourierA_NftDef =====
section

/-!
# S4-FourierA, part N1: the naive Fourier transform on `A^1` and its fibres

`NFT q G = R^q pr_2! (pr_1^* G ⊗ L_psi(x·y))` on `A^1_x × A^1_y ⟶ A^1_y`, with the kernel sheaf
`lineSh Fq K Λ ψ 0 (γA K[X] X) G` of S4-EtOrth (first factor `x` integrated, FOV-LINE convention);
`NFTbar` uses `L_psi(-x·y)`.
* `lineφ K s = fibSec ≫ swap`: the fibre section `x ↦ (x, s)` in the `fovSh` coordinates of `lineSh`;
* **`lineFibIso`**: `fibSec^* lineSh 0 l' G ≅ G ⊗ L_psi(a·l')` when `s` has coordinate `a`;
* **`nftFibIso`**: `fibSec^* (pr_1^* G ⊗ L_psi(x·y)) ≅ G ⊗ L_psi(a·x)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Def

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **The naive Fourier transform** `NFT_q(G) = R^q pr_2! (pr_1^* G ⊗ L_psi(x·y))` on `A^1`. -/
abbrev NFT (q : ℕ) (G : EtSh Λ (A1 K)) : EtSh Λ (A1 K) :=
  (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ q).obj (lineSh Fq K Λ ψ 0 (γA K[X] X) G)

end Def

section Fib

variable (K : Type) [Field K] (s : GeomPt (A1 K)) [IsIso (s.pt ≫ A1.toSpecK K)]

/-- The fibre section `x ↦ (x, s)` read in the `fovSh` coordinates of `lineSh`. -/
abbrev lineφ : A1 K ⟶ pullback (A1.toSpecK K) (A1.toSpecK K) :=
  fibSec K (A1.toSpecK K) s ≫ (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom

theorem lineφ_snd : lineφ K s ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) = 𝟙 (A1 K) := by
  simp only [lineφ, Category.assoc, pullbackSymmetry_hom_comp_snd, fibSec_fst]

theorem lineφ_fst : lineφ K s ≫ pullback.fst (A1.toSpecK K) (A1.toSpecK K) =
    fibSec K (A1.toSpecK K) s ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) := by
  simp only [lineφ, Category.assoc, pullbackSymmetry_hom_comp_fst]

theorem lineφ_ι (Fq : Type) [Field Fq] [Algebra Fq K] :
    (lineφ K s).appTop.hom.comp (ιP Fq K (A1.toSpecK K)) = ιA Fq K[X] := by
  rw [ιOf_comp, ← Category.assoc, lineφ_snd, Category.id_comp, ιOf_A1]

theorem lineφ_lin (l' : Γ(A1 K, ⊤)) (a : K)
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a)) :
    (lineφ K s).appTop.hom (linP K (A1.toSpecK K) 0 l') = γA K[X] (C a) * l' := by
  have h1 : (lineφ K s).appTop.hom (tP K (A1.toSpecK K)) = γA K[X] (C a) := by
    rw [tP, ← appTop_comp_apply, lineφ_fst, appTop_comp_apply, ← ha, liftP]
  have h2 : (lineφ K s).appTop.hom (liftP K (A1.toSpecK K) l') = l' := by
    rw [liftP, ← appTop_comp_apply, lineφ_snd]
    rfl
  rw [linP, map_add, map_mul, h1, h2, liftP, map_zero, map_zero, zero_add]

variable (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [IsAlgClosed K] (Λ : Type) [CommRing Λ]
  [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **The fibre of the line kernel**: `fibSec^* (pr_1^* G ⊗ L_psi(y·l'(x))) ≅ G ⊗ L_psi(a·l')` at a `K`-rational
geometric point `s` of coordinate `a`. -/
def lineFibIso (l' : Γ(A1 K, ⊤)) (G : EtSh Λ (A1 K)) (a : K)
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a)) :
    (pull (fibSec K (A1.toSpecK K) s) Λ).obj (lineSh Fq K Λ ψ 0 l' G) ≅
      G ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a) * l') :=
  (pullCompIso Λ (fibSec K (A1.toSpecK K) s) (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom).symm.app _ ≪≫
    pullTensIsoGen Λ (lineφ K s) _ _ ≪≫
    tensorIso (pullLpsiIso Fq Λ ψ (lineφ K s) _ _ ≪≫
        lpsiCongr Fq Λ ψ (lineφ_ι K s Fq) (lineφ_lin K s l' a ha))
      ((pullCompIso Λ (lineφ K s) (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).symm.app G ≪≫
        (pullCongr Λ (lineφ_snd K s)).app G ≪≫ (EtLeray.pullIdIso Λ (A1 K)).app G) ≪≫
    AuxSheaf.tensSw _ _

/-- **The fibre of the Fourier kernel**: `fibSec^* (pr_1^* G ⊗ L_psi(x·y)) ≅ G ⊗ L_psi(a·x)`. -/
def nftFibIso (G : EtSh Λ (A1 K)) (a : K)
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a)) :
    (pull (fibSec K (A1.toSpecK K) s) Λ).obj (lineSh Fq K Λ ψ 0 (γA K[X] X) G) ≅
      G ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a * X)) :=
  lineFibIso K s Fq Λ ψ (γA K[X] X) G a ha ≪≫
    (tensorLeft G).mapIso (lpsiCongr Fq Λ ψ rfl (map_mul (γA K[X]) (C a) X).symm)

end Fib

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_NftVan =====
section

/-!
# S4-FourierA, part N3: **NFT-VAN** on Katz Class (1)

For `G` lisse on `A^1_K` with all `∞`-breaks `> 1` (S4-EtH2-W `UpperNoFix K G 1`):
* `subsingleton_hc2_tens_lin`: `H^2_c(A^1_K, G ⊗ L_psi(a·x)) = 0` for every `a` (S4-EtH2-W Brk3, `c = a`, `d = 0`);
* **`nft_isZero`**: `NFT_q G = 0` for `q ≠ 1` (`q = 0`: S4-EtOrth `isZero_rshriek_zero_line`; `q = 2`: fibrewise
  through `nftFibIso`; `q ≥ 3`: `isZero_rshriek_A1_add_three`); `nftbar_isZero` for `NFTbar`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

omit [IsNoetherianRing Λ] [Finite Λ] in
include hl hΛ in
/-- `H^2_c(A^1_K, G ⊗ L_psi(a·x)) = 0` for `G` lisse with all `∞`-breaks `> 1`. -/
theorem subsingleton_hc2_tens_lin (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G) (hGb : EtH2W.UpperNoFix K G 1) (a : K) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ (G ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a * X))) 2) := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := (nsmul_one (l ^ m)).symm.trans (hΛ 1)
  have e := hcIso Λ (A1.cpt K) ((tensorLeft G).mapIso
    (lpsiCongr Fq Λ ψ rfl (by rw [C_0, add_zero]) :
      Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a * X)) ≅
        Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a * X + C 0)))) 2
  refine ⟨fun x y => e.injective ?_⟩
  rw [EtH2W.hc2_eq_zero_tens_Lpsi_lin_brkGT' Fq ψ K l hl m hΛ' G hG a 0 hGb (e x),
    EtH2W.hc2_eq_zero_tens_Lpsi_lin_brkGT' Fq ψ K l hl m hΛ' G hG a 0 hGb (e y)]

include p hl hΛ in
/-- **NFT-VAN**: `NFT_q G = 0` for `q ≠ 1` when `G` is lisse with all `∞`-breaks `> 1`. -/
theorem nft_isZero (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G) (hGb : EtH2W.UpperNoFix K G 1) (q : ℕ) (hq : q ≠ 1) :
    IsZero (NFT Fq K Λ ψ q G) := by
  rcases Nat.lt_or_ge q 2 with h2 | h2
  · obtain rfl : q = 0 := by omega
    exact isZero_rshriek_zero_line Fq K Λ ψ p l hl m hΛ 0 _ G hG
  rcases Nat.eq_or_lt_of_le h2 with rfl | h3
  · refine isZero_rshriek_A1_of_fib K Λ p l hl m hΛ (A1.toSpecK K) _ 2 fun s _ => ?_
    obtain ⟨a, ha⟩ := exists_fibSec_liftP K (A1.toSpecK K) s (γA K[X] X)
    have := subsingleton_hc2_tens_lin Fq K Λ ψ l hl m hΛ G hG hGb a
    exact (hcIso Λ (A1.cpt K) (nftFibIso K s Fq Λ ψ G a ha) 2).injective.subsingleton
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 3 := ⟨q - 3, by omega⟩
    exact isZero_rshriek_A1_add_three K Λ p l hl m hΛ (A1.toSpecK K) _ n

end RamanujanPetersson.FourierA

end

end


