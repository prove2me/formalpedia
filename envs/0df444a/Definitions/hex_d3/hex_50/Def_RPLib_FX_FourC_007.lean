-- Prove2me | Definitions.hex_d3.hex_50.Def_RPLib_FX_FourC_007
-- name    : RPLib_FX_FourC_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T15:08:09.942908+00:00
-- url     : https://prove2.me/theorems/d35086ec-15ca-5809-bac3-f96803793c0c
-- title:
--   Irreducibility of Katz's auxiliary sheaf, library file 007
-- statement:
--   File 007 of the library for the irreducibility of Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierC_Les`: S4-FourierC, part 19: two stalk forms of the long exact sequence of `R^q f_!`
--   * `S4.Def_RP_FourierC_Gen`: S4-FourierC, part 18: `NFTbar₂ H` has finite support
--   * `S4.Def_RP_FourierC_NftF`: S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks
--   * `S4.Def_RP_FourierC_NftFs`: S4-FourierC, part 31b: `NFTbar` on a short exact sequence of lisse sheaves with free stalks, the kernel
--   * `S4.Def_RP_FourierC_IrrF`: S4-FourierC, part 32 (T2, T3 over `O_λ / λ ^ n`): irreducibility relative to free quotients
--   * `S4.Def_RP_FourierC_DetL`: S4-FourierC, part 38b (K12 over `E_λ`): `det G₁` is geometrically of finite order
--
--   **Formalization note.** One file of a library formalizing the geometric irreducibility of Katz's auxiliary sheaf $G_1 = R^1\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$ on $\mathbb A^2_K$, where $K$ is an algebraic closure of a finite field of characteristic $p$ and the coefficients are finite local rings of residue characteristic $\ell \ne p$ (étale sheaves of $\Lambda$-modules `EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), or a discrete valuation ring $\mathcal O$ with fraction field $E$, through lattices with compatible reductions (`KatzLevel`). The results are that $G_1$ is irreducible over $E$ if $\mathcal L_\psi(T^N) \otimes \mathcal F$ is (`irrOver_auxR`, through the naive Fourier transform and Fourier inversion, `isIrrFree_nft`), and that its determinant has finite order on $\pi_1(\mathbb A^2_K)$ (`det_auxR_lat_pow_eq_one`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, naive Fourier transform and cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`, `RPLib_FX_EtCupB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001)

import Mathlib
import Definitions.hex_e4.hex_fa.Def_RPLib_FX_FourC_001
import Definitions.hex_7e.hex_be.Def_RPLib_FX_FourC_002
import Definitions.hex_74.hex_e0.Def_RPLib_FX_FourC_003
import Definitions.hex_b6.hex_39.Def_RPLib_FX_FourC_004
import Definitions.hex_b8.hex_18.Def_RPLib_FX_FourC_005

/-!
# Irreducibility of Katz's auxiliary sheaf, library file 007

Declarations of the formalization of the geometric irreducibility of Katz's auxiliary sheaf
G_1 = R^1 pr_!(L_psi(T^N + aT + bT^e) tensor pr_T^*F) on the affine plane over an algebraic closure of a finite
field, and of the finite order of its determinant (irrOver_auxR, det_auxR_lat_pow_eq_one): lisse subsheaves and
the naive Fourier transform, Fourier inversion, the restriction to the line b = 0, lattices over a discrete
valuation ring and their reductions, characters of the fundamental group of affine space,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Artin-Schreier and naive Fourier transform libraries RPLib_FX_EtPBC*,
RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_FourA_*, RPLib_FX_FourB_* and RPLib_FX_EtCup*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FourierC_Les`: S4-FourierC, part 19: two stalk forms of the long exact sequence of `R^q f_!`
* `S4.Def_RP_FourierC_Gen`: S4-FourierC, part 18: `NFTbar₂ H` has finite support
* `S4.Def_RP_FourierC_NftF`: S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks
* `S4.Def_RP_FourierC_NftFs`: S4-FourierC, part 31b: `NFTbar` on a short exact sequence of lisse sheaves with free stalks, the kernel
* `S4.Def_RP_FourierC_IrrF`: S4-FourierC, part 32 (T2, T3 over `O_λ / λ ^ n`): irreducibility relative to free quotients
* `S4.Def_RP_FourierC_DetL`: S4-FourierC, part 38b (K12 over `E_λ`): `det G₁` is geometrically of finite order
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierC_Les =====
section

/-!
# S4-FourierC, part 19: two stalk forms of the long exact sequence of `R^q f_!`

For `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` and a `PBCGood` geometric point `s`:
* `rshriek_stalk_surjective`: `(R^q X₂)_s ⟶ (R^q X₃)_s` is surjective when `(R^(q+1) X₁)_s = 0` (the hypothesis is at
  `s` only, unlike `EtPBC.C1.rshriek_stalk_epi`);
* `rshriek_stalk_succ_isZero`: conversely, if that map is surjective and `(R^(q+1) X₂)_s = 0`, then
  `(R^(q+1) X₁)_s = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 Abelian

section ExtGen

end ExtGen

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- `(R^(q+1) X₁)_s = 0` when `(R^q X₂)_s ⟶ (R^q X₃)_s` is surjective and `(R^(q+1) X₂)_s = 0`. -/
theorem rshriek_stalk_succ_isZero (hg : PBCGood Λ c.fbar s) {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact)
    (q : ℕ) (hsurj : Function.Surjective ((s.stalkF Λ).map ((c.Rshriek Λ q).map S.g)).hom)
    (h0 : IsZero ((s.stalkF Λ).obj ((c.Rshriek Λ (q + 1)).obj S.X₂))) :
    IsZero ((s.stalkF Λ).obj ((c.Rshriek Λ (q + 1)).obj S.X₁)) := by
  have hs2 : Subsingleton (ToType ((s.stalkF Λ).obj ((c.Rshriek Λ (q + 1)).obj S.X₂))) :=
    ModuleCat.subsingleton_of_isZero h0
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x => ?_)
  apply (pbcEquivC c s hg S.X₁ (q + 1)).injective
  rw [map_zero]
  refine ext_succ_eq_zero _ _ _ _ (fibSC_shortExact c s hS) q (fun z => ?_) _ ?_
  · obtain ⟨y, hy⟩ := hsurj ((pbcEquivC c s hg S.X₃ q).symm z)
    refine ⟨pbcEquivC c s hg S.X₂ q y, ?_⟩
    have h := pbcEquivC_natural c s hg S.g q y
    exact h.symm.trans ((congrArg (pbcEquivC c s hg S.X₃ q) hy).trans (AddEquiv.apply_symm_apply _ _))
  · have h := pbcEquivC_natural c s hg S.f (q + 1) x
    refine h.symm.trans ?_
    rw [Subsingleton.elim ((ConcreteCategory.hom ((s.stalkF Λ).map ((c.Rshriek Λ (q + 1)).map S.f))) x) 0,
      map_zero]

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Gen =====
section

/-!
# S4-FourierC, part 18: `NFTbar₂ H` has finite support

* `isZero_genStalk_of_off`: a sheaf on `A¹` with zero stalks at the closed points of a nonempty basic open set has
  zero generic stalk;
* `fibSec_liftP_poly`: at a `K`-rational point of coordinate `a` the fibre value of `f ∈ K[x]` is `f(a)`;
* **`exists_off_nftbar_two`**: for every lisse `H` (no break hypothesis) the stalks of `NFTbar₂ H` vanish at the closed
  points of a nonempty basic open set, from the finiteness of the exceptional set `BadB`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC RamanujanPetersson.FourierA

section Off

end Off

section Coord

end Coord

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **`NFTbar₂ H` is supported on a finite set** for every lisse `H` on `A¹`: its stalks vanish at the closed points
of a nonempty basic open set. -/
theorem exists_off_nftbar_two (hψ : ∃ a, IsUnit (ψ a - 1)) (H : EtSh Λ (A1 K)) (hH : IsLisse Λ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) → x ∈ (A1 K).basicOpen (γA K[X] h) →
      IsZero (stalk Λ (NFTbar Fq K Λ ψ 2 H) x) := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := (nsmul_one (l ^ m)).symm.trans (hΛ 1)
  have hB := finite_badB Fq ψ K hψ H hH
  refine ⟨∏ b ∈ hB.toFinset, (X + C b), Finset.prod_ne_zero_iff.2 fun b _ => X_add_C_ne_zero b,
    fun x hx hxh => ?_⟩
  have : IsIso ((geomPtAt x).pt ≫ A1.toSpecK K) := isIso_geomPtAt (A1.toSpecK K) x hx
  obtain ⟨a, ha⟩ := exists_coordA1 K (geomPtAt x)
  have hne := fibSec_liftP_ne_zero K (A1.toSpecK K) (geomPtAt x) (γA K[X] (∏ b ∈ hB.toFinset, (X + C b)))
    (by rw [center_geomPtAt]; exact hxh) _ (fibSec_liftP_poly K (geomPtAt x) a ha _)
  have hb : -a ∉ BadB Fq ψ K H := fun hmem => hne (by
    rw [eval_prod]
    exact Finset.prod_eq_zero (hB.mem_toFinset.2 hmem) (by simp))
  have h2 := subsingleton_hc2_of_not_badB Fq ψ K l hl m hΛ' H hH hb
  have h3 : Subsingleton (ToType (((geomPtAt x).stalkF Λ).obj (NFTbar Fq K Λ ψ 2 H))) :=
    (nftbarStalkL Fq K Λ ψ p l hl m hΛ (geomPtAt x) H 2 a ha).injective.subsingleton
  exact ModuleCat.isZero_iff_subsingleton.2 h3

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_NftF =====
section

/-!
# S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks

`Λ` a finite chain ring (`𝔪 = (ϖ)`, `ϖ ^ n = 0`, `n` minimal), e.g. `O_λ / λ ^ n`; the analogue of part 21 (`_Nft`,
`Λ` a field).  `0 ⟶ H ⟶ M ⟶ Q ⟶ 0` lisse on `A¹`, the closed stalks of `M` and `Q` free, `Q ≠ 0`, `NFTbar₁ M` lisse
and `NFTbar₂ M = 0`:
* `free_of_ses`: in a short exact sequence of modules with free finite middle and right terms the left one is free;
* `freeClosed_tb_quot`, `isLisse_tb_quotF`: `NFTbar₁ Q` is lisse with free closed stalks;
The statements on `H` are in `_NftFs`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial

section Gen

end Gen

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Surj

variable {S : ShortComplex (EtSh Λ (A1 K))} (hS : S.ShortExact)

include p hl hΛ hS in
/-- `NFTbar₁ M ⟶ NFTbar₁ Q` is generically surjective. -/
theorem genSurj_tbF (hψ : ∃ a, IsUnit (ψ a - 1)) (h1 : IsLisse Λ S.X₁) :
    GenSurj K ((TB Fq K Λ ψ 1).map S.g) := by
  obtain ⟨h, hh, hoff⟩ := exists_off_nftbar_two Fq K Λ ψ p l hl m hΛ hψ S.X₁ h1
  refine genSurj_of_off K _ h hh fun x hx hxh => ?_
  exact rshriek_stalk_surjective (cQ K) (geomPtAt x) (goodA1 K Λ p l hl m hΛ x hx)
    (lBarF_shortExact Fq K Λ ψ hS) 1
    ((hoff x hx hxh).of_iso (((geomPtAt x).stalkF Λ).mapIso (tbIso Fq K Λ ψ 2 S.X₁)))

end Surj

section Main

variable {Λ} [IsLocalRing Λ] {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ} (hn : ϖ ^ n = 0)
  (hn' : ∀ m < n, ϖ ^ m ≠ 0)
  {S : ShortComplex (EtSh Λ (A1 K))} (hS : S.ShortExact)
  (hψ : ∃ a, IsUnit (ψ a - 1)) (h1 : IsLisse Λ S.X₁) (h3 : IsLisse Λ S.X₃)
  (hf2 : C4.FreeClosedStalks Λ S.X₂) (hf3 : C4.FreeClosedStalks Λ S.X₃) (h30 : ¬ IsZero S.X₃)
  (hM1 : IsLisse Λ ((TB Fq K Λ ψ 1).obj S.X₂)) (hM2 : IsZero ((TB Fq K Λ ψ 2).obj S.X₂))

include p hl hΛ hS hψ h1 h3 hf3 h30 hM1 in
/-- `NFTbar₁ M ⟶ NFTbar₁ Q` is an epimorphism. -/
theorem epi_tbF : Epi ((TB Fq K Λ ψ 1).map S.g) :=
  epi_of_gen K _ hM1 (hcZero_tbF Fq K Λ ψ p l hl m hΛ S.X₃ h3 hf3 h30) (genSurj_tbF Fq K Λ ψ p l hl m hΛ hS hψ h1)

end Main

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_NftFs =====
section

/-!
# S4-FourierC, part 31b: `NFTbar` on a short exact sequence of lisse sheaves with free stalks, the kernel

Setting of `_NftF`: `0 ⟶ H ⟶ M ⟶ Q ⟶ 0` lisse on `A¹`, free closed stalks, `Q ≠ 0`, `NFTbar₁ M` lisse, `NFTbar₂ M = 0`:
* `nftbar_two_subF`: `NFTbar₂ H = 0`;
* `tb_shortExactF`, `isLisse_tb_subF`: `0 ⟶ NFTbar₁ H ⟶ NFTbar₁ M ⟶ NFTbar₁ Q ⟶ 0` is exact, `NFTbar₁ H` is lisse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Main

variable {Λ} [IsLocalRing Λ] {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ} (hn : ϖ ^ n = 0)
  (hn' : ∀ m < n, ϖ ^ m ≠ 0)
  {S : ShortComplex (EtSh Λ (A1 K))} (hS : S.ShortExact)
  (hψ : ∃ a, IsUnit (ψ a - 1)) (h1 : IsLisse Λ S.X₁) (h3 : IsLisse Λ S.X₃)
  (hf2 : C4.FreeClosedStalks Λ S.X₂) (hf3 : C4.FreeClosedStalks Λ S.X₃) (h30 : ¬ IsZero S.X₃)
  (hM1 : IsLisse Λ ((TB Fq K Λ ψ 1).obj S.X₂)) (hM2 : IsZero ((TB Fq K Λ ψ 2).obj S.X₂))

include p hl hΛ hS hψ h1 h3 hf3 h30 hM1 hM2 in
/-- `NFTbar₂ H = 0`. -/
theorem nftbar_two_subF : IsZero ((TB Fq K Λ ψ 2).obj S.X₁) :=
  isZero_of_closed (A1.toSpecK K) _ fun x hx =>
    rshriek_stalk_succ_isZero (cQ K) (geomPtAt x) (goodA1 K Λ p l hl m hΛ x hx) (lBarF_shortExact Fq K Λ ψ hS) 1
      (stalk_surjective_of_gen K _ hM1 (hcZero_tbF Fq K Λ ψ p l hl m hΛ S.X₃ h3 hf3 h30)
        (genSurj_tbF Fq K Λ ψ p l hl m hΛ hS hψ h1) x hx)
      (Functor.map_isZero ((geomPtAt x).stalkF Λ) hM2)

include p hl hΛ hS hψ h1 h3 hf3 h30 hM1 in
/-- **`0 ⟶ NFTbar₁ H ⟶ NFTbar₁ M ⟶ NFTbar₁ Q ⟶ 0` is exact.** -/
theorem tb_shortExactF : (S.map (TB Fq K Λ ψ 1)).ShortExact := by
  have hS' := lBarF_shortExact Fq K Λ ψ hS
  have hG := goodA1 K Λ p l hl m hΛ
  exact ShortComplex.ShortExact.mk' (rshriek_exact (cQ K) (A1.toSpecK K) hG hS' 1)
    (rshriek_mono (cQ K) (A1.toSpecK K) hG hS' 0
      ((nftbar_isZero_zero Fq K Λ ψ p l hl m hΛ S.X₃ h3).of_iso (tbIso Fq K Λ ψ 0 S.X₃)))
    (epi_tbF Fq K ψ p l hl m hΛ hS hψ h1 h3 hf3 h30 hM1)

end Main

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_IrrF =====
section

/-!
# S4-FourierC, part 32 (T2, T3 over `O_λ / λ ^ n`): irreducibility relative to free quotients

`Λ` a finite chain ring (`𝔪 = (ϖ)`, `ϖ ^ n = 0`, `n` minimal), e.g. `O_λ / λ ^ n`.  `IsIrrFree Λ G`: the lisse sheaf
`G ≠ 0` has no nonzero proper lisse subsheaf whose quotient is lisse with free closed stalks.  This is the level-`n`
form of "irreducible over `E_λ`" (part 34); over a field it is `IsIrrLisse`.
* `isIrrFree_of_tb`, **`isIrrFree_nft`**: `NFT₁` preserves it (for `∞`-breaks `> 1`);
* **`isIrrFree_nftTw`**, **`isIrrFree_auxR`** (Katz pp. 26-27): the Katz input on the line `b = 0` and `G₁` on `A²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.AuxSheaf

section Def

end Def

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)

include p hl in
/-- A lisse sheaf with free closed stalks and `NFTbar₁ = NFTbar₂ = 0` is zero. -/
theorem isZero_of_tbF (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (M : EtSh Λ (A1 K))
    (hM : IsLisse Λ M) (hMf : C4.FreeClosedStalks Λ M)
    (h1 : IsZero ((TB Fq K Λ ψ 1).obj M)) (h2 : IsZero ((TB Fq K Λ ψ 2).obj M)) : IsZero M :=
  isZero_of_nftbar_all Fq K Λ ψ p l hl m hΛ hψ M hMf fun q =>
    match q with
    | 0 => nftbar_isZero_zero Fq K Λ ψ p l hl m hΛ M hM
    | 1 => h1.of_iso (tbIso Fq K Λ ψ 1 M).symm
    | 2 => h2.of_iso (tbIso Fq K Λ ψ 2 M).symm
    | n + 3 => nftbar_isZero_three Fq K Λ ψ p l hl m hΛ M n

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_DetL =====
section

/-!
# S4-FourierC, part 38b (K12 over `E_λ`): `det G₁` is geometrically of finite order

* `card_residueUnits_eq`: the residue fields of `O` and of `O / ϖ ^ n` have the same number of units;
* `auxR_gen_basis`: the generic stalk of `G₁` is free of rank `r`;
* **`det_auxR_lat_pow_eq_one`** (Katz p. 27): `det (g | TG) ^ #k_λˣ = 1` for `g ∈ π₁(A²_K)`, `TG` the lattice of `G₁`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.AuxSheaf RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial

variable {Fq : Type} [Field Fq] [Fintype Fq] {K : Type} [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] {l N e r : ℕ} (p : ℕ) [Fact l.Prime]

variable {O : Type*} [CommRing O] {ϖ : O}
  {TF : Type*} [AddCommGroup TF] [Module O TF] {TG : Type*} [AddCommGroup TG] [Module O TG]
  {ρF : Representation O (P1K K) TF} {ρG : Representation O (P2K K) TG} [Fact p.Prime] [CharP Fq p]

include p in
/-- **`det G₁` is geometrically of finite order, over `O` (Katz p. 27).** -/
theorem det_auxR_lat_pow_eq_one (hlp : l ≠ p) [IsLocalRing O] [IsHausdorff (Ideal.span {ϖ}) O] [Module.Free O TG]
    [Module.Finite O TG] (L : ∀ n, 1 ≤ n → KatzLevel Fq K l N e r ϖ ρF ρG n) (g : P2K K) :
    LinearMap.det (ρG g) ^ Nat.card (IsLocalRing.ResidueField O)ˣ = 1 := by
  refine det_pow_eq_one_of_levels (ϖ := ϖ) _ _ fun n hn => ?_
  let M := L n hn
  refine ⟨M.Λ, inferInstance, M.φ, fun a ha => ?_, ?_⟩
  · have h1 : a ∈ RingHom.ker M.φ := ha
    rw [M.ker, Ideal.mem_span_singleton'] at h1
    obtain ⟨b, hb⟩ := h1
    exact ⟨b, by rw [← hb, mul_comm]⟩
  · rw [← det_red M.surj M.pow M.redG g, ← card_residueUnits_eq M.φ M.surj, ← coe_detU, ← Units.val_pow_eq_pow_val,
      detU_auxR_pow_eq_one Fq K (FractionRing (MvPolynomial (Fin 2) K)) M.Λ M.ψ p l M.m hlp M.lpow M.F N e M.lisG g,
      Units.val_one]

end RamanujanPetersson.FourierC

end

end


