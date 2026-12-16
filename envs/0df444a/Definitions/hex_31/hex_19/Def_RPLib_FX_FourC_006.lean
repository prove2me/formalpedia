-- Prove2me | Definitions.hex_31.hex_19.Def_RPLib_FX_FourC_006
-- name    : RPLib_FX_FourC_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T15:07:01.646126+00:00
-- url     : https://prove2.me/theorems/31193a8a-48f0-531c-bd9b-134803f62079
-- title:
--   Irreducibility of Katz's auxiliary sheaf, library file 006
-- statement:
--   File 006 of the library for the irreducibility of Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierC_Line`: S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)
--   * `S4.Def_RP_FourierC_Free`: S4-FourierC, part 30a: `NFTbar₁` on an exact sequence of lisse sheaves
--   * `S4.Def_RP_FourierC_FreeTb`: S4-FourierC, part 30b: the closed stalks of `NFTbar₁ M` are free when `NFTbar₂ M = 0`
--   * `S4.Def_RP_FourierC_NftF`: S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks
--   * `S4.Def_RP_FourierC_Inp`: S4-FourierC, part 2: the Fourier input `L_ψ(T^N) ⊗ F` and the lisseness of its transform (K11, step 2)
--   * `S4.Def_RP_FourierC_IrrFA`: S4-FourierC, part 33 (K11 over `O_λ / λ ^ n`): `G₁` is irreducible on `A²` relative to free quotients
--
--   **Formalization note.** One file of a library formalizing the geometric irreducibility of Katz's auxiliary sheaf $G_1 = R^1\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$ on $\mathbb A^2_K$, where $K$ is an algebraic closure of a finite field of characteristic $p$ and the coefficients are finite local rings of residue characteristic $\ell \ne p$ (étale sheaves of $\Lambda$-modules `EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), or a discrete valuation ring $\mathcal O$ with fraction field $E$, through lattices with compatible reductions (`KatzLevel`). The results are that $G_1$ is irreducible over $E$ if $\mathcal L_\psi(T^N) \otimes \mathcal F$ is (`irrOver_auxR`, through the naive Fourier transform and Fourier inversion, `isIrrFree_nft`), and that its determinant has finite order on $\pi_1(\mathbb A^2_K)$ (`det_auxR_lat_pow_eq_one`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, naive Fourier transform and cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`, `RPLib_FX_EtCupB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001)

import Mathlib
import Definitions.hex_7e.hex_be.Def_RPLib_FX_FourC_002
import Definitions.hex_b6.hex_39.Def_RPLib_FX_FourC_004

/-!
# Irreducibility of Katz's auxiliary sheaf, library file 006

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

* `S4.Def_RP_FourierC_Line`: S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)
* `S4.Def_RP_FourierC_Free`: S4-FourierC, part 30a: `NFTbar₁` on an exact sequence of lisse sheaves
* `S4.Def_RP_FourierC_FreeTb`: S4-FourierC, part 30b: the closed stalks of `NFTbar₁ M` are free when `NFTbar₂ M = 0`
* `S4.Def_RP_FourierC_NftF`: S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks
* `S4.Def_RP_FourierC_Inp`: S4-FourierC, part 2: the Fourier input `L_ψ(T^N) ⊗ F` and the lisseness of its transform (K11, step 2)
* `S4.Def_RP_FourierC_IrrFA`: S4-FourierC, part 33 (K11 over `O_λ / λ ^ n`): `G₁` is irreducible on `A²` relative to free quotients
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierC_Line =====
section

/-!
# S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)

On `A^2_K = Spec K[z₀, z₁]` with `G_q = auxR F N e q = R^q pr_!(L_ψ(T^N + z₀·T + z₁·T^e) ⊗ pr_T^* F)`
(S4-AuxSheaf) and the naive Fourier transform `NFT_q M = R^q pr_!(L_ψ(T·s) ⊗ pr_T^* M)` (S4-FourierA):

* `lineShiftIso` : `lineSh P l' M ≅ lineSh 0 l' (L_ψ(P) ⊗ M)` — a constant term of the kernel moves into the
  coefficient sheaf;
* `auxLineIso` : for every line `g : A¹_s ⟶ A^2` with `g^* z₀ = a₁ + s·b₁`, `g^* z₁ = a₂ + s·b₂`,
  `g^* G_1 ≅ R^1 pr_!(lineSh (T^N + a₁T + a₂T^e) (b₁T + b₂T^e) F)`;
* **`auxLine0Iso`** : on the line `b = 0` (`z₀ = s`, `z₁ = 0`, i.e. `line K 2 0 ![1, 0]`),
  `g^* G_1 ≅ NFT_1 (L_ψ(T^N) ⊗ F)` (Katz p.26).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.AuxSheaf RamanujanPetersson.FourierA
  RamanujanPetersson.EtPBC.C4

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Shift

end Shift

section Line

variable (g : A1 K ⟶ AnP K 2) [LocallyOfFiniteType (g ≫ AnP.toSpecK K 2)]
  (hg : g ≫ AnP.toSpecK K 2 = A1.toSpecK K)

include p hl hΛ in
/-- **T1 (Katz p.26)**: on the line `b = 0` (`z₀ = s`, `z₁ = 0`) the auxiliary sheaf `G_1` is the naive
Fourier transform of `L_ψ(T^N) ⊗ F`. -/
def auxLine0Iso (F : EtSh Λ (A1 K)) (N e : ℕ) :
    (pull (line K 2 0 ![1, 0]) Λ).obj (auxR Fq K Λ ψ F N e 1) ≅
      NFT Fq K Λ ψ 1 (twSh Fq K Λ ψ N F) := by
  have hft : LocallyOfFiniteType (line K 2 0 ![1, 0] ≫ AnP.toSpecK K 2) := by
    rw [line_toSpecK]
    infer_instance
  have h₁ : (line K 2 (0 : Fin 2 → K) ![1, 0]).appTop.hom (zc K 0) =
      γA K[X] (C (0 : K) + X * C (![(1 : K), 0] 0)) := line_zc K 0 ![1, 0] 0
  have h₂ : (line K 2 (0 : Fin 2 → K) ![1, 0]).appTop.hom (zc K 1) =
      γA K[X] (C (0 : K) + X * C (![(1 : K), 0] 1)) := line_zc K 0 ![1, 0] 1
  refine auxLineIso Fq K Λ ψ p l hl m hΛ (line K 2 0 ![1, 0]) (line_toSpecK 0 ![1, 0]) F N e
      0 (![(1 : K), 0] 0) 0 (![(1 : K), 0] 1) h₁ h₂ ≪≫
    (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).mapIso
      (lineShCongr Fq K Λ ψ (P' := γA K[X] (X ^ N)) (l'' := γA K[X] X) ?_ ?_ F ≪≫
        lineShiftIso Fq K Λ ψ _ _ F)
  · norm_num
  · norm_num

end Line

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Free =====
section

/-!
# S4-FourierC, part 30a: `NFTbar₁` on an exact sequence of lisse sheaves

* `exists_factor`, `map_exact_of_factor`: exactness of the image of `X₁ ⟶ X₂ ⟶ X₃` under a functor, from its factorization;
* **`tb_exact`**: `NFTbar₁` of an exact sequence `X₁ ⟶ X₂ ⟶ X₃` of lisse sheaves with `NFTbar₂ (ker) = 0` is exact.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial

section Abs

end Abs

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **`NFTbar₁` on an exact sequence of lisse sheaves.** -/
theorem tb_exact (S : ShortComplex (EtSh Λ (A1 K))) (hS : S.Exact) (h2 : IsLisse Λ S.X₂) (h3 : IsLisse Λ S.X₃)
    (hk : IsZero ((TB Fq K Λ ψ 2).obj (kernel S.f))) : (S.map (TB Fq K Λ ψ 1)).Exact := by
  have hgood := goodA1 K Λ p l hl m hΛ
  obtain ⟨Z, I, z, q, j, t, w, hq, ht, hA, ⟨w2, hB⟩, ⟨w3, hC⟩⟩ := exists_factor S hS
  have e1 : ((ShortComplex.mk z q w).map (TB Fq K Λ ψ 1)).Exact :=
    rshriek_exact (cQ K) (A1.toSpecK K) hgood (lBarF_shortExact Fq K Λ ψ hA) 1
  have e2 : Mono ((TB Fq K Λ ψ 1).map j) :=
    rshriek_mono (cQ K) (A1.toSpecK K) hgood (lBarF_shortExact Fq K Λ ψ hB) 0
      ((nftbar_isZero_zero Fq K Λ ψ p l hl m hΛ _ (isLisse_cokernel K K[X] h2 h3 S.g)).of_iso (tbIso Fq K Λ ψ 0 _))
  have e3 : Epi ((TB Fq K Λ ψ 1).map t) :=
    rshriek_epi (cQ K) (A1.toSpecK K) hgood (lBarF_shortExact Fq K Λ ψ hC) 1 hk
  exact map_exact_of_factor (TB Fq K Λ ψ 1) S z q j t w hq ht e1 e2 e3

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_FreeTb =====
section

/-!
# S4-FourierC, part 30b: the closed stalks of `NFTbar₁ M` are free when `NFTbar₂ M = 0`

`Λ` a finite chain ring (`𝔪 = (ϖ)`, `ϖ ^ n = 0`, `n` minimal), e.g. `O_λ / λ ^ n`.
* `tb_two_of_epi`: a quotient of `M` with `NFTbar₂ M = 0` has `NFTbar₂ = 0`;
* `smul_exact_iff`: exactness of `M —a→ M —b→ M` after a linear functor, on elements;
* `exact_smul`: on a sheaf with free closed stalks, `ker ϖ ^ (n - t) = im ϖ ^ t`;
* **`free_tb`**: for `M` lisse with free closed stalks and `NFTbar₂ M = 0`, the finite closed stalks of `NFTbar₁ M`
  are free.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial RamanujanPetersson.EtLin

section Lin

end Lin

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- `NFTbar₂` is right exact: a quotient of `M` with `NFTbar₂ M = 0` has `NFTbar₂ = 0`. -/
theorem tb_two_of_epi {M Q : EtSh Λ (A1 K)} (π : M ⟶ Q) [Epi π] (hM : IsZero ((TB Fq K Λ ψ 2).obj M)) :
    IsZero ((TB Fq K Λ ψ 2).obj Q) := by
  have hS : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)) inferInstance ‹_›
  have he : Epi ((TB Fq K Λ ψ 2).map π) :=
    rshriek_epi (cQ K) (A1.toSpecK K) (goodA1 K Λ p l hl m hΛ) (lBarF_shortExact Fq K Λ ψ hS) 2
      ((nftbar_isZero_three Fq K Λ ψ p l hl m hΛ (kernel π) 0).of_iso (tbIso Fq K Λ ψ 3 _))
  exact IsZero.of_epi ((TB Fq K Λ ψ 2).map π) hM

section Smul

variable {Λ} [IsLocalRing Λ] {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ} (hn : ϖ ^ n = 0)
  (hn' : ∀ m < n, ϖ ^ m ≠ 0)

include p hl hΛ hϖ hn hn' in
/-- **The closed stalks of `NFTbar₁ M` are free** when `NFTbar₂ M = 0` (`M` lisse with free closed stalks). -/
theorem free_tb {M : EtSh Λ (A1 K)} (hMl : IsLisse Λ M) (hM : C4.FreeClosedStalks Λ M)
    (h2 : IsZero ((TB Fq K Λ ψ 2).obj M)) (y : A1 K)
    (hfin : Module.Finite Λ (((geomPtAt y).stalkF Λ).obj ((TB Fq K Λ ψ 1).obj M))) :
    Module.Free Λ (((geomPtAt y).stalkF Λ).obj ((TB Fq K Λ ψ 1).obj M)) := by
  refine PerfectCx.free_of_torsion hϖ hn fun i hi z hz => ?_
  obtain ⟨w, hw⟩ := exact_smul K hϖ hn' hn hM (n - i) (by omega) i (by omega)
  obtain ⟨w', hw'⟩ := exact_smul K hϖ hn' hn hM i (by omega) (n - i) (by omega)
  have hk : IsZero ((TB Fq K Λ ψ 2).obj (kernel (ϖ ^ (n - i) • 𝟙 M))) := by
    have he : Epi (kernel.lift (ϖ ^ (n - i) • 𝟙 M) (ϖ ^ i • 𝟙 M) w') := hw'.epi_kernelLift
    exact tb_two_of_epi Fq K Λ ψ p l hl m hΛ (kernel.lift (ϖ ^ (n - i) • 𝟙 M) (ϖ ^ i • 𝟙 M) w') h2
  have hE := tb_exact Fq K Λ ψ p l hl m hΛ _ hw hMl hMl hk
  have hst := (exact_iff_stalk Λ _).1 hE y
  obtain ⟨u, hu⟩ := (smul_exact_iff (TB Fq K Λ ψ 1 ⋙ (geomPtAt y).stalkF Λ) M _ _ w).1 hst z hz
  exact ⟨_, hu.trans (smul_split ϖ hi u)⟩

end Smul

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
/-- `NFTbar₂ Q = 0` if `NFTbar₂ M = 0`. -/
theorem nftbar_two_quot (h2 : IsZero ((TB Fq K Λ ψ 2).obj S.X₂)) : IsZero ((TB Fq K Λ ψ 2).obj S.X₃) := by
  have he : Epi S.g := hS.epi_g
  exact tb_two_of_epi Fq K Λ ψ p l hl m hΛ S.g h2

end Surj

section Main

end Main

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Inp =====
section

/-!
# S4-FourierC, part 2: the Fourier input `L_ψ(T^N) ⊗ F` and the lisseness of its transform (K11, step 2)

Everything here is read off the auxiliary sheaf `G_1 = auxR F N e 1` on `A^2` through `auxLine0Iso` (T1): the
Fourier transform of the Katz input needs no separate Grothendieck-Ogg-Shafarevich count.

* `isLisse_twSh` : `L_ψ(T^N) ⊗ F` is lisse;
* **`isLisse_nftTw`** : `NFT_1(L_ψ(T^N) ⊗ F)` is lisse (K11 step 2), from `AuxSheaf.auxR_isLisse`;
* **`nftTw_stalk_basis`** : its stalk at every `K`-rational geometric point of `A¹` is free of rank `r`
  (`AuxSheaf.auxR_stalk_basis`, the fibrewise count `K4C`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.AuxSheaf RamanujanPetersson.FourierA

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ' : ((l ^ m : ℕ) : Λ) = 0)

include p hl hΛ' in
/-- **K11, step 2**: the naive Fourier transform of `L_ψ(T^N) ⊗ F` is lisse on `A¹`, because the auxiliary
sheaf `G_1` is lisse on `A^2` (S4-AuxSheaf LISSE-SURF) and restricts to it along `b = 0` (T1). -/
theorem isLisse_nftTw (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e r : ℕ) (hK : K4C Fq K Λ ψ F N e r) :
    IsLisse Λ (NFT Fq K Λ ψ 1 (twSh Fq K Λ ψ N F)) :=
  IsLisse.of_iso
    (auxLine0Iso Fq K Λ ψ p l hl m (fun x => by
      simpa [nsmul_eq_mul] using congrArg (fun y : Λ => y * x) hΛ') F N e)
    (IsLisse.pull (f := ln0 K) (auxR_isLisse Fq K Λ ψ p l hl m hΛ' F hFl hF N e r hK))

include p hl hΛ' in
/-- **The stalks of `NFT_1(L_ψ(T^N) ⊗ F)`** at `K`-rational geometric points are free of rank `r`
(the fibrewise count `K4C` through the auxiliary sheaf). -/
theorem nftTw_stalk_basis (F : EtSh Λ (A1 K)) (N e r : ℕ) (hK : K4C Fq K Λ ψ F N e r)
    (s : GeomPt (A1 K)) [IsIso (s.pt ≫ A1.toSpecK K)] :
    Nonempty (Module.Basis (Fin r) Λ
      ((s.stalkF Λ).obj (NFT Fq K Λ ψ 1 (twSh Fq K Λ ψ N F)))) := by
  have hΛ : ∀ x : Λ, (l ^ m) • x = 0 := fun x => by
    simpa [nsmul_eq_mul] using congrArg (fun y : Λ => y * x) hΛ'
  have hiso : IsIso ((s.map (ln0 K)).pt ≫ AnP.toSpecK K 2) := by
    have h : (s.map (ln0 K)).pt ≫ AnP.toSpecK K 2 = s.pt ≫ A1.toSpecK K := by
      show (s.pt ≫ ln0 K) ≫ AnP.toSpecK K 2 = s.pt ≫ A1.toSpecK K
      rw [Category.assoc, ln0_toSpecK]
    rw [h]
    assumption
  obtain ⟨B⟩ := auxR_stalk_basis Fq K Λ ψ p l hl m hΛ' F N e r hK (s.map (ln0 K))
  exact ⟨B.map (((pullStalkIso (ln0 K) Λ s).app (auxR Fq K Λ ψ F N e 1)).toLinearEquiv.symm ≪≫ₗ
    ((s.stalkF Λ).mapIso (auxLine0Iso Fq K Λ ψ p l hl m hΛ F N e)).toLinearEquiv)⟩

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_IrrFA =====
section

/-!
# S4-FourierC, part 33 (K11 over `O_λ / λ ^ n`): `G₁` is irreducible on `A²` relative to free quotients

Katz pp. 26-27 for a finite chain ring `Λ` (e.g. `O_λ / λ ^ n`), `F` lisse on `A¹` with free closed stalks, all
`∞`-breaks `< N`, `1 < N`, `p ∤ N`:
* **`isIrrFree_nftTw`**: if `L_ψ(T^N) ⊗ F` is irreducible relative to free quotients, so is `NFT₁(L_ψ(T^N) ⊗ F)`,
  the restriction of `G₁` to the line `b = 0`;
* **`isIrrFree_auxR`**: so is `G₁ = R¹ pr_!(L_ψ(T^N + aT + bT^e) ⊗ F)` on `A²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.FourierB RamanujanPetersson.AuxSheaf RamanujanPetersson.EtFinite

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ' : ((l ^ m : ℕ) : Λ) = 0)

include p hl hΛ' in
/-- The closed stalks of `NFT₁(L_ψ(T^N) ⊗ F)` are free. -/
theorem freeClosed_nftTw (F : EtSh Λ (A1 K)) (N e r : ℕ) (hK : K4C Fq K Λ ψ F N e r) :
    C4.FreeClosedStalks Λ (NFT Fq K Λ ψ 1 (twSh Fq K Λ ψ N F)) := fun y hy => by
  have := isIso_geomPtAt (A1.toSpecK K) y hy
  obtain ⟨B⟩ := nftTw_stalk_basis Fq K Λ ψ p l hl m hΛ' F N e r hK (geomPtAt y)
  exact ⟨Module.Free.of_basis B, Module.Finite.of_basis B⟩

end RamanujanPetersson.FourierC

end

end


