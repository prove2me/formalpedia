-- Prove2me | Definitions.hex_01.hex_ac.Def_RPLib_FX_FourC_008
-- name    : RPLib_FX_FourC_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T15:37:50.207605+00:00
-- url     : https://prove2.me/theorems/01ac8e79-f3b1-5901-bb1b-635995e8b7a2
-- title:
--   Irreducibility of Katz's auxiliary sheaf, library file 008
-- statement:
--   File 008 of the library for the irreducibility of Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierC_NftF`: S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks
--   * `S4.Def_RP_FourierC_NftFs`: S4-FourierC, part 31b: `NFTbar` on a short exact sequence of lisse sheaves with free stalks, the kernel
--   * `S4.Def_RP_FourierC_Brk`: S4-FourierC, part 4: the Katz input is of Class (1) (`UpperNoFix K (L_ψ(T^N) ⊗ F) 1`)
--   * `S4.Def_RP_FourierC_IrrF`: S4-FourierC, part 32 (T2, T3 over `O_λ / λ ^ n`): irreducibility relative to free quotients
--   * `S4.Def_RP_FourierC_IrrFA`: S4-FourierC, part 33 (K11 over `O_λ / λ ^ n`): `G₁` is irreducible on `A²` relative to free quotients
--   * `S4.Def_RP_FourierC_IrrE`: S4-FourierC, part 37 (K11 over `E_λ`): `G₁` is geometrically irreducible
--
--   **Formalization note.** One file of a library formalizing the geometric irreducibility of Katz's auxiliary sheaf $G_1 = R^1\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$ on $\mathbb A^2_K$, where $K$ is an algebraic closure of a finite field of characteristic $p$ and the coefficients are finite local rings of residue characteristic $\ell \ne p$ (étale sheaves of $\Lambda$-modules `EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), or a discrete valuation ring $\mathcal O$ with fraction field $E$, through lattices with compatible reductions (`KatzLevel`). The results are that $G_1$ is irreducible over $E$ if $\mathcal L_\psi(T^N) \otimes \mathcal F$ is (`irrOver_auxR`, through the naive Fourier transform and Fourier inversion, `isIrrFree_nft`), and that its determinant has finite order on $\pi_1(\mathbb A^2_K)$ (`det_auxR_lat_pow_eq_one`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, naive Fourier transform and cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`, `RPLib_FX_EtCupB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001)

import Mathlib
import Definitions.hex_31.hex_19.Def_RPLib_FX_FourC_006
import Definitions.hex_d3.hex_50.Def_RPLib_FX_FourC_007

/-!
# Irreducibility of Katz's auxiliary sheaf, library file 008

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

* `S4.Def_RP_FourierC_NftF`: S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks
* `S4.Def_RP_FourierC_NftFs`: S4-FourierC, part 31b: `NFTbar` on a short exact sequence of lisse sheaves with free stalks, the kernel
* `S4.Def_RP_FourierC_Brk`: S4-FourierC, part 4: the Katz input is of Class (1) (`UpperNoFix K (L_ψ(T^N) ⊗ F) 1`)
* `S4.Def_RP_FourierC_IrrF`: S4-FourierC, part 32 (T2, T3 over `O_λ / λ ^ n`): irreducibility relative to free quotients
* `S4.Def_RP_FourierC_IrrFA`: S4-FourierC, part 33 (K11 over `O_λ / λ ^ n`): `G₁` is irreducible on `A²` relative to free quotients
* `S4.Def_RP_FourierC_IrrE`: S4-FourierC, part 37 (K11 over `E_λ`): `G₁` is geometrically irreducible
-/

set_option autoImplicit false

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

end Surj

section Main

variable {Λ} [IsLocalRing Λ] {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ} (hn : ϖ ^ n = 0)
  (hn' : ∀ m < n, ϖ ^ m ≠ 0)
  {S : ShortComplex (EtSh Λ (A1 K))} (hS : S.ShortExact)
  (hψ : ∃ a, IsUnit (ψ a - 1)) (h1 : IsLisse Λ S.X₁) (h3 : IsLisse Λ S.X₃)
  (hf2 : C4.FreeClosedStalks Λ S.X₂) (hf3 : C4.FreeClosedStalks Λ S.X₃) (h30 : ¬ IsZero S.X₃)
  (hM1 : IsLisse Λ ((TB Fq K Λ ψ 1).obj S.X₂)) (hM2 : IsZero ((TB Fq K Λ ψ 2).obj S.X₂))

include p hl hΛ hS hψ h1 h3 hf3 h30 hM1 hϖ hn hn' hM2 in
/-- `NFTbar₁ Q` has free closed stalks. -/
theorem freeClosed_tb_quot : C4.FreeClosedStalks Λ ((TB Fq K Λ ψ 1).obj S.X₃) := fun y hy => by
  have h5 : Module.Finite Λ (((geomPtAt y).stalkF Λ).obj ((TB Fq K Λ ψ 1).obj S.X₂)) :=
    hM1.finite_stalkF (geomPtAt y)
  have hfin : Module.Finite Λ (((geomPtAt y).stalkF Λ).obj ((TB Fq K Λ ψ 1).obj S.X₃)) :=
    Module.Finite.of_surjective (((geomPtAt y).stalkF Λ).map ((TB Fq K Λ ψ 1).map S.g)).hom
      (stalk_surjective_of_gen K _ hM1 (hcZero_tbF Fq K Λ ψ p l hl m hΛ S.X₃ h3 hf3 h30)
        (genSurj_tbF Fq K Λ ψ p l hl m hΛ hS hψ h1) y hy)
  exact ⟨free_tb Fq K ψ p l hl m hΛ hϖ hn hn' h3 hf3 (nftbar_two_quot Fq K Λ ψ p l hl m hΛ hS hM2) y hfin, hfin⟩

include p hl hΛ hS hψ h1 h3 hf3 h30 hM1 hϖ hn hn' hM2 in
/-- `NFTbar₁ Q` is lisse. -/
theorem isLisse_tb_quotF : IsLisse Λ ((TB Fq K Λ ψ 1).obj S.X₃) :=
  isLisse_of_gen K _ hM1 (hcZero_tbF Fq K Λ ψ p l hl m hΛ S.X₃ h3 hf3 h30)
    (genSurj_tbF Fq K Λ ψ p l hl m hΛ hS hψ h1) fun y hy =>
      (freeClosed_tb_quot Fq K ψ p l hl m hΛ hϖ hn hn' hS hψ h1 h3 hf3 h30 hM1 hM2 y hy).1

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

include p hl hΛ hS hψ h1 h3 hf2 hf3 h30 hM1 hϖ hn hn' hM2 in
/-- `NFTbar₁ H` is lisse. -/
theorem isLisse_tb_subF (h2 : IsLisse Λ S.X₂) (h10 : ¬ IsZero S.X₁) : IsLisse Λ ((TB Fq K Λ ψ 1).obj S.X₁) := by
  have hE := tb_shortExactF Fq K ψ p l hl m hΛ hS hψ h1 h3 hf3 h30 hM1
  have hQ := isLisse_tb_quotF Fq K ψ p l hl m hΛ hϖ hn hn' hS hψ h1 h3 hf3 h30 hM1 hM2
  have hf1 : C4.FreeClosedStalks Λ S.X₁ := freeClosed_of_ses hS hf2 hf3
  have hfM : C4.FreeClosedStalks Λ ((TB Fq K Λ ψ 1).obj S.X₂) := fun y hy =>
    have hfin := hM1.finite_stalkF (geomPtAt y)
    ⟨free_tb Fq K ψ p l hl m hΛ hϖ hn hn' h2 hf2 hM2 y hfin, hfin⟩
  have hfH : C4.FreeClosedStalks Λ ((TB Fq K Λ ψ 1).obj S.X₁) := freeClosed_of_ses hE hfM
    (freeClosed_tb_quot Fq K ψ p l hl m hΛ hϖ hn hn' hS hψ h1 h3 hf3 h30 hM1 hM2)
  refine isLisse_of_hc (chartA1 K) (A1.cpt K) _ (hcZero_tbF Fq K Λ ψ p l hl m hΛ S.X₁ h1 hf1 h10)
    (Nat.card (stalk Λ ((TB Fq K Λ ψ 1).obj S.X₂) (GenBr.genPt K[X])) /
      Nat.card (stalk Λ ((TB Fq K Λ ψ 1).obj S.X₃) (GenBr.genPt K[X])))
    (fun y hy => hfH y hy) fun y hy => ?_
  have h5 : Finite (((geomPtAt y).stalkF Λ).obj ((TB Fq K Λ ψ 1).obj S.X₃)) := EtCupA.finite_stalk hQ (geomPtAt y)
  have hc : Nat.card (((geomPtAt y).stalkF Λ).obj ((TB Fq K Λ ψ 1).obj S.X₂)) =
      Nat.card (((geomPtAt y).stalkF Λ).obj ((TB Fq K Λ ψ 1).obj S.X₁)) *
        Nat.card (((geomPtAt y).stalkF Λ).obj ((TB Fq K Λ ψ 1).obj S.X₃)) :=
    card_of_shortExact (hE.map_of_exact ((geomPtAt y).stalkF Λ))
  have h2 := Nat.card_congr (Equiv.ofBijective _ (spMap_bijective K K[X] y hy (hM1.lisseAt y)))
  have h4 := Nat.card_congr (Equiv.ofBijective _ (spMap_bijective K K[X] y hy (hQ.lisseAt y)))
  rw [← h2, ← h4]
  exact (Nat.div_eq_of_eq_mul_left Nat.card_pos hc).symm

end Main

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Brk =====
section

/-!
# S4-FourierC, part 4: the Katz input is of Class (1) (`UpperNoFix K (L_ψ(T^N) ⊗ F) 1`)

The break hypothesis `hGb` of part 3 (`nftInvTw`, `nftTw_isZero`, `nftInvTw_isZero`) is discharged from a
hypothesis on `F` alone: all `∞`-breaks of `F` are `< N` (S4-EtH2-W `UpperTriv K F N`), `1 < N`, `p ∤ N`.
Indeed every `∞`-break of `L_ψ(T^N) ⊗ F` is then `N > 1`.

* `tensOneLeft`, `tensOneLeft_galRep`: the left-hand analogue of `AuxSheaf.tensOneEquiv` (a rank-one `L` in
  `L ⊗ F` turns the Galois action into `χ(σ) • σ`);
* `noFix_tens_left`: no nonzero `S`-fixed vector in `(L ⊗ F)_η̄` when `S` acts trivially on `F_η̄` and some
  `σ ∈ S` acts on `L_η̄` by a `χ σ` with `χ σ - 1` a unit;
* `rst_upper_le` (Herbrand, `Tw.map_upper12`): membership in `I(Q_L₂)^v` at a level `L₂ ≥ L₁` descends to
  membership in `I(Q_L₁)^v`;
* **`upperNoFix_twSh`**: `UpperTriv K F N`, `1 < N`, `p ∤ N`, `F` lisse ⟹ `UpperNoFix K (L_ψ(T^N) ⊗ F) 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtLpsi RamanujanPetersson.ArtinSchreier

section TensL

end TensL

section Herb

end Herb

section Brk

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

set_option maxHeartbeats 1600000 in
/-- **The Katz input is of Class (1)**: if all `∞`-breaks of the lisse `F` are `< N` (`UpperTriv K F N`) with
`1 < N` and `p ∤ N`, then every `∞`-break of `L_ψ(T^N) ⊗ F` is `N > 1`, i.e. `UpperNoFix K (twSh N F) 1`.
This discharges the `hGb` hypothesis of `nftInvTw` / `nftTw_isZero` / `nftInvTw_isZero`. -/
theorem upperNoFix_twSh (N : ℕ) (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F) (hN : 1 < N)
    (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1))
    (hFb : EtH2W.UpperTriv K F (N : ℚ)) :
    EtH2W.UpperNoFix K (twSh Fq K Λ ψ N F) 1 := by
  obtain ⟨a, ha⟩ := hψ
  have hEq : twSh Fq K Λ ψ N F =
      (pull (cls Fq (A1 K) (ιA Fq K[X]) (γA K[X] ((X : K[X]) ^ N))) Λ).obj (Lu Fq Λ ψ) ⊗ F := by
    show Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] ((X : K[X]) ^ N)) ⊗ F = _
    rw [EtH2W.lpsi_eq_pullA1]
  intro Q hQ hQt
  haveI := hQ
  obtain ⟨Lfac, hLfac⟩ :=
    EtH2W.exists_fgal_galRep K (twSh Fq K Λ ψ N F) ((isLisse_Lpsi Fq Λ ψ _ _ _).tens hFl)
  obtain ⟨Lut, hLut⟩ := hFb Q hQ hQt
  letI : Fintype ((AbsWild.QL Q Lfac).inertia (Lfac ≃ₐ[κ0 K[X]] Lfac)) := Fintype.ofFinite _
  letI : Fintype ((AbsWild.QL Q Lut).inertia (Lut ≃ₐ[κ0 K[X]] Lut)) := Fintype.ofFinite _
  refine ⟨Lfac, hLfac, (N : ℚ), by exact_mod_cast hN, fun m hm => ?_⟩
  letI : Fintype ((AbsWild.QL Q (Lfac ⊔ Lut)).inertia
      ((Lfac ⊔ Lut : FiniteGaloisIntermediateField (κ0 K[X]) (GenPt.genS K[X]).Ω) ≃ₐ[κ0 K[X]]
        (Lfac ⊔ Lut : FiniteGaloisIntermediateField (κ0 K[X]) (GenPt.genS K[X]).Ω))) :=
    Fintype.ofFinite _
  obtain ⟨π, hπ, hπa, hπup⟩ := EtH2W.exists_pwT_asVal_upper Fq K ((X : K[X]) ^ N)
    (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; exact hpN) Q hQt a (Lfac ⊔ Lut)
  rw [natDegree_X_pow] at hπup
  have hF1 : galRep Λ F (GenBr.genPt K[X]) (EtH2W.thInf K π) = 1 :=
    hLut π (rst_upper_le K hQt le_sup_right (N : ℚ) hπup)
  have hm1 : galRep Λ (twSh Fq K Λ ψ N F) (GenBr.genPt K[X]) (EtH2W.thInf K π) m = m :=
    hm π (rst_upper_le K hQt le_sup_left (N : ℚ) hπup)
  have hNF : EtH2W.NoFix (twSh Fq K Λ ψ N F) (GenBr.genPt K[X]) {EtH2W.thInf K π} := by
    rw [hEq]
    refine noFix_tens_left
      ((pull (cls Fq (A1 K) (ιA Fq K[X]) (γA K[X] ((X : K[X]) ^ N))) Λ).obj (Lu Fq Λ ψ)) F
      (GenBr.genPt K[X]) {EtH2W.thInf K π} (EtH2W.bridgeA1 Fq ψ K ((X : K[X]) ^ N))
      (fun σ => lpsiChar Fq K[X] (FractionRing K[X]) ψ ((X : K[X]) ^ N)
        (GenBr.genToPi1 K[X] (FractionRing K[X]) σ))
      (EtH2W.bridgeA1_aut Fq ψ K ((X : K[X]) ^ N)) ?_ ⟨EtH2W.thInf K π, rfl, ?_⟩
    · rintro σ rfl w
      rw [hF1]
      rfl
    · rw [lpsiChar_apply, hπa]
      exact ha
  exact hNF m (by rintro σ rfl; exact hm1)

end Brk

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

variable [IsLocalRing Λ] {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ} (hn : ϖ ^ n = 0)
  (hn' : ∀ m < n, ϖ ^ m ≠ 0)

include p hl hϖ hn hn' in
/-- **Inverse-transform criterion**: `M` lisse with free closed stalks, `NFTbar₁ M` irreducible relative to free
quotients, `NFTbar₂ M = 0`. -/
theorem isIrrFree_of_tb (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (M : EtSh Λ (A1 K))
    (hM : IsLisse Λ M) (hMf : C4.FreeClosedStalks Λ M)
    (h1 : IsIrrFree Λ ((TB Fq K Λ ψ 1).obj M)) (h2 : IsZero ((TB Fq K Λ ψ 2).obj M)) : IsIrrFree Λ M := by
  refine ⟨hM, fun h0 => h1.2.1 (Functor.map_isZero _ h0), fun H i hi hH hQ hQf => ?_⟩
  have := hi
  by_cases hH0 : IsZero H
  · exact Or.inl hH0
  by_cases hQ0 : IsZero (cokernel i)
  · have : Epi i := Preadditive.epi_of_isZero_cokernel i hQ0
    exact Or.inr (isIso_of_mono_of_epi i)
  let S : ShortComplex (EtSh Λ (A1 K)) := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)) hi inferInstance
  have hHf : C4.FreeClosedStalks Λ H := freeClosed_of_ses hS hMf hQf
  have hE := tb_shortExactF Fq K ψ p l hl m hΛ hS hψ hH hQ hQf hQ0 h1.1
  have hsub := isLisse_tb_subF Fq K ψ p l hl m hΛ hϖ hn hn' hS hψ hH hQ hMf hQf hQ0 h1.1 h2 hM hH0
  have hquot := isLisse_tb_quotF Fq K ψ p l hl m hΛ hϖ hn hn' hS hψ hH hQ hQf hQ0 h1.1 h2
  have hqf := freeClosed_tb_quot Fq K ψ p l hl m hΛ hϖ hn hn' hS hψ hH hQ hQf hQ0 h1.1 h2
  have hH2 := nftbar_two_subF Fq K ψ p l hl m hΛ hS hψ hH hQ hQf hQ0 h1.1 h2
  have hmono := hE.mono_f
  have hepi := hE.epi_g
  have eQ : cokernel (S.map (TB Fq K Λ ψ 1)).f ≅ (TB Fq K Λ ψ 1).obj (cokernel i) :=
    (cokernelIsCokernel _).coconePointUniqueUpToIso hE.gIsCokernel
  rcases h1.2.2 _ (S.map (TB Fq K Λ ψ 1)).f hmono hsub (hquot.of_iso eQ.symm)
    (EtCupA.freeClosedStalks_of_iso eQ.symm hqf) with h | h
  · exact Or.inl (isZero_of_tbF Fq K ψ p l hl m hΛ hψ H hH hHf h hH2)
  · exfalso
    have hiso : IsIso (S.map (TB Fq K Λ ψ 1)).f := h
    have hepif : Epi (S.map (TB Fq K Λ ψ 1)).f := IsIso.epi_of_iso _
    have hQ1 : IsZero ((TB Fq K Λ ψ 1).obj (cokernel i)) :=
      (isZero_cokernel_of_epi (S.map (TB Fq K Λ ψ 1)).f).of_iso eQ.symm
    have hQ2 : IsZero ((TB Fq K Λ ψ 2).obj S.X₃) := nftbar_two_quot Fq K Λ ψ p l hl m hΛ (S := S) hS h2
    exact hQ0 (isZero_of_tbF Fq K ψ p l hl m hΛ hψ (cokernel i) hQ hQf hQ1 hQ2)

include p hl hϖ hn hn' in
/-- **T2 over `O_λ / λ ^ n`**: `NFT₁ G` is irreducible relative to free quotients if `G` is (`∞`-breaks of `G` `> 1`,
`NFT₁ G` lisse, free closed stalks on both sides). -/
theorem isIrrFree_nft (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (G : EtSh Λ (A1 K))
    (hG : IsIrrFree Λ G) (hGf : C4.FreeClosedStalks Λ G)
    (hGb : EtH2W.UpperNoFix K G 1) (hMl : IsLisse Λ (NFT Fq K Λ ψ 1 G))
    (hMf : C4.FreeClosedStalks Λ (NFT Fq K Λ ψ 1 G)) : IsIrrFree Λ (NFT Fq K Λ ψ 1 G) :=
  isIrrFree_of_tb Fq K ψ p l hl m hϖ hn hn' hΛ hψ _ hMl hMf
    (hG.of_iso (tbIso Fq K Λ ψ 1 _ ≪≫ nftInvIsoGeom Fq K Λ ψ p l hl m hΛ hψ G hG.1 hGb hGf).symm)
    ((nftInv_isZero Fq K Λ ψ p l hl m hΛ hψ G hG.1 hGb hGf 2 (by decide)).of_iso (tbIso Fq K Λ ψ 2 _))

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

variable [IsLocalRing Λ] {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ} (hn : ϖ ^ n = 0)
  (hn' : ∀ m < n, ϖ ^ m ≠ 0)

include p hl hΛ' hϖ hn hn' in
/-- **K11 on the line `b = 0` over `O_λ / λ ^ n`.** -/
theorem isIrrFree_nftTw (hψ : ∃ a, IsUnit (ψ a - 1)) (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e r : ℕ) (hK : K4C Fq K Λ ψ F N e r) (hN : 1 < N) (hpN : ¬ ringChar Fq ∣ N)
    (hFb : EtH2W.UpperTriv K F (N : ℚ)) (hirr : IsIrrFree Λ (twSh Fq K Λ ψ N F)) :
    IsIrrFree Λ (NFT Fq K Λ ψ 1 (twSh Fq K Λ ψ N F)) :=
  have hFf : C4.FreeClosedStalks Λ F := fun x hx => by
    obtain ⟨r, ⟨B⟩⟩ := hF x hx
    exact ⟨Module.Free.of_basis B, Module.Finite.of_basis B⟩
  isIrrFree_nft Fq K ψ p l hl m hϖ hn hn'
    (fun x => by simpa [nsmul_eq_mul] using congrArg (fun y : Λ => y * x) hΛ') hψ _ hirr
    (freeClosed_twSh Fq K Λ ψ N F hFf)
    (upperNoFix_twSh Fq K Λ ψ N F hFl hN hpN hψ hFb)
    (isLisse_nftTw Fq K Λ ψ p l hl m hΛ' F hFl hF N e r hK)
    (freeClosed_nftTw Fq K ψ p l hl m hΛ' F N e r hK)

include p hl hΛ' hϖ hn hn' in
/-- **K11 over `O_λ / λ ^ n` (Katz pp. 26-27): `G₁` on `A²` is irreducible relative to free quotients.** -/
theorem isIrrFree_auxR (hψ : ∃ a, IsUnit (ψ a - 1)) (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e r : ℕ) (hK : K4C Fq K Λ ψ F N e r) (hN : 1 < N) (hpN : ¬ ringChar Fq ∣ N)
    (hFb : EtH2W.UpperTriv K F (N : ℚ)) (hirr : IsIrrFree Λ (twSh Fq K Λ ψ N F)) :
    IsIrrFree Λ (auxR Fq K Λ ψ F N e 1) := by
  have hΛ := fun x : Λ => Lisse2D.smul_eq_zero_of_cast (l := l) (m := m) hΛ' x
  have hft : LocallyOfFiniteType (ln0 K ≫ AnP.toSpecK K 2) := by
    rw [ln0_toSpecK]
    infer_instance
  exact isIrrFree_of_pull (ln0 K)
    (fun H hH hz => isZero_of_isZero_pull_line K 2 (0 : Fin 2 → K) ![1, 0] (i₀ := 0) (by norm_num) H hH hz)
    (fun H hH => EtCupA.freeClosedStalks_pull (AnP.toSpecK K 2) (ln0 K) hH) _
    (auxR_isLisse Fq K Λ ψ p l hl m hΛ' F hFl hF N e r hK)
    ((isIrrFree_nftTw Fq K ψ p l hl m hΛ' hϖ hn hn' hψ F hFl hF N e r hK hN hpN hFb hirr).of_iso
      (auxLine0Iso Fq K Λ ψ p l hl m hΛ F N e).symm)

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_IrrE =====
section

/-!
# S4-FourierC, part 37 (K11 over `E_λ`): `G₁` is geometrically irreducible

`O` a complete discrete valuation ring with uniformizer `ϖ` (e.g. `O_λ`), `TF`, `TG` finite free `O`-modules with actions
of `π₁(A¹_K)` and `π₁(A²_K)` (`K` an algebraic closure of `F_q`).  `KatzLevel n` is the level-`n` datum: a finite local
ring `Λ = O / ϖ ^ n`, a character `ψ : F_q → Λˣ`, a lisse `F` on `A¹_K` with the hypotheses of Katz's construction
(free stalks, `∞`-breaks `< N`, the count `K4C`), and equivariant reductions `TF → (L_ψ(T^N) ⊗ F)_η̄`, `TG → (G₁)_η̄`.
* `twSh_not_isZero`;
* `KatzLevel.isIrrFreeRep`: irreducibility relative to free quotients passes from `L_ψ(T^N) ⊗ F` to `G₁` at level `n`;
* **`isIrrLat_auxR`** (Katz pp. 26-27): if `TF` is irreducible over `E_λ = Frac O`, so is `TG`;
* **`irrOver_auxR`**: the same for the representations `TF ⊗ E` and `TG ⊗ E`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.AuxSheaf

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K]

variable (l : ℕ) (N e r : ℕ) {O : Type*} [CommRing O] (ϖ : O)
  {TF : Type*} [AddCommGroup TF] [Module O TF] {TG : Type*} [AddCommGroup TG] [Module O TG]

variable {Fq K l N e r ϖ} {ρF : Representation O (P1K K) TF}
  {ρG : Representation O (P2K K) TG}

variable (p : ℕ) [ExpChar K p] [PerfectRing K p] [Fact l.Prime] (hl : (l : K) ≠ 0) (hN : 1 < N) (hpN : ¬ ringChar Fq ∣ N)

include p hl hN hpN in
/-- **K11 at level `n` on the generic stalks.** -/
theorem KatzLevel.isIrrFreeRep {n : ℕ} (L : KatzLevel Fq K l N e r ϖ ρF ρG n)
    (h : IsIrrFreeRep (EssSurj.fibRep K[X] (FractionRing K[X]) (twSh Fq K L.Λ L.ψ N L.F) (isLisse_twSh Fq K L.Λ L.ψ N L.F L.lisse))) :
    IsIrrFreeRep (EssSurj.fibRep (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (auxR Fq K L.Λ L.ψ L.F N e 1) L.lisG) :=
  isIrrFreeRep_of_isIrrFree K (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) L.lisG
    (isIrrFree_auxR Fq K L.ψ p l hl L.m L.lpow L.max L.pow L.min L.hψ L.F L.lisse L.basis N e r L.count hN hpN L.brk
      (isIrrFree_of_isIrrFreeRep K K[X] (FractionRing K[X]) (isLisse_twSh Fq K L.Λ L.ψ N L.F L.lisse)
        (twSh_not_isZero Fq K L.ψ N L.F L.basis) h))

include p hl hN hpN in
/-- **K11 over `E_λ` (Katz pp. 26-27), lattice form**: if the lattice `TF` of `L_ψ(T^N) ⊗ F` has no nonzero proper stable
saturated submodule, neither has the lattice `TG` of `G₁`. -/
theorem isIrrLat_auxR [IsLocalRing O] (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) [IsPrecomplete (Ideal.span {ϖ}) TF]
    [Module.Finite O TG] [IsHausdorff (Ideal.span {ϖ}) TG]
    (L : ∀ n, 1 ≤ n → KatzLevel Fq K l N e r ϖ ρF ρG n) (h : IsIrrLat ϖ ρF) : IsIrrLat ϖ ρG := by
  obtain ⟨n, hn, hlev⟩ := exists_level (ϖ := ϖ) (ρ := ρF) (fun n => by
    let M := L (n + 1) (by omega)
    have h1 : Finite (stalk M.Λ (twSh Fq K M.Λ M.ψ N M.F) (GenBr.genPt K[X])) :=
      EtCupA.finite_stalk (isLisse_twSh Fq K M.Λ M.ψ N M.F M.lisse) (geomPtAt _)
    exact finite_quot_of_isRed M.redF) h
  let M := L n hn
  have : RingHomSurjective M.φ := ⟨M.surj⟩
  have h1 : Module.Finite M.Λ (stalk M.Λ (twSh Fq K M.Λ M.ψ N M.F) (GenBr.genPt K[X])) :=
    (isLisse_twSh Fq K M.Λ M.ψ N M.F M.lisse).finite_stalkF (geomPtAt _)
  exact isIrrLat_of_isIrrFreeRep hϖ M.max M.pow hn M.redG
    (M.isIrrFreeRep p hl hN hpN (isIrrFreeRep_of_level M.max M.min M.redF hlev))

include p hl hN hpN in
/-- **K11 over `E_λ` (Katz pp. 26-27)**: if `(L_ψ(T^N) ⊗ F) ⊗ E` is an irreducible representation of `π₁(A¹_K)`, then
`G₁ ⊗ E` is an irreducible representation of `π₁(A²_K)` (`E` the fraction field of `O`). -/
theorem irrOver_auxR [IsDomain O] [IsDiscreteValuationRing O] (hϖ : Irreducible ϖ) [Module.Free O TF] [Module.Free O TG]
    [Module.Finite O TG] [IsPrecomplete (Ideal.span {ϖ}) TF] [IsHausdorff (Ideal.span {ϖ}) TG]
    (E : Type*) [Field E] [Algebra O E] [IsFractionRing O E]
    (L : ∀ n, 1 ≤ n → KatzLevel Fq K l N e r ϖ ρF ρG n) (h : IrrOver E ρF) : IrrOver E ρG :=
  (isIrrLat_iff_irrOver E hϖ ρG).1 (isIrrLat_auxR p hl hN hpN
    ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit) L ((isIrrLat_iff_irrOver E hϖ ρF).2 h))

end RamanujanPetersson.FourierC

end

end


