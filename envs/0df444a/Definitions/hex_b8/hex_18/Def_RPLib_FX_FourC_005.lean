-- Prove2me | Definitions.hex_b8.hex_18.Def_RPLib_FX_FourC_005
-- name    : RPLib_FX_FourC_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T14:38:55.360568+00:00
-- url     : https://prove2.me/theorems/b8182aeb-daea-5de8-a11a-294c4496213a
-- title:
--   Irreducibility of Katz's auxiliary sheaf, library file 005
-- statement:
--   File 005 of the library for the irreducibility of Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierB_Sect`: S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)
--   * `S4.Def_RP_FourierA_NftStk`: S4-FourierA, part N2: stalks and base change of the naive Fourier transform
--   * `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--   * `S4.Def_RP_FourierB_Inv`: S4-FourierB, part 8: Fourier involutivity (Laumon 1.2.2.1; K11 part 2)
--   * `S4.Def_RP_FourierC_Brk`: S4-FourierC, part 4: the Katz input is of Class (1) (`UpperNoFix K (L_ψ(T^N) ⊗ F) 1`)
--
--   **Formalization note.** One file of a library formalizing the geometric irreducibility of Katz's auxiliary sheaf $G_1 = R^1\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$ on $\mathbb A^2_K$, where $K$ is an algebraic closure of a finite field of characteristic $p$ and the coefficients are finite local rings of residue characteristic $\ell \ne p$ (étale sheaves of $\Lambda$-modules `EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), or a discrete valuation ring $\mathcal O$ with fraction field $E$, through lattices with compatible reductions (`KatzLevel`). The results are that $G_1$ is irreducible over $E$ if $\mathcal L_\psi(T^N) \otimes \mathcal F$ is (`irrOver_auxR`, through the naive Fourier transform and Fourier inversion, `isIrrFree_nft`), and that its determinant has finite order on $\pi_1(\mathbb A^2_K)$ (`det_auxR_lat_pow_eq_one`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, naive Fourier transform and cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`, `RPLib_FX_EtCupB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001)

import Mathlib
import Definitions.hex_96.hex_e5.Def_RPLib_FX_EtCupB_001
import Definitions.hex_37.hex_1d.Def_RPLib_FX_FourB_013

/-!
# Irreducibility of Katz's auxiliary sheaf, library file 005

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

* `S4.Def_RP_FourierB_Sect`: S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)
* `S4.Def_RP_FourierA_NftStk`: S4-FourierA, part N2: stalks and base change of the naive Fourier transform
* `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
* `S4.Def_RP_FourierB_Inv`: S4-FourierB, part 8: Fourier involutivity (Laumon 1.2.2.1; K11 part 2)
* `S4.Def_RP_FourierC_Brk`: S4-FourierC, part 4: the Katz input is of Class (1) (`UpperNoFix K (L_ψ(T^N) ⊗ F) 1`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierB_Sect =====
section

/-!
# S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)

For a compactification `c : Cpt f` of `f : X ⟶ S` and a section `σ : S ⟶ X` (`σ ≫ f = 𝟙 S`), with `c.Z` locally
of finite type over a field:
* **`extSectIso`**: `c.ext (σ_* H) ≅ (σ ≫ j ≫ i)_* H`;
* **`rshriekSectIso`**: `R^n c_!(σ_* H) ≅ R^n(𝟭) H`;
* **`rshriekSectIsoZero`**: `R^0 c_!(σ_* H) ≅ H`;
* **`isZero_rshriek_sect`**: `R^(n+1) c_!(σ_* H) = 0`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

variable {K : Type} [Field K] {Λ : Type} [CommRing Λ] {X S : Scheme.{0}} {f : X ⟶ S} (c : Cpt f)
  (gZ : c.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ] (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

include gZ hσ in
/-- **`R^(n+1) c_!(σ_* H) = 0`**. -/
theorem isZero_rshriek_sect (n : ℕ) (H : EtSh Λ S) : IsZero ((c.Rshriek Λ (n + 1)).obj ((push σ Λ).obj H)) :=
  (isZero_rightDerived_id_succ n H).of_iso (rshriekSectIso c gZ σ hσ (n + 1) H)

end RamanujanPetersson.FourierB

end

end

-- ===== S4.Def_RP_FourierA_NftStk =====
section

/-!
# S4-FourierA, part N2: stalks and base change of the naive Fourier transform

* `exists_coordA1`: a `K`-rational geometric point `s` of `A^1` has a coordinate `a ∈ K`;
* **`nftStalkL`** (NFT-STALK): `(NFT_q G)_s ≃ₗ[Λ] H^q_c(A^1_K, G ⊗ L_psi(a·x))` at a `K`-rational geometric point
  `s` of coordinate `a` (canonical: S4-Lisse2D `rshriekStalkA1L` and `nftFibIso`); `nftbarStalkL` for `NFTbar`;
* **`nftBC`** (NFT-BC): `g^* NFT_q G ≅ R^q pr_! ((1 × g)^* (pr_1^* G ⊗ L_psi(x·y)))` for `g : S' ⟶ A^1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

theorem exists_coordA1 (K : Type) [Field K] (s : GeomPt (A1 K)) [IsIso (s.pt ≫ A1.toSpecK K)] :
    ∃ a : K, (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a) :=
  exists_fibSec_liftP K (A1.toSpecK K) s _

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierB_YTot =====
section

/-!
# S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)

`E := (A^1 ×_K A^1 ⟶ A^1)` (first factor integrated, the compactification of `NFT`), `W3 := B ×_{A^1} B`
(`B = A^1 ×_K A^1`) with `E.prod E : W3 ⟶ A^1`. With `FY G` the pull-back of `yInSh G` along the canonical
iso `W3 ≅ A^1 × B` (`bcbcIso`):
* `yInRel` : the inner `R^q` of the relative Leray along `E.baseChange pr_s` is `R^q pr_!(yInSh G)`;
* **`yTotIso`**: `R^(m+2)(W3 ⟶ A^1)_!(FY G) ≅ R^m E_!(Δ_* G)`;
* **`yTotTwo`**: `R^2(W3 ⟶ A^1)_!(FY G) ≅ G`;
* **`yTot_isZero`**: `R^n(W3 ⟶ A^1)_!(FY G) = 0` for `n ≠ 2`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1 RamanujanPetersson.FourierA
  RamanujanPetersson.EtLeray

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **Route Y vanishing**: `R^n(W3 ⟶ A^1)_!(FY G) = 0` for `n ≠ 2`. -/
theorem yTot_isZero (hψ : ∃ a, IsUnit (ψ a - 1)) (G : EtSh Λ (A1 K)) (hGf : FreeClosedStalks Λ G) (n : ℕ)
    (hn : n ≠ 2) : IsZero ((((cE K).prod (cE K)).Rshriek Λ n).obj (FY Fq K Λ ψ G)) := by
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · exact isZero_rshriek_prod_lt (cE K) (cE K) ((cE K).i ≫ (cE K).fbar ≫ A1.toSpecK K)
      (fun x hx _ => kunGood Λ K p l hl m hΛ (A1.toSpecK K) (cE K) (isTower_bcA1 K (A1.toSpecK K)) (cE K)
        (isTower_bcA1 K (A1.toSpecK K)) x hx) (FY Fq K Λ ψ G) 2
      (fun q hq => yRel_isZero Fq K Λ ψ p l hl m hΛ G hGf q hq) n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 2 := ⟨n - 3, by omega⟩
    exact (isZero_rshriek_sect (cE K) ((cE K).i ≫ (cE K).fbar ≫ A1.toSpecK K) (diagA K) (diagA_snd K) k G).of_iso
      (yTotIso Fq K Λ ψ p l hl m hΛ hψ G hGf (k + 1))

end RamanujanPetersson.FourierB

end

end

-- ===== S4.Def_RP_FourierB_Inv =====
section

/-!
# S4-FourierB, part 8: Fourier involutivity (Laumon 1.2.2.1; K11 part 2)

For `G` lisse on `A^1_K` with free closed stalks and `H^2_c(A^1, G ⊗ L_ψ(c·x)) = 0` for all `c` (`UpperNoFix`):
* Routes X (`xTotIso`) and Y (`yTotTwo`, `yTot_isZero`) joined by `xyTotIso`:
* **`nftInvIsoGeom`**: `NFTbar_1 (NFT_1 G) ≅ G` ("`NFT_ψ̄(1) ∘ NFT_ψ = id`");
* **`nftInv_isZero`**: `NFTbar_q (NFT_1 G) = 0` for `q ≠ 1`;
* **`hc_nft_tens_Lpsibar_subsingleton`** (K11 step 3): `H^q_c(A^1, NFT_1 G ⊗ L_ψ(-a·y)) = 0` for `q ≠ 1`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1 RamanujanPetersson.FourierA
  RamanujanPetersson.EtLeray

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **Fourier involutivity, other degrees**: `NFTbar_q (NFT_1 G) = 0` for `q ≠ 1`. -/
theorem nftInv_isZero (hψ : ∃ a, IsUnit (ψ a - 1)) (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G)
    (hGb : EtH2W.UpperNoFix K G 1) (hGf : FreeClosedStalks Λ G) (q : ℕ) (hq : q ≠ 1) :
    IsZero (NFTbar Fq K Λ ψ q (NFT Fq K Λ ψ 1 G)) :=
  (yTot_isZero Fq K Λ ψ p l hl m hΛ hψ G hGf (q + 1) (by omega)).of_iso
    ((xTotIso Fq K Λ ψ p l hl m hΛ G hG hGb q).symm ≪≫ xyTotIso Fq K Λ ψ G (q + 1))

end RamanujanPetersson.FourierB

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

variable (K : Type) [Field K] [IsAlgClosed K]

set_option maxHeartbeats 1600000 in
/-- **Herbrand between two levels**: if `rst L₂ σ` lies in `I(Q_{L₂})^v` for `L₁ ≤ L₂`, then `rst L₁ σ` lies in
`I(Q_{L₁})^v` (`Tw.map_upper12`). -/
theorem rst_upper_le {Q : Ideal (integralClosure K[X] (GenPt.genS K[X]).Ω)} [Q.IsPrime]
    (hQt : EtH2W.OverInf K Q)
    {L1 L2 : FiniteGaloisIntermediateField (κ0 K[X]) (GenPt.genS K[X]).Ω} (h12 : L1 ≤ L2)
    [Fintype ((AbsWild.QL Q L1).inertia (L1 ≃ₐ[κ0 K[X]] L1))]
    [Fintype ((AbsWild.QL Q L2).inertia (L2 ≃ₐ[κ0 K[X]] L2))]
    (v : ℚ) {σ : (GenPt.genS K[X]).Ω ≃ₐ[κ0 K[X]] (GenPt.genS K[X]).Ω}
    (hσ : AbsWild.rst L2 σ ∈ ((AbsWild.locData K (AbsWild.h0_of_over (EtH2W.isClosed_tInf K) hQt)
      (AbsWild.hk_of_over K (EtH2W.isClosed_tInf K) hQt) L2).ramFn.upper v).map
        (Subgroup.subtype _)) :
    AbsWild.rst L1 σ ∈ ((AbsWild.locData K (AbsWild.h0_of_over (EtH2W.isClosed_tInf K) hQt)
      (AbsWild.hk_of_over K (EtH2W.isClosed_tInf K) hQt) L1).ramFn.upper v).map
        (Subgroup.subtype _) := by
  letI : DecidableEq ((AbsWild.QL Q L1).inertia (L1 ≃ₐ[κ0 K[X]] L1)) := Classical.decEq _
  letI : Fintype (EtH2W.Tw.resI h12 Q).ker := Fintype.ofFinite _
  obtain ⟨τ, hτ, hτe⟩ := Subgroup.mem_map.1 hσ
  refine Subgroup.mem_map.2 ⟨EtH2W.Tw.resI h12 Q τ, ?_, ?_⟩
  · rw [← EtH2W.Tw.map_upper12 h12 Q K (AbsWild.h0_of_over (EtH2W.isClosed_tInf K) hQt)
      (AbsWild.hk_of_over K (EtH2W.isClosed_tInf K) hQt) v]
    exact Subgroup.mem_map_of_mem _ hτ
  · show ((EtH2W.Tw.resI h12 Q τ : (AbsWild.QL Q L1).inertia (L1 ≃ₐ[κ0 K[X]] L1)) :
      L1 ≃ₐ[κ0 K[X]] L1) = AbsWild.rst L1 σ
    rw [EtH2W.Tw.resI_coe, ← EtH2W.Tw.res12_rst h12 σ]
    exact congrArg (EtH2W.Tw.res12 h12) hτe

end Herb

section Brk

end Brk

end RamanujanPetersson.FourierC

end

end


