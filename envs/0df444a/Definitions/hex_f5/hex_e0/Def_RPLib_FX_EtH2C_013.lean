-- Prove2me | Definitions.hex_f5.hex_e0.Def_RPLib_FX_EtH2C_013
-- name    : RPLib_FX_EtH2C_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:07:00.680378+00:00
-- url     : https://prove2.me/theorems/f5e0ade3-8f3f-51b4-be3b-4f62738ff691
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 013
-- statement:
--   File 013 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
--   * `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
--   * `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_7a.hex_f5.Def_RPLib_FX_EtH2C_009

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 013

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
* `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
* `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Exc =====
section

/-!
# S4-EtCompact, part 5: the excision sequence (compact supports, subset model)

On an ambient scheme `P` (the compactification), cohomology with compact supports of the
locally closed set `W ∩ Vᶜ` (`W, V` open) is `HcWV W V F n := H^n(P, cutWV W V F)`.
For opens `V ≤ V'` the set `S = W ∩ Vᶜ` splits into the relatively open `U = (W ⊓ V') ∩ Vᶜ`
and the relatively closed `Z = W ∩ V'ᶜ`, and
`0 ⟶ cutWV (W ⊓ V') V F ⟶ cutWV W V F ⟶ cutWV W V' F ⟶ 0`
is short exact (checked on stalks). Hence the **excision long exact sequence**
`… ⟶ H^n_c(U) ⟶ H^n_c(S) ⟶ H^n_c(Z) ⟶ H^(n+1)_c(U) ⟶ …` (E0Probe P2a).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

variable {Λ} (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') (F : EtSh Λ X)

/-- The boundary map `H^n_c(Z) → H^(n+1)_c(U)` of the excision sequence. -/
def excδ (n : ℕ) : HcWV Λ W V' F n →+ HcWV Λ (W ⊓ V') V F (n + 1) :=
  (excComplex_shortExact W h F).extClass.postcomp _ rfl

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPi1Geo_BS =====
section

/-!
# S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`

For `F = 𝔽_q(T)` the residue field of `R_∞` at `∞` is `𝔽_q` (`exists_sub_mem_span_piInf`), so every `r ∈ R_∞` has
the constant residue `a ∈ 𝔽_q` at every boundary prime (`hres_inf`); `exists_pi1geo_smul` (S4-CP4a) then makes any
two boundary primes `π₁^geo`-conjugate: **`bdryS_subsingleton`**, and with `nonempty_bdryS` the boundary type
`BdryS` of `bdryInf` is a singleton.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial Places CurveCoh CP4a
open scoped Pointwise

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime]
  [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

set_option synthInstance.maxHeartbeats 200000 in
include hq he in
/-- **Constant residues agree** at any two boundary primes over `∞` of `𝔽_q(T)`. -/
theorem hres_inf {Q Q' : Ideal (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))}
    (hQ : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) Q)
    (hQ' : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) Q')
    (r : Rinf Fq (RatFunc Fq)) (c : proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))
    (hc : c ∈ constSub (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) p e)
    (h : algebraMap _ _ r - c ∈ Q) : algebraMap _ _ r - c ∈ Q' := by
  obtain ⟨z, rfl⟩ : ∃ z : Oinf Fq, algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) z = r :=
    ⟨⟨(r : RatFunc Fq), mem_Oinf_of_rinf Fq r⟩, Subtype.ext rfl⟩
  obtain ⟨a, ha⟩ := exists_sub_mem_span_piInf Fq z
  have h1 := proChart_sub_mem_of Q (sub_const_mem Fq z a ha Q hQ) h
  rw [const_eq_of_sub_mem he hQ.1.ne_top hc (const_rinf_mem Fq hq a) h1]
  exact sub_const_mem Fq z a ha Q' hQ'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
include hq he in
/-- **One geometric point at `∞`**: the boundary type of `𝔽_q(T)` over `R_∞` is a subsingleton. -/
theorem bdryS_subsingleton :
    Subsingleton (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) := by
  refine ⟨fun s t => Quotient.inductionOn₂
    (s₁ := bdrySetoid (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))
    (s₂ := bdrySetoid (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))
    (motive := fun s t => s = t) s t (fun x y => Quotient.sound ?_)⟩
  obtain ⟨Q, hQ⟩ := x
  obtain ⟨Q', hQ'⟩ := y
  show ∃ g ∈ pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq), Q' = g • Q
  have := hQ.1
  have := hQ'.1
  obtain ⟨hfin, hcard⟩ := good_inf hq Q hQ
  have := hfin
  rw [hq]
  exact exists_pi1geo_smul he (exists_zeta_level (F := RatFunc Fq) he) hcard (fun r c hc h => hres_inf Fq hq he hQ hQ' r c hc h)

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

omit [DecidableEq (RatFunc Fq)] in
include p in
theorem bdryS_subsingleton_A1 [DecidableEq (RatFunc Fq)] :
    Subsingleton (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) := by
  obtain ⟨e, he, hq⟩ := hq_A1 Fq p
  haveI := charP_RF Fq p
  exact bdryS_subsingleton Fq hq he

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_H2KTr =====
section

/-!
# S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups

* `z1Pull`: pull back locally constant cocycles along a continuous hom of subgroups compatible with the actions;
* for `φ : G' →* G`, `e : Γ' ≃ₜ* Γ` with `e g = φ g`, and inertia families on the same index set with
  `g ∈ I' s ↔ φ g ∈ I s` on `Γ'`: `iotS`, `kapS` (`Γ ⊓ I s ⇄ Γ' ⊓ I' s`), `piTr` and
  **`h2KTr : H2K (ρ ∘ φ) Γ' I' ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx RamanujanPetersson.EtPi1Geo

section Pull

end Pull

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)
  {S : Type} (I : S → Subgroup G) (I' : S → Subgroup G')
  (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s)

theorem piTr_apply (x : (s : S) → Z1 (ρ.comp φ) (Γ' ⊓ I' s)) (s : S) (g : (Γ ⊓ I s : Subgroup G)) :
    (piTr ρ φ e he I I' hI x s : (Γ ⊓ I s : Subgroup G) → M) g =
      (x s : (Γ' ⊓ I' s : Subgroup G') → M) (iotS φ e he I I' hI s g) := rfl

variable (hρ : IsOpen (ρ.ker : Set G)) (hρ' : IsOpen ((ρ.comp φ).ker : Set G'))

theorem piTr_cx1 (p : Z1 (ρ.comp φ) Γ' × (S → M)) :
    piTr ρ φ e he I I' hI (cx1 (ρ.comp φ) Γ' I' hρ' p) = cx1 ρ Γ I hρ (trP ρ φ e he p) := by
  funext s
  refine Subtype.ext (funext fun g => ?_)
  rw [piTr_apply, cx1_apply, cx1_apply, rho_iotS]
  rfl

end Tr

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

set_option maxHeartbeats 1000000 in
include p in
/-- Every class of `H¹(II, M)` has a representative vanishing on `Pw`. -/
theorem exists_rep_pw (hρ : IsOpen (ρ.ker : Set (Gal (GenBr.genPt k[X])))) {l m : ℕ} (hl : l.Prime)
    (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) (x : H1 ρ (GenPt.II k[X] (tInf k))) :
    ∃ c : Z1 ρ (GenPt.II k[X] (tInf k)), H1.mk ρ _ c = x ∧
      ∀ (π : Gal (GenBr.genPt k[X])) (hπ : π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k)),
        (c : GenPt.II k[X] (tInf k) → M) ⟨π, pw_le_II k hπ⟩ = 0 := by
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  obtain ⟨c0, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨m, hm⟩ := exists_cobdry_pro ρ (GenPt.II k[X] (tInf k)) c0.2 (AbsWild.Pw k[X] k (h0I k) (hkI k))
    (pw_le_II k) (AbsWild.proUnit_pw k[X] k (h0I k) (hkI k) (p := p) Λ hl hlp hΛ)
  have hb : (fun g : GenPt.II k[X] (tInf k) => ρ g m - m) ∈ Z1 ρ (GenPt.II k[X] (tInf k)) := by
    refine (mem_Z1 ρ _ _).2 ⟨(PerfectCx.lcRep_of_isOpen ρ _ hρ m).sub (IsLocallyConstant.const m),
      fun g h => ?_⟩
    simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub]
    abel
  refine ⟨c0 - ⟨_, hb⟩, ?_, fun π hπ => ?_⟩
  · show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
    show (fun g : GenPt.II k[X] (tInf k) => ρ g m - m) ∈ B1 ρ (GenPt.II k[X] (tInf k))
    exact (mem_B1 ρ _ _).2 ⟨hb, m, fun _ => rfl⟩
  · show (c0 : GenPt.II k[X] (tInf k) → M) ⟨π, pw_le_II k hπ⟩ - (ρ π m - m) = 0
    rw [hm π hπ, sub_self]

end RamanujanPetersson.EtH2C

end

end


