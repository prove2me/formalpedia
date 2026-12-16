-- Prove2me | Definitions.hex_74.hex_e0.Def_RPLib_FX_FourC_003
-- name    : RPLib_FX_FourC_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T14:34:19.913987+00:00
-- url     : https://prove2.me/theorems/74e04bd3-ff3a-5bf6-9440-8635eb444fb3
-- title:
--   Irreducibility of Katz's auxiliary sheaf, library file 003
-- statement:
--   File 003 of the library for the irreducibility of Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
--   * `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
--   * `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
--   * `S4.Def_RP_EtH2W_PiB`: S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`
--   * `S4.Def_RP_FourierA_NftDef`: S4-FourierA, part N1: the naive Fourier transform on `A^1` and its fibres
--   * `S4.Def_RP_FourierA_NftStk`: S4-FourierA, part N2: stalks and base change of the naive Fourier transform
--   * `S4.Def_RP_FourierC_Wild`: S4-FourierC, part 15: `H²_c(A¹, H ⊗ L_ψ(b x)) = 0` for all but finitely many `b`
--   * `S4.Def_RP_EtArith_P_PtA1`: S4-EtArith-P, part Pa2a (row CLOSED-PTS): the `K`-points of `A^1_K` and the `σ`-move
--   * `S4.Def_RP_FourierC_Inj`: S4-FourierC, part 14: `NFTbar₁` detects zero on the Fourier class
--   * `S4.Def_RP_FourierC_Gen`: S4-FourierC, part 18: `NFTbar₂ H` has finite support
--   * `S4.Def_RP_FourierC_Det`: S4-FourierC, part 16: the Fourier transform detects zero, without a break hypothesis
--
--   **Formalization note.** One file of a library formalizing the geometric irreducibility of Katz's auxiliary sheaf $G_1 = R^1\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$ on $\mathbb A^2_K$, where $K$ is an algebraic closure of a finite field of characteristic $p$ and the coefficients are finite local rings of residue characteristic $\ell \ne p$ (étale sheaves of $\Lambda$-modules `EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), or a discrete valuation ring $\mathcal O$ with fraction field $E$, through lattices with compatible reductions (`KatzLevel`). The results are that $G_1$ is irreducible over $E$ if $\mathcal L_\psi(T^N) \otimes \mathcal F$ is (`irrOver_auxR`, through the naive Fourier transform and Fourier inversion, `isIrrFree_nft`), and that its determinant has finite order on $\pi_1(\mathbb A^2_K)$ (`det_auxR_lat_pow_eq_one`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, naive Fourier transform and cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`, `RPLib_FX_EtCupB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001)

import Mathlib
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
import Definitions.hex_26.hex_43.Def_RPLib_FX_EtCupB_014
import Definitions.hex_37.hex_1d.Def_RPLib_FX_FourB_013

/-!
# Irreducibility of Katz's auxiliary sheaf, library file 003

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

* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
* `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
* `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
* `S4.Def_RP_EtH2W_PiB`: S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`
* `S4.Def_RP_FourierA_NftDef`: S4-FourierA, part N1: the naive Fourier transform on `A^1` and its fibres
* `S4.Def_RP_FourierA_NftStk`: S4-FourierA, part N2: stalks and base change of the naive Fourier transform
* `S4.Def_RP_FourierC_Wild`: S4-FourierC, part 15: `H²_c(A¹, H ⊗ L_ψ(b x)) = 0` for all but finitely many `b`
* `S4.Def_RP_EtArith_P_PtA1`: S4-EtArith-P, part Pa2a (row CLOSED-PTS): the `K`-points of `A^1_K` and the `σ`-move
* `S4.Def_RP_FourierC_Inj`: S4-FourierC, part 14: `NFTbar₁` detects zero on the Fourier class
* `S4.Def_RP_FourierC_Gen`: S4-FourierC, part 18: `NFTbar₂ H` has finite support
* `S4.Def_RP_FourierC_Det`: S4-FourierC, part 16: the Fourier transform detects zero, without a break hypothesis
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AbsWild_Fin =====
section

/-!
# S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure

Generic setting: `A` a Dedekind domain with fraction field `K`, `Ω ⊇ K` a field with `A → K → Ω`
(later `K = κ0 A`, `Ω = SeparableClosure K = (GenPt.genS A).Ω`). For a finite Galois intermediate field
`L : FiniteGaloisIntermediateField K Ω`:

* `S_L := integralClosure A L` is a Dedekind domain, finite over `A`, with fraction field `L`, and
  `Gal(L/K)` is a Galois group of `S_L / A` (`IsGaloisGroup`);
* `iota L : S_L →ₐ[A] integralClosure A Ω` is the inclusion, `QL Q L := Q.comap (iota L)` for a prime `Q` of
  `integralClosure A Ω`: prime, over the same prime of `A`, maximal when `Q ∩ A ≠ ⊥` (`QLh`: as a
  `HeightOneSpectrum`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Fin

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

variable (Q : Ideal (integralClosure A Ω))

theorem QL_liesOver (L : FiniteGaloisIntermediateField K Ω) :
    (QL Q L).LiesOver (Q.comap (algebraMap A (integralClosure A Ω))) :=
  ⟨(QL_under Q L).symm⟩

end Fin

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_ArtinSchreier =====
section

/-!
# S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)

For `f ∈ A` the roots `y` of `X^q - X + f` (`y - y^q = f`) lie in `K_U` (part 1), and `σ ↦ σ y - y ∈ F_q`
is a continuous character `asChar : π₁(U) → F_q`. At an arithmetic Frobenius of a closed point `P` its value is
`-Tr_{k(P)/F_q}(f mod P)`; at the geometric Frobenius it is `+Tr` (Katz's `ψ(Tr f(x))`).
`L_ψ(f)` is the rank-one lisse sheaf `σ ↦ ψ(asVal σ)`; its eigenvalues are `q`-th roots of unity,
so it is pure of weight `0`. Coefficients: any commutative ring, e.g. `Z_l[ζ_p]` with `ψ_q = ψ ∘ Tr_{F_q/F_p}`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Char

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

/-- `L_ψ(f + g) = L_ψ(f) ⊗ L_ψ(g)` at the level of characters. -/
theorem asVal_add (f g : A) (σ : Pi1 A K) :
    asVal Fq A K (f + g) σ = asVal Fq A K f σ + asVal Fq A K g σ := by
  have hy : ((asRootU Fq A K f + asRootU Fq A K g : maxUnram A K) : AlgebraicClosure K) ∈
      (asPoly Fq A K (f + g)).rootSet (AlgebraicClosure K) := by
    apply mem_rootSet_of_pow_card Fq A K
    show (asRoot Fq A K f + asRoot Fq A K g) ^ Fintype.card Fq =
      (asRoot Fq A K f + asRoot Fq A K g) - algebraMap A (AlgebraicClosure K) (f + g)
    rw [add_pow_card Fq, root_pow_card Fq A K (asRoot_mem Fq A K f),
      root_pow_card Fq A K (asRoot_mem Fq A K g), map_add]
    ring
  have h := smul_eq_add Fq A K (f + g) σ hy
  rw [map_add, smul_asRootU, smul_asRootU, add_add_add_comm, ← cU_add] at h
  exact (cU_injective Fq A K (add_left_cancel h)).symm

end Char

section Trace

end Trace

section Sheaf

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]
variable {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)

theorem lpsiChar_add (f g : A) (σ : Pi1 A K) :
    lpsiChar Fq A K ψ (f + g) σ = lpsiChar Fq A K ψ f σ * lpsiChar Fq A K ψ g σ := by
  rw [lpsiChar_apply, lpsiChar_apply, lpsiChar_apply, asVal_add, AddChar.map_add_eq_mul]

end Sheaf

section Zeta

end Zeta

end ArtinSchreier
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_P_P4W =====
section

/-!
# S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`

* `ext_chase` (the `Ext` chase of the pair form, `HasExt` instances implicit), `p4_chase` (the sheaf chase),
  `chain4`, `chain0`, `chainS` (pastings of function identities);
* `acgH`: a pre-checked high-priority `AddCommGroup (H Λ F n)` instance (the kernel checks the raw
  `Ext.instAddCommGroup` term once, here, instead of once per scheme variable in every declaration);
* `hiso_apply`; `Ewa e x = e x` (`H ≃+ H`), `Ewha` (`H →+ H`), `Ewia` (`M ≃+ H`) as plain functions;
* `HEqv F G n` (the type `H^n(F) ≃+ H^n(G)`), `transH` (composition), `transH_apply`, `reflH`, `reflH_apply`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Chase

universe w

end Chase

section Cat

end Cat

universe v₁ v₂ v₃ v₄ v₅ v₆

variable {Λ : Type u} [CommRing Λ]

/-- **Pre-checked `AddCommGroup` on `H^n`** (high priority): `≃+`/`→+` types between `H`'s then carry this constant
instead of the raw `Ext.instAddCommGroup` term over the abelian structure of `EtSh Λ X`, whose kernel check cost
~2.5 s per scheme variable in every declaration (kb kernel_tax_raw_hasext; Ewa 5.2 s -> < 0.2 s). -/
instance (priority := high) acgH {X : Scheme.{u}} (F : EtSh Λ X) (n : ℕ) : AddCommGroup (H Λ F n) :=
  inferInstance

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_A_PbcSig =====
section

/-!
# S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points

For `f : P ⟶ Y`, σ-structures `σP`, `σY` with `f ≫ σY = σP ≫ f`, and two independent `K`-points `s, s'` of `Y`
with `s' ≫ σY = σ_K(τ) ≫ s` (`τ : K ≃+* K` arbitrary; no `s' = s`):

* `kPt s : GeomPt Y` (a `K`-point as a geometric point, `K` separably closed);
* **`sigSqMor`**: the morphism of `(f, s)`-squares `(f, s') ⟶ (f, s)` (`eP = σP`, `eS = σY`, `σ = σ_K(τ)`);
* **`pbcEquiv_sig`**: `pbcEquiv` at `s'` of the transported stalk element = `fibH` of `pbcEquiv` at `s`
  (S4-EtPBC-C1 `pbcEquiv_sqTr`);
* **`pbcEquiv_frob`**: for a Weil sheaf `W` on `(P, σP)`, the Frobenius form: after `R^q f_*(φ)`,
  `pbcEquiv` at `s'` = `(ι_{s'}^* φ)_* ∘ fibH ∘ pbcEquiv` at `s`.
The fibre `CptIso` for the compact form is `cptIsoBC` (Def_RP_EtArith_A_CptSig).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

section KPt

variable {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}}

/-- **A `K`-point as a geometric point** (`K` separably closed). -/
def kPt (s : Spec (CommRingCat.of K) ⟶ Y) : GeomPt Y where
  Ω := K
  pt := s

theorem kPt_pt (s : Spec (CommRingCat.of K) ⟶ Y) : (kPt s).pt = s := rfl

end KPt

section Sig

end Sig

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtH2W_PiB =====
section

/-!
# S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`

R27's `π₁`-form of W∞ is a sufficient hypothesis for `WInf` (ROUTE_DECISION_1202.md section 4, (f0)).

* `PiA.exists_fgal_of_open`: an open subgroup of a Krull Galois group, transported along a field isomorphism,
  contains the kernel of restriction to a finite Galois level;
* `PiA.exists_pow_trick`: a power of `σ` with the same `r`-image whose image in a finite quotient is a `p`-element;
* `PiA.exists_conj_mem_W`: finite-level transitivity, conjugating `p`-elements of inertia at `Q₁` into `W L Q₂`;
* `pp_over`, `exists_fgal_galRep` (`galRep G ∘ θ∞` factors through a finite level of `Ω_∞`);
* **`wInf_of_pi1`** (f0).
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace RamanujanPetersson.EtH2W.PiA

section Conj

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]

/-- **Finite-level transitivity**: for primes `Q₁, Q₂` over the same prime of `A`, one `g ∈ Gal(L/K)` conjugates
every `p`-element of the inertia of `Q₁` at level `L` into `W L Q₂`. -/
theorem exists_conj_mem_W {Q₁ Q₂ : Ideal (integralClosure A Ω)} [Q₁.IsPrime] [Q₂.IsPrime]
    (h12 : Q₁.comap (algebraMap A (integralClosure A Ω)) = Q₂.comap (algebraMap A (integralClosure A Ω)))
    (h0 : Q₂.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q₂.comap (algebraMap A (integralClosure A Ω)))
    (L : FiniteGaloisIntermediateField K Ω) {p : ℕ} [Fact p.Prime] [CharP K p] :
    ∃ g : L ≃ₐ[K] L, ∀ τ ∈ (AbsWild.QL Q₁ L).inertia (L ≃ₐ[K] L), ∀ a : ℕ, τ ^ (p ^ a) = 1 →
      g * τ * g⁻¹ ∈ AbsWild.W k h0 hk L := by
  have : (AbsWild.QL Q₁ L).LiesOver (Q₂.comap (algebraMap A (integralClosure A Ω))) :=
    ⟨((AbsWild.QL_under Q₁ L).trans h12).symm⟩
  have : (AbsWild.QL Q₂ L).LiesOver (Q₂.comap (algebraMap A (integralClosure A Ω))) :=
    AbsWild.QL_liesOver Q₂ L
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q₂.comap (algebraMap A (integralClosure A Ω)))
    (AbsWild.QL Q₁ L) (AbsWild.QL Q₂ L) (L ≃ₐ[K] L)
  refine ⟨g, fun τ hτ a ha => AbsWild.mem_W_of_pow k h0 hk L (p := p) (a := a) ?_ ?_⟩
  · intro x
    show _ ∈ AbsWild.QL Q₂ L
    rw [← hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e : g⁻¹ • ((g * τ * g⁻¹) • x) = τ • (g⁻¹ • x) := by
      rw [← mul_smul, ← mul_smul]
      congr 1
      group
    rw [smul_sub, e]
    exact hτ (g⁻¹ • x)
  · rw [conj_pow, ha, mul_one, mul_inv_cancel]

end Conj

end RamanujanPetersson.EtH2W.PiA

namespace RamanujanPetersson.EtH2W

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **Finite level for `G`**: `galRep G ∘ θ∞` is trivial on the kernel of restriction to some finite Galois
level `L` of `Ω_∞` (through `conjK`). -/
theorem exists_fgal_galRep (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) :
    ∃ L : FiniteGaloisIntermediateField (GenFrac.κ0 k[X]) (GenPt.genS k[X]).Ω,
      ∀ x : Gal (GenBr.genPt k[X]), AbsWild.rst L (AbsWild.conjK k[X] x) = 1 →
        galRep Λ G (GenBr.genPt k[X]) (thInf k x) = 1 := by
  obtain ⟨L, hL⟩ := @PiA.exists_fgal_of_open _ _ (GenFrac.κ0 k[X]) (GenPt.genS k[X]).Ω _ _ _ _ _
    (AbsWild.algKS k[X]) (AbsWild.isGalois_KS k[X])
    (galRep Λ G (GenBr.genPt k[X])).ker (isOpen_ker_galRep hG _)
    ((GenFld.sepP1 (chartA1 k) (P1.infPt k)).symm.trans (GenPt.sepE k[X]))
  refine ⟨L, fun x hx => hL (thInf k x) (AbsWild.conjK k[X] x) (fun z => ?_) hx⟩
  change GenPt.sepE k[X] (x ((GenPt.sepE k[X]).symm (GenPt.sepE k[X]
      ((GenFld.sepP1 (chartA1 k) (P1.infPt k)).symm z)))) =
    GenPt.sepE k[X] ((GenFld.sepP1 (chartA1 k) (P1.infPt k)).symm (thInf k x z))
  rw [RingEquiv.symm_apply_apply, GenFld.thetaP1_apply, RingEquiv.symm_apply_apply]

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

end Def

section Fib

variable (K : Type) [Field K] (s : GeomPt (A1 K)) [IsIso (s.pt ≫ A1.toSpecK K)]

variable (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [IsAlgClosed K] (Λ : Type) [CommRing Λ]
  [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- The fibre of the conjugate kernel: `fibSec^* (pr_1^* G ⊗ L_psi(-x·y)) ≅ G ⊗ L_psi(-a·x)`. -/
def nftbarFibIso (G : EtSh Λ (A1 K)) (a : K)
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a)) :
    (pull (fibSec K (A1.toSpecK K) s) Λ).obj (lineSh Fq K Λ ψ 0 (-(γA K[X] X)) G) ≅
      G ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C (-a) * X)) :=
  lineFibIso K s Fq Λ ψ (-(γA K[X] X)) G a ha ≪≫
    (tensorLeft G).mapIso (lpsiCongr Fq Λ ψ rfl (by rw [C_neg, map_mul, map_neg, neg_mul, mul_neg]))

end Fib

end RamanujanPetersson.FourierA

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

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- The stalk of `NFTbar`: `(NFTbar_q G)_s ≃ₗ[Λ] H^q_c(A^1_K, G ⊗ L_psi(-a·x))`. -/
def nftbarStalkL (s : GeomPt (A1 K)) [IsIso (s.pt ≫ A1.toSpecK K)] (G : EtSh Λ (A1 K)) (q : ℕ) (a : K)
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a)) :
    ToType ((s.stalkF Λ).obj (NFTbar Fq K Λ ψ q G)) ≃ₗ[Λ]
      (A1.cpt K).Hc Λ Set.univ (G ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C (-a) * X))) q :=
  (Lisse2D.rshriekStalkA1L K Λ p l hl m hΛ (A1.toSpecK K) s _ q).trans
    (Lisse2D.hcIsoL Λ (A1.cpt K) (nftbarFibIso K s Fq Λ ψ G a ha) q)

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierC_Wild =====
section

/-!
# S4-FourierC, part 15: `H²_c(A¹, H ⊗ L_ψ(b x)) = 0` for all but finitely many `b`

No break hypothesis on the lisse sheaf `H`.  Let `P` be the wild inertia at one prime over `∞`.  A nonzero `P`-fixed
vector of `(H ⊗ L_ψ(b x))_η̄` is a nonzero `v_b ∈ H_η̄` on which `P` acts through `ψ(b x)⁻¹`; `v_b = v_{b'}` with
`b ≠ b'` would make `ψ((b' - b) x)` trivial on `P`.  So `b ↦ v_b` is injective into the finite module `H_η̄`.

* `wGen_of_pw`: "no nonzero `P`-fixed vector" at ONE prime over `∞` gives `WGen` (all primes over `∞`);
* `BadB`, `finite_badB`: the exceptional set of `b` and its finiteness;
* **`subsingleton_hc2_of_not_badB`**: `H²_c(A¹, H ⊗ L_ψ(b x)) = 0` off the exceptional set.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.ArtinSchreier
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtH2W RamanujanPetersson.EtH2C

section Conj

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- Elements of the finite-level wild inertia `W L Q` have `p`-power order. -/
theorem exists_pow_W {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
    [Algebra k A] {Q : Ideal (integralClosure A Ω)} [Q.IsPrime]
    (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
    {p : ℕ} [Fact p.Prime] [CharP K p] (L : FiniteGaloisIntermediateField K Ω) {τ : L ≃ₐ[K] L}
    (hτ : τ ∈ AbsWild.W k h0 hk L) : ∃ a : ℕ, τ ^ (p ^ a) = 1 := by
  have hc := Nat.eq_prime_pow_of_unique_prime_dvd (n := Nat.card (AbsWild.W k h0 hk L)) (p := p)
    Nat.card_pos.ne' fun {d} hd hdv => by
      by_contra hne
      exact AbsWild.not_dvd_card_W k h0 hk L (p := p) hd hne hdv
  refine ⟨(Nat.card (AbsWild.W k h0 hk L)).primeFactorsList.length, ?_⟩
  rw [← hc]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨τ, hτ⟩ : AbsWild.W k h0 hk L)))

/-- **One prime over `∞` is enough**: no nonzero vector of `G_η̄` fixed by `θ∞(Pw)` gives `WGen k G`. -/
theorem wGen_of_pw {p : ℕ} [Fact p.Prime] [CharP k p] (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hM : ∀ v : stalk Λ G (GenBr.genPt k[X]), (∀ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k),
      galRep Λ G (GenBr.genPt k[X]) (thInf k π) v = v) → v = 0) : WGen k G := by
  intro Q hQ hQt v hv
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  obtain ⟨L, hL⟩ := exists_fgal_galRep k G hG
  have hPt : OverInf k (GenPt.PP k[X] (tInf k)) := pp_over k
  obtain ⟨gL, hgL⟩ := PiA.exists_conj_mem_W k (Q₁ := GenPt.PP k[X] (tInf k)) (Q₂ := Q) (hPt.trans hQt.symm)
    (AbsWild.h0_of_over (isClosed_tInf k) hQt) (AbsWild.hk_of_over k (isClosed_tInf k) hQt) L (p := p)
  obtain ⟨g', hg'⟩ := AbsWild.rst_surjective L gL
  let r : Gal (GenBr.genPt k[X]) →* Module.End Λ (stalk Λ G (GenBr.genPt k[X])) :=
    (galRep Λ G (GenBr.genPt k[X])).comp (thInf k).toMonoidHom
  let f : Gal (GenBr.genPt k[X]) →* (L ≃ₐ[GenFrac.κ0 k[X]] L) :=
    (AbsWild.rst L).comp (AbsWild.conjK k[X]).toMonoidHom
  let g := (AbsWild.conjK k[X]).symm g'
  have hfg : f g = gL := by
    show AbsWild.rst L (AbsWild.conjK k[X] ((AbsWild.conjK k[X]).symm g')) = gL
    rw [MulEquiv.apply_symm_apply, hg']
  have hrL : ∀ x, f x = 1 → r x = 1 := fun x hx => hL x hx
  have hw : r g⁻¹ v = 0 := by
    refine hM _ fun σ hσ => ?_
    show r σ (r g⁻¹ v) = r g⁻¹ v
    have hσW : f σ ∈ AbsWild.W k (h0I k) (hkI k) L := (AbsWild.mem_Pw0 k (h0I k) (hkI k)).1 hσ L
    obtain ⟨a, ha⟩ := exists_pow_W k (h0I k) (hkI k) (p := p) L hσW
    obtain ⟨y, hy, hyr⟩ := AbsWild.exists_pw_restr k[X] k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
      (AbsWild.hk_of_over k (isClosed_tInf k) hQt) (p := p) L
      (hgL _ (AbsWild.W_le_inertia k (h0I k) (hkI k) L hσW) a ha)
    have hfy : f y = f (g * σ * g⁻¹) := by
      rw [map_mul, map_mul, map_inv, hfg]
      exact hyr
    have h1 : r y = r (g * σ * g⁻¹) := by
      have h3 := hrL (y⁻¹ * (g * σ * g⁻¹)) (by rw [map_mul, map_inv, hfy, inv_mul_cancel])
      calc r y = r y * r (y⁻¹ * (g * σ * g⁻¹)) := by rw [h3, mul_one]
        _ = r (g * σ * g⁻¹) := by rw [← map_mul, mul_inv_cancel_left]
    have hyv : r y v = v := hv y hy
    rw [h1, map_mul, map_mul] at hyv
    have h4 : r g⁻¹ (r g (r σ (r g⁻¹ v))) = r σ (r g⁻¹ v) := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [← h4]
    exact congrArg (r g⁻¹) hyv
  have h5 : r g (r g⁻¹ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [← h5, hw, map_zero]

end Conj

section Bad

variable (Fq : Type) [Field Fq] [Fintype Fq] {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
  (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

/-- The exceptional `b`: the wild inertia has a nonzero fixed vector in `(H ⊗ L_ψ(b x))_η̄`. -/
def BadB (H : EtSh Λ (A1 k)) : Set k :=
  {b | ∃ v : stalk Λ (H ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] (C b * X))) (GenBr.genPt k[X]),
    v ≠ 0 ∧ ∀ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k), galRep Λ _ (GenBr.genPt k[X]) (thInf k π) v = v}

/-- The character of `L_ψ(b x)` at `θ∞(π)`. -/
abbrev chB (b : k) (π : Gal (GenBr.genPt k[X])) : Λ :=
  lpsiChar Fq k[X] (FractionRing k[X]) ψ (C b * X) (GenBr.genToPi1 k[X] (FractionRing k[X]) (thInf k π))

/-- A bad `b` gives a nonzero `v ∈ H_η̄` on which the wild inertia acts through `L_ψ(b x)⁻¹`. -/
theorem exists_vec_of_badB (H : EtSh Λ (A1 k)) {b : k} (hb : b ∈ BadB Fq ψ k H) :
    ∃ w : stalk Λ H (GenBr.genPt k[X]), w ≠ 0 ∧ ∀ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k),
      chB Fq ψ k b π • galRep Λ H (GenBr.genPt k[X]) (thInf k π) w = w := by
  rw [BadB, Set.mem_ofPred_eq, lpsi_eq_pullA1] at hb
  obtain ⟨v, hv0, hv⟩ := hb
  refine ⟨AuxSheaf.tensOneEquiv H _ (GenBr.genPt k[X]) (bridgeA1 Fq ψ k (C b * X)) v, fun h => hv0 ?_,
    fun π hπ => ?_⟩
  · exact (LinearEquiv.map_eq_zero_iff _).1 h
  · have h := AuxSheaf.tensOneEquiv_galRep H _ (GenBr.genPt k[X]) (bridgeA1 Fq ψ k (C b * X))
      (fun σ => lpsiChar Fq k[X] (FractionRing k[X]) ψ (C b * X) (GenBr.genToPi1 k[X] (FractionRing k[X]) σ))
      (bridgeA1_aut Fq ψ k (C b * X)) (thInf k π) v
    rw [hv π hπ] at h
    exact h.symm

/-- **Two different bad `b` have different vectors.** -/
theorem eq_of_vec (hψ : ∃ a, IsUnit (ψ a - 1)) (H : EtSh Λ (A1 k)) {b b' : k}
    (w : stalk Λ H (GenBr.genPt k[X])) (hw0 : w ≠ 0)
    (hw : ∀ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k),
      chB Fq ψ k b π • galRep Λ H (GenBr.genPt k[X]) (thInf k π) w = w)
    (hw' : ∀ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k),
      chB Fq ψ k b' π • galRep Λ H (GenBr.genPt k[X]) (thInf k π) w = w) : b = b' := by
  by_contra hne
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  obtain ⟨a, ha⟩ := hψ
  have hc : b' - b ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hdeg : (C (b' - b) * X : k[X]).natDegree = 1 := natDegree_C_mul_X _ hc
  obtain ⟨π, hπ, hπa⟩ := exists_pwT_asVal Fq k (C (b' - b) * X) hdeg.ge
    (by rw [hdeg]; exact (Fact.out : (ringChar Fq).Prime).one_lt.ne' ∘ Nat.dvd_one.1)
    (GenPt.PP k[X] (tInf k)) inferInstance (pp_over k) a
  have h1 : chB Fq ψ k b' π = ψ a * chB Fq ψ k b π := by
    have e : (C b' * X : k[X]) = C (b' - b) * X + C b * X := by rw [← add_mul, ← C_add, sub_add_cancel]
    have h2 : lpsiChar Fq k[X] (FractionRing k[X]) ψ (C (b' - b) * X)
        (GenBr.genToPi1 k[X] (FractionRing k[X]) (thInf k π)) = ψ a := by rw [lpsiChar_apply, hπa]
    rw [chB, e, lpsiChar_add, h2]
  have h2 := hw' π hπ
  rw [h1, mul_smul, hw π hπ] at h2
  have h3 : (ψ a - 1) • w = 0 := by rw [sub_smul, one_smul, h2, sub_self]
  exact hw0 ((ha.smul_eq_zero).1 h3)

/-- **Only finitely many `b` are bad.** -/
theorem finite_badB [Finite Λ] (hψ : ∃ a, IsUnit (ψ a - 1)) (H : EtSh Λ (A1 k)) (hH : IsLisse Λ H) :
    (BadB Fq ψ k H).Finite := by
  have hfin : Finite (stalk Λ H (GenBr.genPt k[X])) := EtCupA.finite_stalk hH (geomPtAt (GenBr.genPt k[X]))
  choose w hw0 hw using fun b : BadB Fq ψ k H => exists_vec_of_badB Fq ψ k H b.2
  have hinj : Function.Injective w := fun b b' h => Subtype.ext
    (eq_of_vec Fq ψ k hψ H (w b) (hw0 b) (hw b) (by rw [h]; exact hw b'))
  exact Set.finite_coe_iff.1 (Finite.of_injective w hinj)

/-- **`H²_c(A¹, H ⊗ L_ψ(b x)) = 0` off the finite exceptional set.** -/
theorem subsingleton_hc2_of_not_badB [Algebra.IsAlgebraic Fq k] [IsNoetherianRing Λ] [Finite Λ]
    (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (H : EtSh Λ (A1 k)) (hH : IsLisse Λ H) {b : k} (hb : b ∉ BadB Fq ψ k H) :
    Subsingleton ((A1.cpt k).Hc Λ Set.univ
      (H ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] (C b * X))) 2) := by
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have hT : IsLisse Λ (H ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] (C b * X))) :=
    hH.tens (isLisse_Lpsi Fq Λ ψ _ _ _)
  have hW : WGen k (H ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] (C b * X))) :=
    wGen_of_pw k (p := ringChar Fq) _ hT fun v hv => by
      by_contra hv0
      exact hb ⟨v, hv0, hv⟩
  exact subsingleton_of_forall_eq 0
    (hc2_eq_zero_of_wInf k Fq l hl m hΛ _ hT (wInf_of_wGen k (p := ringChar Fq) hl hΛ _ hW))

end Bad

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_EtArith_P_PtA1 =====
section

/-!
# S4-EtArith-P, part Pa2a (row CLOSED-PTS): the `K`-points of `A^1_K` and the `σ`-move

For a field `K` and `τ : K ≃+* K` (`σ_{A^1} = sigA1 τ` coefficientwise, `σ_K = sigK τ`):

* `ptA1 a : Spec K ⟶ A^1_K` (evaluation at `a`), a section of `A^1_K ⟶ Spec K`; `ptA1_injective`; every section
  is some `ptA1 a` (`exists_ptA1`), so sections of `A^1_K` are `K` (`secA1Equiv`);
* **`movePt_ptA1`**: the `σ`-move of `ptA1 a` is `ptA1 (τ a)`; hence `movePt^[n] (ptA1 a) = ptA1 (τ^[n] a)`,
  `IsPtOver r (ptA1 a) ↔ τ^[r] a = a` and **`ptDeg_ptA1`**: the degree of the closed point through `ptA1 a` is
  the minimal period of `a` under `τ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {K : Type u} [Field K]

/-- **The `K`-point `a` of `A^1_K`** (evaluation at `a`). -/
def ptA1 (a : K) : Spec (CommRingCat.of K) ⟶ A1 K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

theorem ptA1_section (a : K) : ptA1 a ≫ A1.toSpecK K = 𝟙 _ := by
  have h : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id K := by
    ext c
    simp
  rw [ptA1, A1.toSpecK, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  exact Spec.map_id _

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_FourierC_Inj =====
section

/-!
# S4-FourierC, part 14: `NFTbar₁` detects zero on the Fourier class

* `cptIso_inv_f`: a `CptIso` intertwines the structure maps.
* `fibSec_kPt_coord`: the `K`-point `x = b` has coordinate `b`.
* **`isZero_nft_of_isZero_nftbar`** : `NFTbar_q X = 0 → NFT_q X = 0`.
* **`isZero_of_isZero_nftbar`** : for `X` lisse with free closed stalks and all `∞`-breaks `> 1`,
  `NFTbar₁ X = 0 → X = 0` (Fourier inversion).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.FourierA RamanujanPetersson.FourierB
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

section Gen

/-- A `CptIso` intertwines the structure maps. -/
theorem cptIso_inv_f {X₂ B₂ X₁ B₁ : Scheme.{0}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂}
    {c₁ : Cpt f₁} (e : CptIso c₂ c₁) : e.eX.inv ≫ f₂ ≫ e.eB.hom = f₁ :=
  calc e.eX.inv ≫ f₂ ≫ e.eB.hom = e.eX.inv ≫ (c₂.j ≫ c₂.i ≫ c₂.fbar) ≫ e.eB.hom :=
        congrArg (fun g => e.eX.inv ≫ g ≫ e.eB.hom) c₂.comm.symm
    _ = (e.eX.inv ≫ e.eX.hom) ≫ c₁.j ≫ c₁.i ≫ c₁.fbar := by
        simp only [Category.assoc, e.hf, reassoc_of% e.hi, reassoc_of% e.hj]
    _ = f₁ := by rw [Iso.inv_hom_id, Category.id_comp]; exact c₁.comm

/-- `Spec.map φ` on global sections: `γA x ↦ γA (φ x)`. -/
theorem specMap_appTop_γA {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    (Spec.map (CommRingCat.ofHom φ)).appTop.hom (γA R x) = γA S (φ x) :=
  (congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

end Gen

section Coord

variable (K : Type) [Field K] [IsAlgClosed K]

/-- The `K`-point `x = b` is a `K`-rational geometric point of `𝔸¹`. -/
instance isIso_kPt_ptA1 (b : K) : IsIso ((kPt (ptA1 b)).pt ≫ A1.toSpecK K) := by
  have h : IsIso (ptA1 b ≫ A1.toSpecK K) := by rw [ptA1_section]; infer_instance
  exact h

/-- The fibre of `𝔸¹ × 𝔸¹` at `x = b` projects to the point `b`. -/
theorem fibSec_snd_kPt (b : K) :
    fibSec K (A1.toSpecK K) (kPt (ptA1 b)) ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) =
      A1.toSpecK K ≫ ptA1 b := by
  let u : A1 K ⟶ Spec (CommRingCat.of K) := (fibA1Iso K (A1.toSpecK K) (kPt (ptA1 b))).eX.inv ≫
      cptfs (A1.cptOver K (A1.toSpecK K)) (kPt (ptA1 b))
  let v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) :=
    (fibA1Iso K (A1.toSpecK K) (kPt (ptA1 b))).eB.hom
  have hv : v = 𝟙 _ := ptA1_section b
  have huv : u ≫ v = A1.toSpecK K :=
    (Category.assoc _ _ _).trans (cptIso_inv_f (fibA1Iso K (A1.toSpecK K) (kPt (ptA1 b))))
  have hu : u = A1.toSpecK K := by rw [← huv, hv, Category.comp_id]
  have h := fibSec_snd K (A1.toSpecK K) (kPt (ptA1 b))
  exact h.trans (congrArg (fun g : A1 K ⟶ Spec (CommRingCat.of K) => g ≫ ptA1 b) hu)

/-- **The point `x = b` has coordinate `b`.** -/
theorem fibSec_kPt_coord (b : K) :
    (fibSec K (A1.toSpecK K) (kPt (ptA1 b))).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) =
      γA K[X] (C b) := by
  have h1 : (ptA1 b).appTop.hom (γA K[X] X) = γA K b := by
    have h := specMap_appTop_γA (evalRingHom b) (X : K[X])
    rw [coe_evalRingHom, eval_X] at h
    exact h
  have h2 : (A1.toSpecK K).appTop.hom (γA K b) = γA K[X] (C b) :=
    specMap_appTop_γA (C : K →+* K[X]) b
  rw [liftP, ← appTop_comp_apply, fibSec_snd_kPt, appTop_comp_apply, h1, h2]

end Coord

section Van

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **`NFTbar_q X = 0 → NFT_q X = 0`** (the two fibres at `a` and `-a` are the same `H^q_c`). -/
theorem isZero_nft_of_isZero_nftbar (M : EtSh Λ (A1 K)) (q : ℕ)
    (h : IsZero (NFTbar Fq K Λ ψ q M)) : IsZero (NFT Fq K Λ ψ q M) := by
  refine isZero_rshriek_A1_of_fib K Λ p l hl m hΛ (A1.toSpecK K) _ q fun s _ => ?_
  obtain ⟨a, ha⟩ := exists_fibSec_liftP K (A1.toSpecK K) s (γA K[X] X)
  obtain ⟨b, rfl⟩ : ∃ b, a = -b := ⟨-a, (neg_neg a).symm⟩
  have h0 : Subsingleton (ToType (((kPt (ptA1 b)).stalkF Λ).obj (NFTbar Fq K Λ ψ q M))) :=
    ModuleCat.subsingleton_of_isZero (Functor.map_isZero _ h)
  have h1 : Subsingleton ((A1.cpt K).Hc Λ Set.univ
      (M ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C (-b) * X))) q) :=
    (nftbarStalkL Fq K Λ ψ p l hl m hΛ (kPt (ptA1 b)) M q b
      (fibSec_kPt_coord K b)).symm.injective.subsingleton
  exact (hcIso Λ (A1.cpt K) (nftFibIso K s Fq Λ ψ M (-b) ha) q).injective.subsingleton

end Van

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

variable (K : Type) [Field K] [IsAlgClosed K]

/-- At a `K`-rational point of coordinate `a`, the fibre value of `f` is `f(a)`. -/
theorem fibSec_liftP_poly (s : GeomPt (A1 K)) [IsIso (s.pt ≫ A1.toSpecK K)] (a : K)
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a))
    (f : K[X]) : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] f)) =
      γA K[X] (C (f.eval a)) := by
  let Φ : K[X] →+* Γ(A1 K, ⊤) :=
    ((fibSec K (A1.toSpecK K) s).appTop.hom.comp (pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom).comp
      (γA K[X])
  let Ψ : K[X] →+* Γ(A1 K, ⊤) := (γA K[X]).comp ((C : K →+* K[X]).comp (evalRingHom a))
  have hΦ : Φ = Ψ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have h2 : (A1.toSpecK K).appTop.hom (γA K c) = γA K[X] (C c) := specMap_appTop_γA (C : K →+* K[X]) c
      have h3 : fibSec K (A1.toSpecK K) s ≫ pullback.snd (A1.toSpecK K) (A1.toSpecK K) ≫ A1.toSpecK K =
          A1.toSpecK K := by
        rw [← pullback.condition, ← Category.assoc, fibSec_fst, Category.id_comp]
      show (fibSec K (A1.toSpecK K) s).appTop.hom
        ((pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom (γA K[X] (C c))) = γA K[X] (C (eval a (C c)))
      rw [eval_C, ← h2, ← appTop_comp_apply, ← appTop_comp_apply, Category.assoc, h3]
    · show (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) =
        γA K[X] (C (eval a X))
      rw [ha, eval_X]
  exact congrArg (fun g : K[X] →+* Γ(A1 K, ⊤) => g f) hΦ

end Coord

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Det =====
section

/-!
# S4-FourierC, part 16: the Fourier transform detects zero, without a break hypothesis

**`isZero_of_nftbar_all`**: for any sheaf `M` on `A¹` with free closed stalks, `NFTbar_q M = 0` for ALL `q` implies
`M = 0`.  (Fourier inversion `FourierB.yTotTwo` computes `M` as `R²` of a total transform whose inner transform is
`NFT_q M`, and this vanishes in every degree; no `∞`-breaks enter.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1 RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtLeray

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- The inner transform of the total space vanishes in degree `q` when `NFT_q M` does. -/
theorem xRel_isZero_of_nft (M : EtSh Λ (A1 K)) (q : ℕ) (h : IsZero (NFT Fq K Λ ψ q M)) :
    IsZero ((((cE K).baseChange (pullback.snd (A1.toSpecK K) (A1.toSpecK K))).Rshriek Λ q).obj
      (FXa Fq K Λ ψ M)) :=
  (IsZero.of_iso (Functor.map_isZero (tensorRight _) (Functor.map_isZero
      (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ) h))
    (xInProj Fq K Λ ψ p l hl m hΛ M q)).of_iso (xInRel Fq K Λ ψ M q)

include p l hl m hΛ in
/-- All transforms `NFT_q M` vanish: the total transform vanishes in degree `2`. -/
theorem xTot_isZero_two (M : EtSh Λ (A1 K)) (h : ∀ q, IsZero (NFT Fq K Λ ψ q M)) :
    IsZero ((((cE K).prod (cE K)).Rshriek Λ 2).obj (FXa Fq K Λ ψ M)) :=
  isZero_rshriek_prod_lt (cE K) (cE K) ((cE K).i ≫ (cE K).fbar ≫ A1.toSpecK K)
    (fun x hx _ => kunGood Λ K p l hl m hΛ (A1.toSpecK K) (cE K) (isTower_bcA1 K (A1.toSpecK K)) (cE K)
      (isTower_bcA1 K (A1.toSpecK K)) x hx) (FXa Fq K Λ ψ M) 3
    (fun q _ => xRel_isZero_of_nft Fq K Λ ψ p l hl m hΛ M q (h q)) 2 (by norm_num)

include p l hl m hΛ in
/-- **The transform detects zero** (no break hypothesis): `NFTbar_q M = 0` for all `q` gives `M = 0`. -/
theorem isZero_of_nftbar_all (hψ : ∃ a, IsUnit (ψ a - 1)) (M : EtSh Λ (A1 K)) (hMf : FreeClosedStalks Λ M)
    (h : ∀ q, IsZero (NFTbar Fq K Λ ψ q M)) : IsZero M :=
  (xTot_isZero_two Fq K Λ ψ p l hl m hΛ M fun q =>
    isZero_nft_of_isZero_nftbar Fq K Λ ψ p l hl m hΛ M q (h q)).of_iso
      (xyTotIso Fq K Λ ψ M 2 ≪≫ yTotTwo Fq K Λ ψ p l hl m hΛ hψ M hMf).symm

end RamanujanPetersson.FourierC

end

end


