-- Prove2me | Definitions.hex_3b.hex_a1.Def_RPLib_FX_RkF_013
-- name    : RPLib_FX_RkF_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:45:17.11761+00:00
-- url     : https://prove2.me/theorems/3ba13b27-1ac3-5ed9-9beb-1c9f00d1b840
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 013
-- statement:
--   File 013 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
--   * `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
--   * `S4.Def_RP_SpaceFill_A_ChebA1`: S4-SpaceFill-A, file ChebA1: **Chebotarev on `A¹` over a finite field**
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_78.hex_59.Def_RPLib_FX_RkF_003
import Definitions.hex_d1.hex_90.Def_RPLib_FX_RkF_005
import Definitions.hex_9b.hex_75.Def_RPLib_FX_RkF_006
import Definitions.hex_c8.hex_e1.Def_RPLib_FX_RkF_007

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 013

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
* `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
* `S4.Def_RP_SpaceFill_A_ChebA1`: S4-SpaceFill-A, file ChebA1: **Chebotarev on `A¹` over a finite field**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B3_SepL =====
section

/-!
# S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization

`L0` a finite Galois subextension of `K̄/K` unramified over `A` (`IsUnramifiedSub A K L0`), `Rp` a
Dedekind subring of `K` containing `A` (in use: the localization of `A` at a height-one prime).
* `iO`: the inclusion `integralClosure A L0 → integralClosure Rp L0`, `Gal(L0/K)`-equivariant;
* `inertia_S_eq_bot`: every inertia group of `Gal(L0/K)` on `integralClosure Rp L0` is trivial;
* `isGaloisGroup_S`: `Gal(L0/K)` is a Galois group of `integralClosure Rp L0` over `Rp`;
* **`isGalois_quot_S`**: for `Q` maximal over a maximal `p ⊂ Rp`, the residue extension is Galois
  (SepD: finite flat with trivial inertia);
* `exists_sep_poly`: a lift `G' ∈ Rp[X]` of a separable residue polynomial with `G'(s) ∈ Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson
open scoped Pointwise

section SepL

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

variable [FiniteDimensional K L0] [IsGalois K L0] [IsDedekindDomain Rp]

attribute [local instance] Ideal.Quotient.field in
/-- **Residue extensions of `integralClosure Rp L0` are Galois.** -/
theorem isGalois_quot_S (hU : IsUnramifiedSub A K L0) (p : Ideal Rp) [p.IsMaximal]
    (Q : Ideal (integralClosure Rp L0)) [Q.IsMaximal] [Q.LiesOver p] :
    IsGalois (Rp ⧸ p) (integralClosure Rp L0 ⧸ Q) := by
  haveI : Module.Finite Rp (integralClosure Rp L0) :=
    IsIntegralClosure.finite Rp K L0 (integralClosure Rp L0)
  haveI : FaithfulSMul Rp (integralClosure Rp L0) :=
    (faithfulSMul_iff_algebraMap_injective Rp _).2 (algebraMap_S_injective L0 Rp)
  haveI : Module.IsTorsionFree Rp (integralClosure Rp L0) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_S_injective L0 Rp)
  haveI := isGaloisGroup_S L0 Rp
  exact isGalois_quot_of_inertia_eq_bot (L0 ≃ₐ[K] L0) p Q (inertia_S_eq_bot L0 Rp hU Q)

/-- A lift `G'` of a separable residue polynomial with `G'(s) ∈ Q` (no quotient algebra in the statement). -/
theorem exists_sep_poly (hU : IsUnramifiedSub A K L0) (p : Ideal Rp) [p.IsMaximal]
    (Q : Ideal (integralClosure Rp L0)) [Q.IsMaximal] [Q.LiesOver p] (s : integralClosure Rp L0) :
    ∃ G' : Polynomial Rp, (G'.map (Ideal.Quotient.mk p)).Separable ∧ Polynomial.aeval s G' ∈ Q := by
  have hSep := (isGalois_quot_S L0 Rp hU p Q).to_isSeparable
  obtain ⟨G', hG'⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    (minpoly (Rp ⧸ p) (Ideal.Quotient.mk Q s))
  refine ⟨G', ?_, ?_⟩
  · rw [hG']
    exact hSep.isSeparable' (Ideal.Quotient.mk Q s)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, mk_aeval_map L0 Rp p Q s G', hG']
    exact minpoly.aeval _ _

end SepL

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepT =====
section

/-!
# S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover

`B = A/P` (`hP : a ∈ P ↔ a ↦ 0 in B`), `L = Frac B`, `Rp ⊂ K` the localization of `A` at `P`, assumed
Dedekind (a DVR in use). For `L0 ∈ unramSet A K` and a ring map `ψ : integralClosure A L0 → Ω` into a
field over `L`, compatible with `A → B → L` (`hψ`):
* `thetaP`: `A_P → L`, killing the maximal ideal (`thetaP_maximal`), `thetaBar : A_P/p → L`;
* `isSeparable_of_le_ker`: if `ker ψ ⊇ Q ∩ O_{L0}` for a maximal `Q ⊂ integralClosure Rp L0`, every `ψ y`
  is separable over `L` (SepL + clearing denominators: `integerNormalization`);
* **`isSeparable_psi`**: every `ψ y` is separable over `L` (translate `Q` by `Gal(L0/K)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section SepT

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp]

include hP

variable (L0 : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L0] [IsGalois K L0]
  [IsDedekindDomain Rp] {Ω : Type} [Field Ω] [Algebra L Ω]

/-- Separability of `ψ y` when `ker ψ` contains `Q ∩ O_{L0}`, `Q` over a maximal `p` killed by `thetaP`. -/
theorem isSeparable_of_le_ker (hU : IsUnramifiedSub A K L0) (ψ : integralClosure A L0 →+* Ω)
    (hψ : ∀ a, ψ (algebraMap A _ a) = algebraMap L Ω (algebraMap B L (algebraMap A B a)))
    (p : Ideal Rp) [p.IsMaximal] (hp : ∀ x ∈ p, thetaP (L := L) P hP Rp x = 0)
    (Q : Ideal (integralClosure Rp L0)) [Q.IsMaximal] [Q.LiesOver p]
    (hQ : Q.comap (iO L0 Rp) ≤ RingHom.ker ψ) (y : integralClosure A L0) : IsSeparable L (ψ y) := by
  obtain ⟨G', hsep, hGQ⟩ := exists_sep_poly L0 Rp hU p Q (iO L0 Rp y)
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec P.primeCompl G'
  have hiO : iO L0 Rp (aeval y (IsLocalization.integerNormalization P.primeCompl G')) =
      aeval (iO L0 Rp y) ((IsLocalization.integerNormalization P.primeCompl G').map (algebraMap A Rp)) := by
    rw [aeval_def, Polynomial.hom_eval₂, aeval_def, eval₂_map]
    congr 1
  have hker : aeval y (IsLocalization.integerNormalization P.primeCompl G') ∈ RingHom.ker ψ := by
    apply hQ
    rw [Ideal.mem_comap, hiO, hb, ← algebraMap_smul Rp b G', Polynomial.smul_eq_C_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hGQ
  rw [RingHom.mem_ker, aeval_def, Polynomial.hom_eval₂] at hker
  have hcomp : ψ.comp (algebraMap A (integralClosure A L0)) =
      (((algebraMap L Ω).comp (thetaBar P hP Rp p hp)).comp (Ideal.Quotient.mk p)).comp
        (algebraMap A Rp) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [hψ, thetaBar_mk_algebraMap]
  rw [hcomp, ← eval₂_map, hb, ← algebraMap_smul Rp b G', eval₂_smul, ← eval₂_map] at hker
  have hc : (((algebraMap L Ω).comp (thetaBar P hP Rp p hp)).comp (Ideal.Quotient.mk p))
      (algebraMap A Rp b) ≠ 0 := by
    simp only [RingHom.comp_apply]
    rw [thetaBar_mk_algebraMap, map_ne_zero_iff _ (algebraMap L Ω).injective]
    exact algebraMap_AL_ne_zero P hP hbM
  have hroot : aeval (ψ y) ((G'.map (Ideal.Quotient.mk p)).map (thetaBar P hP Rp p hp)) = 0 := by
    rw [aeval_def, eval₂_map]
    exact (mul_eq_zero.mp hker).resolve_left hc
  exact Polynomial.Separable.of_dvd hsep.map (minpoly.dvd L (ψ y) hroot)

end SepT

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_SpaceFill_A_ChebA1 =====
section

/-!
# S4-SpaceFill-A, file ChebA1: **Chebotarev on `A¹` over a finite field**

`chebA1`: for `π : π₁(A¹_{k'}) → G` with open kernel there are `r₀` and `N > 0` such that for `r ≥ r₀` with `N ∣ r`
every `t ∈ π(π₁^geo)` is `π(F)` for a degree-`p^(e r)` Frobenius element `F` at a point of `A¹` with values in
`𝔽_(p^(e r))`. It rests on RH for curves through S3-ZetaSB only; no field or curve is twisted: the twisted point
counts of the Stepanov-Bombieri proof are used directly (`exists_twisted_pt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module

namespace RamanujanPetersson.SpaceFillA

noncomputable section

open GalCover CurveCoh Lefschetz

/-- **Chebotarev on `A¹_{k'}`** for `r` large and divisible, for classes in `π(π₁^geo)`. -/
theorem chebA1 {p e : ℕ} [hp : Fact p.Prime] (he : 0 < e) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p]
    (Fr : FrobFam Ω p) (k' : Type) [Field k'] [Fintype k'] [CharP k' p] {Gl : Type} [Group Gl]
    (π : Pi1 k'[X] (RatFunc k') →* Gl) (hπ : IsOpen (π.ker : Set (Pi1 k'[X] (RatFunc k')))) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ r : ℕ, r0 ≤ r → N ∣ r →
      ∀ t ∈ (pi1geo k'[X] (RatFunc k') (p ^ e)).map π,
        ∃ (u : k'[X] →+* Ω) (F : Pi1 k'[X] (RatFunc k')),
          (∀ b, Fr.fr (e * r) (u b) = u b) ∧ IsFrobPt k'[X] (RatFunc k') (Fr.fr (e * r)) u F ∧ π F = t := by
  obtain ⟨L, hL, -, hfix⟩ := exists_unramSet_fix k'[X] (RatFunc k') π.ker hπ ∅ (fun x hx => by simp at hx)
  have hLU : L ≤ maxUnram k'[X] (RatFunc k') := le_maxUnram_of_mem hL
  haveI := hL.1
  haveI := hL.2.1
  have hker : ∀ σ, resPt k'[X] (RatFunc k') hLU σ = 1 → π σ = 1 := fun σ hσ =>
    MonoidHom.mem_ker.1 (hfix σ (fix_of_resPt_eq_one hLU hσ))
  obtain ⟨f, -, hcard⟩ := FiniteField.card k' p
  obtain ⟨m0, D, hD, hT⟩ := cheb_level_fin k' he hLU
  refine ⟨(f : ℕ) * m0, (f : ℕ) * D, Nat.mul_pos f.pos hD, fun r hr hNr t ht => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := ht
  obtain ⟨s, rfl⟩ := hNr
  have hm0 : m0 ≤ D * s := by
    rw [mul_assoc] at hr
    exact Nat.le_of_mul_le_mul_left hr f.pos
  have hm : m0 ≤ D * (e * s) := by
    calc m0 ≤ D * s := hm0
      _ ≤ e * (D * s) := Nat.le_mul_of_pos_left _ he
      _ = _ := by ring
  obtain ⟨Lf, _, _, _, y, hy⟩ := hT _ hm (Dvd.intro _ rfl) γ hγ
  haveI : CharP Lf p := charP_of_injective_algebraMap (algebraMap k' Lf).injective p
  obtain ⟨τ⟩ := exists_hom_of_finite p Lf Ω
  have hQ : Fintype.card k' ^ (D * (e * s)) = p ^ (e * ((f : ℕ) * D * s)) := by
    rw [hcard, ← pow_mul]; congr 1; ring
  obtain ⟨u, F, hu, hF, hres⟩ := exists_isFrobPt_of_level (Fr.fr (e * ((f : ℕ) * D * s))) hL hLU γ (τ.comp y)
    ((Set.finite_range τ).subset (by
      rintro _ ⟨b, rfl⟩
      exact ⟨y b, rfl⟩)) (fun b => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hy, map_pow, Fr.fr_apply, hQ])
  exact ⟨u, F, hu, hF, pi_eq_of_resPt_eq hLU π hker hres⟩

end

end RamanujanPetersson.SpaceFillA


end


