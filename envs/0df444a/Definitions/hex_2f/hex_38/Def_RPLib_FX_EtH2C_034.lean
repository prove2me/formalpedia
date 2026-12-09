-- Prove2me | Definitions.hex_2f.hex_38.Def_RPLib_FX_EtH2C_034
-- name    : RPLib_FX_EtH2C_034
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:30:22.906778+00:00
-- url     : https://prove2.me/theorems/2f384bef-cf6a-5679-9eb7-f4bd367026a3
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 034
-- statement:
--   File 034 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
--   * `S4.Def_RP_EtH2C_FL`: S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
--   * `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
--   * `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--   * `S4.Def_RP_EtH2C_ImB`: S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`
--   * `S4.Def_RP_EtH2C_Qt`: S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_78.hex_5e.Def_RPLib_FX_EtH2C_030

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 034

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
* `S4.Def_RP_EtH2C_FL`: S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`
* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
* `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
* `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
* `S4.Def_RP_EtH2C_ImB`: S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`
* `S4.Def_RP_EtH2C_Qt`: S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_A1Kum =====
section

/-!
# S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)

`A = k[X]`, `K = Frac A`, `K_U = maxUnram A K`, `π₁ = Pi1 A K`, `N` invertible in `k`.

* `dvd_ord_of_unram0`: for a UFD `R` and `L ∈ unramSet R K`, an `N`-th root `α ∈ L` of `a ∈ Kˣ` forces
  `N ∣ ord_π(den a) - ord_π(num a)` at every prime `π` (level-`0` form of `EtPi1.dvd_ord_of_unram`).
* `fixed_of_pow_fixed`: if `α ∈ K_U` and `α ^ N ∈ K`, then `α ∈ K` (units of `k[X]` are `N`-th powers, roots of unity
  lie in `k`).
* `hom_eq_zero_A1`, `hom_eq_zero_A1_tors`: every locally constant homomorphism `π₁ → V`, `N • V = 0`, vanishes
  (Kummer: `exists_kchar_eq`; finite image + characters).
* **`A1.subsingleton_h1`**: `H^1(A^1_k, Λ) = 0` when `N • Λ = 0`, `(N : k) ≠ 0` (`h1Equiv`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Ord0

end Ord0

section Kum

variable {k : Type} [Field k] [IsAlgClosed k] {K : Type} [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

/-- **Locally constant homomorphisms `π₁(A^1_k) → V` vanish** for any `V` killed by `N`. -/
theorem hom_eq_zero_A1_tors {N : ℕ} [NeZero N] (hN : (N : k) ≠ 0) {V : Type} [AddCommGroup V]
    (hV : ∀ v : V, N • v = 0) (c : (⊤ : Subgroup (Pi1 k[X] K)) → V) (hlc : IsLocallyConstant c)
    (hadd : ∀ g h, c (g * h) = c g + c h) : c = 0 := by
  have hc1 : c 1 = 0 := by
    have h := hadd 1 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  have hcinv : ∀ σ, c σ⁻¹ = -c σ := fun σ => by
    have h := hadd σ⁻¹ σ
    rw [inv_mul_cancel, hc1] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  haveI : CompactSpace (⊤ : Subgroup (Pi1 k[X] K)) :=
    isCompact_iff_compactSpace.1 (by rw [Subgroup.coe_top]; exact isCompact_univ)
  let M : AddSubgroup V :=
    { carrier := Set.range c
      add_mem' := by
        rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
        exact ⟨σ * τ, hadd σ τ⟩
      zero_mem' := ⟨1, hc1⟩
      neg_mem' := by
        rintro _ ⟨σ, rfl⟩
        exact ⟨σ⁻¹, hcinv σ⟩ }
  haveI : Finite M := (hlc.range_finite).to_subtype
  let c' : (⊤ : Subgroup (Pi1 k[X] K)) → M := fun σ => ⟨c σ, σ, rfl⟩
  have hlc' : IsLocallyConstant c' := IsLocallyConstant.desc c' Subtype.val hlc Subtype.val_injective
  have h0 := hom_eq_zero_A1_fin (K := K) hN (M := M) (fun x => Subtype.ext (hV x.1)) c' hlc'
    (fun g h => Subtype.ext (hadd g h))
  funext σ
  exact congrArg Subtype.val (congrFun h0 σ)

end Kum

section H1

variable (k : Type) [Field k] [IsAlgClosed k] (K : Type) [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

/-- `H^1_cont(π₁(A^1_k), Λ) = 0`. -/
theorem curveH1_unitSh_subsingleton {Λ : Type} [CommRing Λ] {N : ℕ} [NeZero N] (hN : (N : k) ≠ 0)
    (hΛ : (N : Λ) = 0) :
    Subsingleton (CurveCoh.H1 (EssSurj.fibRep k[X] K (unitSh Λ (Spec (CommRingCat.of k[X]))) isLisse_unitSh)
      ⊤) := by
  suffices h : ∀ x : CurveCoh.H1 (EssSurj.fibRep k[X] K (unitSh Λ (Spec (CommRingCat.of k[X])))
      isLisse_unitSh) ⊤, x = 0 from ⟨fun x y => by rw [h x, h y]⟩
  intro x
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  have hz := (CurveCoh.mem_Z1 _ _ _).1 z.2
  have h0 : z.1 = 0 := by
    refine hom_eq_zero_A1_tors (K := K) hN ?_ _ hz.1 ?_
    · intro v
      rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
    · intro g h
      rw [hz.2, fibRep_unitSh, LinearMap.id_apply]
  have hz0 : z = 0 := Subtype.ext h0
  rw [hz0, map_zero]

end H1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtH2C_FL =====
section

/-!
# S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`

`j = chartA1 k`. If for every prime `Q` over `t∞` the group `H¹(stab Q, (j∞* G|U∞)_η̄)` injects into a finite `T`,
then **`card_R1_le`**: `Nat.card (Λ_{P¹} ⟶ R¹ j_* G) ≤ Nat.card T`.
Proof: germs at `∞` (`R1_hom_eq_zero`), lifted to `(j_* (I/G))_∞`, moved to the `∞`-chart (`stkBC`), separated by
`exists_sep_germs`, and pulled back along `stkBC_natural`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **FL**: `Γ(P¹, R¹ j_* G)` is finite with `|Γ(P¹, R¹ j_* G)| ≤ |T|` when every `H¹(stab Q, (j∞* G|U∞)_η̄)` (`Q` over `t∞`) injects into `T`. -/
theorem card_R1_le (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) {T : Type} [Finite T]
    (hK : ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime], OverInf k Q →
      ∃ F : H1 (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X])) (stabQ k[X] Q) →
        T, Function.Injective F) :
    Finite (unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ∧
      Nat.card (unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ≤ Nat.card T := by
  refine card_le_of_finset fun s => ?_
  have hx : PushBC.p1Chart k (P1.infPt k) (tInf k) = P1.infPt k := PushBC.p1Chart_p1Pt k _
  let r : s → ((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).obj
      (LerayG.R1 (push (chartA1 k) Λ) G) := fun b =>
    (((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map b.1).hom (oneStalk Λ _)
  have hsurj : Function.Surjective (((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map
      (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).hom :=
    (ModuleCat.epi_iff_surjective _).1 (Functor.map_epi _ _)
  choose y hy using fun b : s => hsurj (r b)
  let x : s → ((geomPtAt (tInf k)).stalkF Λ).obj
      ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj (LerayG.Qt G))) := fun b =>
    (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (LerayG.Qt G) (tInf k)).hom.hom (y b)
  let e := s.equivFin
  obtain ⟨f', hf'⟩ := exists_sep_germs k (tInf k) (isClosed_tInf k) (jInf k) ((injPres G).map (res (sInf k) Λ))
    ((injPres_shortExact G).map_of_exact _) (PushBC.isLisse_res _ hG) (fun Q _ hQ => hK Q hQ)
    (fun i : Fin s.card => x (e.symm i))
  let f : s → T := fun b => f' (e b)
  have hf : ∀ b b', f b = f b' → ∃ w, (((geomPtAt (tInf k)).stalkF Λ).map
      ((push (jInf k) Λ).map ((injPres G).map (res (sInf k) Λ)).g)).hom w = x b - x b' := fun b b' h => by
    obtain ⟨w, hw⟩ := hf' _ _ h
    refine ⟨w, hw.trans ?_⟩
    simp only [Equiv.symm_apply_apply]
    rfl
  have hinj : Function.Injective f := by
    intro b b' hbb
    obtain ⟨w, hw⟩ := hf b b' hbb
    have e1 : (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (Injective.under G) (tInf k)).hom.hom
        ((PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (Injective.under G) (tInf k)).inv.hom w) =
          w := by
      exact (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (Injective.under G) (tInf k)).inv_hom_id_apply w
    have h1 : (((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map
        (LerayG.pushπ (push (chartA1 k) Λ) G)).hom
        ((PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (Injective.under G) (tInf k)).inv.hom w) =
          y b - y b' := by
      apply (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (LerayG.Qt G) (tInf k)).toLinearEquiv.injective
      show (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (LerayG.Qt G) (tInf k)).hom.hom _ =
        (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (LerayG.Qt G) (tInf k)).hom.hom _
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, SpNat.stkBC_natural, ModuleCat.hom_comp,
        LinearMap.comp_apply, e1, map_sub]
      exact hw
    have h2 : r b - r b' = 0 := by
      rw [← hy b, ← hy b', ← map_sub, ← h1]
      show ((((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map
          (LerayG.pushπ (push (chartA1 k) Λ) G)) ≫
        (((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map
          (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G)))).hom _ = 0
      rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
    have h3 : ((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map (b.1 - b'.1) = 0 := by
      rw [Functor.map_sub, sub_eq_zero]
      exact stalk_unitSh_hom_ext Λ _ (sub_eq_zero.1 h2)
    rw [hx] at h3
    exact Subtype.ext (sub_eq_zero.1 (R1_hom_eq_zero k G _ h3))
  calc s.card = Nat.card s := (Nat.card_eq_finsetCard s).symm
    _ ≤ Nat.card T := Nat.card_le_card_of_injective f hinj

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPi1Geo_Fm =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞`

Given a ring isomorphism `ι : K_U ≃ K_U^{F_q}` (`maxUnram A K ≃+* maxUnram R_fin 𝔽_q(T)`) carrying the chart
algebra at `∞` into `R_∞`-integral elements (`hgen`) and `s ↦ s(1/T)` on `𝔽_q[u]` (`hev`), `fMap` maps the
`K`-pro-chart `proChart A K k[X]` into the `𝔽_q`-pro-chart at `∞`; **`primeInf`** (`locIdeal` of the chart
prime `P_∞`) is a boundary prime of `𝔽_q(T)` and, for `r` compatible with `ι`, **`mem_inertia_primeInf_iff`**:
`r σ ∈ I(primeInf) ↔ σ ∈ I(P_∞)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j (P1.infPt k) (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]
  (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (algebraMap (Polynomial k) (maxUnram A K) a)))
  (hev : ∀ s : Fq[X], ι (algebraMap (Polynomial k) (maxUnram A K) (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

/-- The map of pro-charts `x ↦ ι x`. -/
def fMap : proChart A K (Polynomial k) →+* BInf Fq where
  toFun c := ⟨ι c, isIntegral_iota K Fq ι hgen c⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' x y := Subtype.ext (map_mul ι (x : maxUnram A K) y)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' x y := Subtype.ext (map_add ι (x : maxUnram A K) y)

theorem coe_fMap (c : proChart A K (Polynomial k)) : ((fMap K Fq ι hgen c : BInf Fq) : MF Fq) = ι c := rfl

theorem fMap_injective : Function.Injective (fMap K Fq ι hgen) := fun a b h =>
  Subtype.ext (ι.injective (congrArg Subtype.val h))

include hev in
theorem hloc_fMap (b : BInf Fq) :
    ∃ s ∈ SmInf K, ∃ y : proChart A K (Polynomial k), fMap K Fq ι hgen s * b = fMap K Fq ι hgen y := by
  obtain ⟨s, hs, p, hp, hpw⟩ := exists_den_mul Fq b
  set w := algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s) * (b : MF Fq) with hw
  have hcomp : (ι.symm.toRingHom).comp ((algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq)).comp (phiR Fq)) =
      (algebraMap (Polynomial k) (maxUnram A K)).comp (mapRingHom (algebraMap Fq k)) := by
    refine RingHom.ext fun t => ?_
    show ι.symm (algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq t)) = _
    rw [← hev, RingEquiv.symm_apply_apply]
    rfl
  have hy : IsIntegral (Polynomial k) (ι.symm w) := by
    refine ⟨p.map (mapRingHom (algebraMap Fq k)), hp.map _, ?_⟩
    rw [eval₂_map, ← hcomp]
    have key := (hom_eval₂ p ((algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq)).comp (phiR Fq)) ι.symm.toRingHom w).symm
    rw [hpw, map_zero] at key
    exact key
  refine ⟨algebraMap (Polynomial k) _ (s.map (algebraMap Fq k)), ⟨_, ?_, rfl⟩, ⟨ι.symm w, hy⟩, ?_⟩
  · show (s.map (algebraMap Fq k)).coeff 0 ≠ 0
    rw [coeff_map]
    exact (_root_.map_ne_zero _).2 hs
  · apply Subtype.ext
    show ι (algebraMap (Polynomial k) (maxUnram A K) (s.map (algebraMap Fq k))) * (b : MF Fq) = ι (ι.symm w)
    rw [hev, RingEquiv.apply_symm_apply]

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1_FunB =====
section

/-!
# S4-EtPi1, O8 (part 2): functoriality of `π₁`

`A → A'`, `K → K'` compatible, `ι : K̄ →ₐ[K] K̄'`.

* `jι : K_U(A) →ₐ[K] K_U(A')` (`map_mem_maxUnram`);
* `pi1Fun ι : π₁(A') →* π₁(A)`, `σ ↦ σ|_{K_U(A)}` (restriction to the normal subextension `jι(K_U(A))`),
  characterized by `jι (pi1Fun ι σ y) = σ (jι y)` (`pi1Fun_apply`, `pi1Fun_eq_iff`);
* `pi1Fun_continuous`; `pi1Fun_mem_pi1geo` (geometric to geometric); `pi1Fun_isFrobLift` (Frobenius lifts to
  Frobenius lifts); `pi1Fun_comp` (composition along `A → A' → A''`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open GalCover CurveCoh

noncomputable section

section FunB

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K]
  [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K'] [Algebra A A'] [Algebra A K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K')

/-- `ι` restricted to `K_U(A) → K_U(A')`. -/
def jι : maxUnram A K →ₐ[K] maxUnram A' K' where
  toFun y := ⟨ι y, map_mem_maxUnram ι y.2⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' x y := Subtype.ext (map_mul ι (x : AlgebraicClosure K) y)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' x y := Subtype.ext (map_add ι (x : AlgebraicClosure K) y)
  commutes' c := Subtype.ext (ι.commutes c)

theorem jι_coe (y : maxUnram A K) : ((jι (A' := A') ι y : maxUnram A' K') : AlgebraicClosure K') = ι y := rfl

theorem jι_injective : Function.Injective (jι (A := A) (A' := A') ι) := fun _ _ h =>
  Subtype.ext (RingHom.injective (ι : AlgebraicClosure K →+* AlgebraicClosure K') (congrArg Subtype.val h))

/-- **Functoriality of `π₁`**: `π₁(A') → π₁(A)`. -/
def pi1Fun : Pi1 A' K' →* Pi1 A K :=
  letI : Algebra (maxUnram A K) (maxUnram A' K') := (jι ι).toRingHom.toAlgebra
  haveI : IsScalarTower K (maxUnram A K) (maxUnram A' K') := IsScalarTower.of_algHom (jι ι)
  (AlgEquiv.restrictNormalHom (maxUnram A K)).comp
    (MonoidHom.mk' (fun σ : Pi1 A' K' => σ.restrictScalars K) (fun _ _ => AlgEquiv.ext fun _ => rfl))

end FunB

section Comp

end Comp

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_FmP =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`

`Fm` with the chart algebra at `∞` of `Inert.inertP1` (the base map `iotaP1 j ∞`, as `chartM`) in place of
instance variables: **`isBdryPrime_primeP1`** and **`mem_inertP1_inf_iff`**:
`σ ∈ inertP1 K j ∞ ↔ r σ ∈ I(primeP1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]

/-- The chart algebra at `∞`, `k[X] → K → K_U` (`X ↦ ι_∞(X)`), as in `Inert.inertP1`. -/
def chartM : Polynomial k →+* maxUnram A K :=
  (algebraMap K (maxUnram A K)).comp ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j (P1.infPt k)))

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm1 =====
section

/-!
# S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`

The concrete field identification **`iotaR : maxUnram k[X] FK ≃+* maxUnram R_fin 𝔽_q(T)`** (`iotaA1`
followed by `maxUnram 𝔽_q[X] = maxUnram R_fin`), the matching **`rA1 σ = pi1Congr (cmpA1 σ)`** with
`hrA1 : iotaR (σ y) = rA1 σ (iotaR y)`, the chart hypotheses `hevA` (`s ↦ s(1/T)`) and `hgenA`, and the
resulting boundary prime **`primeA1`** of `𝔽_q(T)` with **`mem_inertP1_A1_iff`**:
`σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem chartM_apply (a : k[X]) : chartM FK (chartA1 k) a = algebraMap FK (maxUnram k[X] FK)
    ((GenBr.fracIso k[X] FK).symm (iotaP1 (chartA1 k) (P1.infPt k) a)) := rfl

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_TrK =====
section

/-!
# S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`

* `repEquiv ρ g`: `ρ g` as a linear equivalence;
* `PP_tInf_comap`: `PP(t∞)` lies over `t∞`;
* `exists_inj_conj`: `H¹(stab Q) ↪ H¹(II(t∞))` (conjugation by `g` with `g Q = PP`);
* `exists_inj_gen`: `H¹(II, (j∞* G|U∞)_η̄) ↪ H¹(II, ρ_G ∘ ψ∞)` (`GenTr.genIso`);
* `exists_inj_inf`: `H¹(II, ρ ∘ ψ∞) ↪ H¹(I∞, ρ)` (`inf_desc`);
* `exists_inj_bd`: `H¹(I∞, ρ) ↪ H1K ρ ⊤ I` (one boundary point);
* **`exists_inj_K`**: the composite.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Gen

end Gen

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **Conjugation step**: `H¹(stab Q, M) ↪ H¹(II(t∞), M)` for `Q` over `t∞`. -/
theorem exists_inj_conj (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime]
    (hQt : OverInf k Q) {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Gal (GenBr.genPt k[X])) M) :
    ∃ F : H1 ρ (stabQ k[X] Q) → H1 ρ (GenPt.II k[X] (tInf k)), Function.Injective F := by
  obtain ⟨g, hg⟩ := exists_conj k[X] (GenPt.PP k[X] (tInf k)) Q (hQt.trans (PP_tInf_comap k).symm)
  let e : stabQ k[X] Q ≃* GenPt.II k[X] (tInf k) :=
    (conjE g hg).trans (MulEquiv.subgroupCongr (II_eq_stabQ k[X] (tInf k)).symm)
  have he : Continuous e.symm := by
    show Continuous (fun x => (conjE g hg).symm ((MulEquiv.subgroupCongr (II_eq_stabQ k[X] (tInf k)).symm).symm x))
    exact (continuous_conjE_symm g hg).comp (continuous_subtype_val.subtype_mk _)
  have hT : ∀ (σ : stabQ k[X] Q) (m : M), repEquiv ρ g (ρ σ m) = ρ (e σ) (repEquiv ρ g m) := by
    intro σ m
    have h1 : ((e σ : GenPt.II k[X] (tInf k)) : Gal (GenBr.genPt k[X])) = g * σ * g⁻¹ := conjE_apply g hg σ
    rw [repEquiv_apply, repEquiv_apply, h1, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel_right]
  exact exists_inj_H1 _ _ _ _ e (repEquiv ρ g) hT (exists_z1_of_equiv _ _ _ _ e he _ hT)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImA =====
section

/-!
# S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`.
* `card_range_eq_quot`: a generic counting lemma for abelian groups (all the quotient algebra happens here, so the
  kernel never unfolds the `Ext` group structure);
* `flatU` is a bijection `Γ(X, j_* F) ≃ Γ(U, F)`;
* `dUf G a := δ_U (flatU a) ∈ Ext¹(Λ_U, G)`, additive (`dUf_add`). `EtH2C_ImB`: onto, kernel; `EtH2C_ImC`:
  `card_im_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem dUf_add (G : EtSh Λ U) (a b : unitSh Λ X ⟶ (push j Λ).obj (LerayG.Qt G)) :
    dUf j G (a + b) = dUf j G a + dUf j G b := by
  unfold dUf
  rw [flatU_add, Ext.mk₀_add, Ext.add_comp]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_EpiC =====
section

/-!
# S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi

`epi_toConst`: for `F` lisse on `Spec A` and `φ : F ⟶ N_X` (constant, `N` finite) with `φ_η̄` onto, `φ` is an
epimorphism (`F ≅ F_V` and `N_X ≅ F_{triv}` over one Galois cover, `FV_full`, `epi_FVMap_of_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

include K in
/-- **A map from a lisse sheaf to a finite constant sheaf, onto on the generic stalk, is an epimorphism.** -/
theorem epi_toConst {F : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (N : ModuleCat.{0} Λ)
    [Module.Finite Λ N] (φ : F ⟶ constSh Λ (Spec (CommRingCat.of A)) N)
    (hs : Function.Surjective (((geomPtAt (genPt A)).stalkF Λ).map φ).hom) : Epi φ := by
  obtain ⟨L, hL, ρ, -, ⟨E1⟩⟩ := EssSurj.essSurj A K F hF
  have : Module.Finite Λ (stalk Λ F (genPt A)) := hF.finite_stalkF _
  obtain ⟨E2⟩ := nonempty_const_iso_FV A K L hL N
  have hψ : Function.Surjective (((geomPtAt (genPt A)).stalkF Λ).map (E1.inv ≫ φ ≫ E2.hom)).hom := by
    rw [Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.coe_comp,
      LinearMap.coe_comp]
    exact ((iso_hom_surj (((geomPtAt (genPt A)).stalkF Λ).mapIso E2)).comp hs).comp
      (iso_hom_surj (((geomPtAt (genPt A)).stalkF Λ).mapIso E1.symm))
  have hepi := epi_FVMap_of_surjective Λ ρ _ _ (genMap_equivariant A K L hL Λ ρ _ (E1.inv ≫ φ ≫ E2.hom))
    (genMap_surjective_of_stalk A K L hL ρ _ _ hψ)
  rw [FV_full] at hepi
  have hq : φ = E1.hom ≫ (E1.inv ≫ φ ≫ E2.hom) ≫ E2.inv := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hq]
  infer_instance

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_H2KCj =====
section

/-!
# S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family

* For `γ : S → Γ` and families with `g ∈ J s ↔ γ_s⁻¹ g γ_s ∈ I s` on `Γ`: `cnjS` (`Γ ⊓ J s → Γ ⊓ I s`),
  `z1Cnj` (`c ↦ (h ↦ ρ γ_s (c (γ_s⁻¹ h γ_s)))`), `cnjP` (`(c, b) ↦ (c, ρ γ_s b_s - c γ_s)`), `piCnj_cx1` and
  **`h2KCnj : H2K ρ Γ I →ₗ H2K ρ Γ J`**, **`h2KCnj_bijective`**.
* For `σ : S' ≃ S`: **`h2KRe : H2K ρ Γ (I ∘ σ) ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

section Cnj

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}

variable (γ : S → Γ) (I J : S → Subgroup G)
  (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)

theorem z1Cnj_apply (s : S) (c : Z1 ρ (Γ ⊓ I s)) (h : (Γ ⊓ J s : Subgroup G)) :
    (z1Cnj ρ Γ γ I J hJ s c : (Γ ⊓ J s : Subgroup G) → M) h =
      ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s h)) := rfl

variable (hρ : IsOpen (ρ.ker : Set G))

theorem piCnj_cx1 (p : Z1 ρ Γ × (S → M)) :
    piCnj ρ Γ γ I J hJ (cx1 ρ Γ I hρ p) = cx1 ρ Γ J hρ (cnjP ρ Γ γ p) := by
  funext s
  refine Subtype.ext (funext fun h => ?_)
  rw [piCnj_apply, z1Cnj_apply, cx1_apply, cx1_apply]
  have hc := cocycle_conj ρ Γ p.1.2 (γ s) ⟨h, (Subgroup.mem_inf.1 h.2).1⟩
  have e1 : ((⟨(cnjS Γ γ I J hJ s h : G), (Subgroup.mem_inf.1 (cnjS Γ γ I J hJ s h).2).1⟩ : Γ)) =
      (γ s)⁻¹ * ⟨h, (Subgroup.mem_inf.1 h.2).1⟩ * γ s := rfl
  rw [e1, map_sub, hc, map_sub, rho_cnjS]
  show _ = (p.1 : Γ → M) _ - (ρ h (ρ (γ s) (p.2 s) - (p.1 : Γ → M) (γ s)) - (ρ (γ s) (p.2 s) - (p.1 : Γ → M) (γ s)))
  rw [map_sub]
  abel

theorem piCnj_range_le : (LinearMap.range (cx1 ρ Γ I hρ)).map (piCnj ρ Γ γ I J hJ) ≤
    LinearMap.range (cx1 ρ Γ J hρ) := by
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact ⟨cnjP ρ Γ γ p, (piCnj_cx1 ρ Γ γ I J hJ hρ p).symm⟩

/-- **`H2K` under conjugation of the inertia family.** -/
def h2KCnj : H2K ρ Γ I hρ →ₗ[k] H2K ρ Γ J hρ :=
  (LinearMap.range (cx1 ρ Γ I hρ)).mapQ (LinearMap.range (cx1 ρ Γ J hρ)) (piCnj ρ Γ γ I J hJ)
    (Submodule.map_le_iff_le_comap.1 (piCnj_range_le ρ Γ γ I J hJ hρ))

end Cnj

section Re

end Re

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImB =====
section

/-!
# S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`

* `dUf_surj`: every class is `δ_U` of a section of `Q` (`I` injective), lifted along `flatU`;
* `dUf_eq_zero`: `dUf a = 0` implies `a` factors through `image(j_* I → j_* Q)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem dUf_surj (G : EtSh Λ U) (e : Ext (unitSh Λ U) G 1) : ∃ a, dUf j G a = e := by
  obtain ⟨x₃, hx⟩ := Ext.covariant_sequence_exact₁ (hS := injPres_shortExact G) (x₁ := e)
    (hx₁ := Ext.eq_zero_of_injective _) (hn₀ := zero_add 1)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₃
  obtain ⟨a, rfl⟩ := flatU_surjective j _ s
  exact ⟨a, hx⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Qt =====
section

/-!
# S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants

For `G` lisse on `A¹_k`, `N_G := (G_η̄)_{π₁}` (`coinvG`, the coinvariants of `fibRep G`). `qG` is the unique
sheaf map `G ⟶ N_G` (constant sheaf) whose generic stalk map is `G_η̄ ↠ N_G` (`qG_stalk`; `EssSurj.full`).
**`epi_qG`**: `q_G` is an epimorphism (`epi_toConst`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (k : Type) [Field k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ : Type} [CommRing Λ]

/-- **`q_G` is an epimorphism** (`epi_toConst`). -/
theorem epi_qG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : Epi (qG k FK G hG) := by
  have := finite_coinvG k FK G hG
  refine epi_toConst k[X] FK hG (coinvG k FK G hG) (qG k FK G hG) ?_
  rw [qG_stalk]
  exact qStalk_surjective k FK G hG

end RamanujanPetersson.EtH2C

end

end


