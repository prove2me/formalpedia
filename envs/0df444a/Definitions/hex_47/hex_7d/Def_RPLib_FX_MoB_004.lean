-- Prove2me | Definitions.hex_47.hex_7d.Def_RPLib_FX_MoB_004
-- name    : RPLib_FX_MoB_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:33:56.406244+00:00
-- url     : https://prove2.me/theorems/477d7d30-21bb-5e4e-a503-37c508d94a59
-- title:
--   Katz's fourth-moment reduction, library file 004
-- statement:
--   File 004 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_ChAmb`: S4-EtCompact, part 7: closed change of ambient (E0Probe P2d)
--   * `S4.Def_RP_EtPBC_C2_DimC`: S4-EtPBC-C2, part 13: the dimension bound for curves inside a compactification (P3-DIM-CURVE)
--   * `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
--   * `S4.Def_RP_MomentB_Lat`: S4-MomentB, part 1: the LATTICE BOUND
--   * `S4.Def_RP_MomentB_Crd`: S4-MomentB, part 6c: from an order bound to a rank bound (lattice bound, order form)
--   * `S4.Def_RP_MomentB_Tb`: S4-MomentB, item 6b (B5): counting `H²_c ⊗ H²_c`
--   * `S4.Def_RP_MomentB_Lfk`: S4-MomentB, item 7 link: field coinvariants are bounded by the lattice coinvariants
--   * `S4.Def_RP_MomentB_Slk`: S4-MomentB, item 7 with slack: `M4 ≤ k` from `|(End (End T_Λ))_Γ| ≤ |O/𝔪|^(k n + c)`, `c < n`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_09.hex_ec.Def_RPLib_FX_EtPBCC3_009

/-!
# Katz's fourth-moment bound, library file 004

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_ChAmb`: S4-EtCompact, part 7: closed change of ambient (E0Probe P2d)
* `S4.Def_RP_EtPBC_C2_DimC`: S4-EtPBC-C2, part 13: the dimension bound for curves inside a compactification (P3-DIM-CURVE)
* `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
* `S4.Def_RP_MomentB_Lat`: S4-MomentB, part 1: the LATTICE BOUND
* `S4.Def_RP_MomentB_Crd`: S4-MomentB, part 6c: from an order bound to a rank bound (lattice bound, order form)
* `S4.Def_RP_MomentB_Tb`: S4-MomentB, item 6b (B5): counting `H²_c ⊗ H²_c`
* `S4.Def_RP_MomentB_Lfk`: S4-MomentB, item 7 link: field coinvariants are bounded by the lattice coinvariants
* `S4.Def_RP_MomentB_Slk`: S4-MomentB, item 7 with slack: `M4 ≤ k` from `|(End (End T_Λ))_Γ| ≤ |O/𝔪|^(k n + c)`, `c < n`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_ChAmb =====
section

/-!
# S4-EtCompact, part 7: closed change of ambient (E0Probe P2d)

For a closed immersion `i : Z ⟶ X` and opens `W, V` of `X`, cutting commutes with `i_*`:
`cutWV W V (i_* G) ≅ i_* (cutWV (i⁻¹W) (i⁻¹V) G)` (checked on the covering family of geometric
points `cutPts i`). Hence compactly supported cohomology of `i⁻¹(W ∩ Vᶜ)` may be computed in the
ambient `X`: `H^n_c(X; W, V; i_* G) ≃ H^n_c(Z; i⁻¹W, i⁻¹V; G)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Family

end Family

theorem isIso_of_isZero' {C : Type*} [Category C] {A B : C} (f : A ⟶ B) (hA : IsZero A)
    (hB : IsZero B) : IsIso f :=
  ⟨⟨hB.to_ A, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

section ChAmb

end ChAmb

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C2_DimC =====
section

/-! # S4-EtPBC-C2, part 13: the dimension bound for curves inside a compactification (P3-DIM-CURVE)

**`Cpt.hc_add_three_eq_zero_curve`**: `H^(n+3)_c(S, F) = 0` for every compactification `c`, every `S ⊆ X` whose
image in `c.Z` lies in a closed subscheme `ψ : Y ⟶ c.Z` that embeds into `P¹_k` (e.g. `Y = P¹`, the closure of
a line), and every `F`. Support argument (**`isIso_unit_lshCut`**): `j_! F_S` is supported on `ψ(Y)`, so the unit
`j_! F_S ⟶ ψ_* ψ^* j_! F_S` is an isomorphism (checked on the covering family **`supPts`**); then `closedH`
along `c.i`, `ψ` and `ι` and S4-EtCompact's `P1.H_add_three_eq_zero_all`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

section Support

variable (Λ : Type u) [CommRing Λ] {X Z Y : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j]
  (ψ : Y ⟶ Z) [IsClosedImmersion ψ]

/-- Covering family of `Z`: the points of `Y` (through `ψ`), the points of `X` off `ψ(Y)` (through `j`), and the
remaining points of `Z`. -/
def supPts : Y ⊕ {x : X // j x ∉ Set.range ψ} ⊕ {z : Z // z ∉ Set.range ψ ∧ z ∉ Set.range j} → GeomPt Z
  | Sum.inl y => (geomPtAt y).map ψ
  | Sum.inr (Sum.inl x) => (geomPtAt x.1).map j
  | Sum.inr (Sum.inr z) => geomPtAt z.1

theorem supPts_cover : ⋃ k, Set.range (supPts j ψ k).pt = Set.univ := by
  refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ?_
  have key : ∀ k, (supPts j ψ k).center ∈ Set.range (supPts j ψ k).pt := fun k => ⟨default, rfl⟩
  by_cases h1 : z ∈ Set.range ψ
  · obtain ⟨y, rfl⟩ := h1
    refine ⟨Sum.inl y, ?_⟩
    have h := key (Sum.inl y)
    rwa [show (supPts j ψ (Sum.inl y)).center = ψ y from
      (center_map' ψ (geomPtAt y)).trans (congrArg ψ (center_geomPtAt y))] at h
  · by_cases h2 : z ∈ Set.range j
    · obtain ⟨x, rfl⟩ := h2
      refine ⟨Sum.inr (Sum.inl ⟨x, h1⟩), ?_⟩
      have h := key (Sum.inr (Sum.inl ⟨x, h1⟩))
      rwa [show (supPts j ψ (Sum.inr (Sum.inl ⟨x, h1⟩))).center = j x from
        (center_map' j (geomPtAt x)).trans (congrArg j (center_geomPtAt x))] at h
    · refine ⟨Sum.inr (Sum.inr ⟨z, h1, h2⟩), ?_⟩
      have h := key (Sum.inr (Sum.inr ⟨z, h1, h2⟩))
      rwa [show (supPts j ψ (Sum.inr (Sum.inr ⟨z, h1, h2⟩))).center = z from center_geomPtAt z] at h

/-- **Support**: if `j(S) ⊆ ψ(Y)`, the unit `j_! F_S ⟶ ψ_* ψ^* j_! F_S` is an isomorphism. -/
theorem isIso_unit_lshCut (S : Set X) (hS : ∀ x ∈ S, j x ∈ Set.range ψ) (F : EtSh Λ X) :
    IsIso ((pullAdj ψ Λ).unit.app ((lsh j Λ).obj (cut Λ S F))) := by
  refine isIso_of_family (supPts j ψ) (supPts_cover j ψ) _ fun k => ?_
  rcases k with y | ⟨x, hx⟩ | ⟨z, hz1, hz2⟩
  · exact isIso_closed_stalk_unit Λ ψ (geomPtAt y) _
  · refine isIso_of_isZero' _ ?_ ?_
    · have hxS : (geomPtAt x).center ∉ S := by
        rw [center_geomPtAt]; exact fun h => hx (hS x h)
      exact (isZero_stalk_cut (Λ := Λ) S F (geomPtAt x) hxS).of_iso
        ((lshStalkIso (j := j) (Λ := Λ) (geomPtAt x)).app _)
    · refine push_stalk_isZero_of_not_mem (Λ := Λ) (i := ψ) _ ?_ _
      show ((geomPtAt x).map j).center ∉ _
      rw [center_map', center_geomPtAt]; exact hx
  · refine isIso_of_isZero' _ ?_ ?_
    · refine lsh_stalk_isZero (j := j) (Λ := Λ) _ ?_ _
      rw [show (supPts j ψ (Sum.inr (Sum.inr ⟨z, hz1, hz2⟩))).center = z from center_geomPtAt z]; exact hz2
    · refine push_stalk_isZero_of_not_mem (Λ := Λ) (i := ψ) _ ?_ _
      rw [show (supPts j ψ (Sum.inr (Sum.inr ⟨z, hz1, hz2⟩))).center = z from center_geomPtAt z]; exact hz1

end Support

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]
  (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- **Dimension bound for curves**: `H^(n+3)_c(S, F) = 0` when `c.j(S)` lies in a closed subscheme `ψ : Y ⟶ c.Z`
with a closed immersion `ι : Y ⟶ P¹_k` (e.g. the closure `P¹` of a line). -/
theorem Cpt.hc_add_three_eq_zero_curve {X B Y : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (ψ : Y ⟶ c.Z)
    [IsClosedImmersion ψ] (ι : Y ⟶ P1 k) [IsClosedImmersion ι] (S : Set X)
    (hS : ∀ x ∈ S, c.j x ∈ Set.range ψ) (F : EtSh Λ X) (n : ℕ) (e : c.Hc Λ S F (n + 3)) : e = 0 := by
  have := isIso_unit_lshCut Λ c.j ψ S hS F
  let E : c.Hc Λ S F (n + 3) ≃+ H Λ ((push ι Λ).obj ((pull ψ Λ).obj ((lsh c.j Λ).obj (cut Λ S F)))) (n + 3) :=
    (closedH Λ c.i _ (n + 3)).trans ((Hiso Λ (asIso ((pullAdj ψ Λ).unit.app ((lsh c.j Λ).obj (cut Λ S F))))
      (n + 3)).trans ((closedH Λ ψ _ (n + 3)).trans (closedH Λ ι _ (n + 3)).symm))
  exact E.injective ((P1.H_add_three_eq_zero_all k l hl m hΛ _ n _).trans (map_zero E).symm)

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C2_DiagL =====
section

/-! # S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)

The diagonal **`diagA K n : A¹ ⟶ A^n`** (the line `x₁ = ⋯ = xₙ` of `A^n`; for `n = 4` the line `L` of
S4-MomentB) and its closure **`diagZ K n : P¹ ⟶ (An.cpt K n).Z`** in `(P¹)^n`, with the square
**`diagA_j`** (`diagA ≫ j = chartA1 ≫ diagZ`) and **`isClosedImmersion_diagZ`** (a section of the first
projection). Hence **`An.hc_add_three_eq_zero_diag`**: `H^(q+3)_c(S, F) = 0` on `A^(n+1)` for every `S` inside the
diagonal line and every `F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

section Prod

end Prod

variable (K : Type u) [Field K]

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]
  (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- `Cpt.hc_add_three_eq_zero_curve` with the closed-immersion hypotheses as explicit arguments. -/
theorem hc_curve_of {X B Y : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (ψ : Y ⟶ c.Z) (hψ : IsClosedImmersion ψ)
    (ι : Y ⟶ P1 k) (hι : IsClosedImmersion ι) (S : Set X) (hS : ∀ x ∈ S, c.j x ∈ Set.range ψ)
    (F : EtSh Λ X) (n : ℕ) (e : c.Hc Λ S F (n + 3)) : e = 0 :=
  Cpt.hc_add_three_eq_zero_curve k l hl m hΛ c ψ ι S hS F n e

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_MomentB_Lat =====
section

/-!
# S4-MomentB, part 1: the LATTICE BOUND

For a finitely generated module `M` over a discrete valuation ring `R` (in the application
`M = T_(π₁geo)`, the geometric coinvariants of the `O_λ`-lattice `T`), and every `n`,
`n * rank_R M ≤ length_R (M / 𝔪^n M)`.

Since coinvariants are right exact, `(T/λ^n)_(π₁geo) = M / λ^n M`, so this is the bound
`rank_O T_(π₁geo) ≤ length((T/λ^n)_(π₁geo)) / n` of decision R27.

* `finrank_quotient_torsion`: `M ⧸ torsion` has the rank of `M`.
* `lattice_bound`: the bound above (in `ℕ∞`).
* `lattice_bound_nat`: the same with a finite length `ℓ` given as a natural number.
-/

set_option autoImplicit false

namespace RamanujanPetersson.MomentB

open Module IsLocalRing Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

omit [IsDiscreteValuationRing R] [Module.Finite R M] in
theorem finrank_quotient_torsion : finrank R (M ⧸ torsion R M) = finrank R M := by
  have h := rank_quotient_add_rank_of_isDomain (torsion R M)
  have h0 : Module.rank R (torsion R M) = 0 :=
    Module.rank_eq_zero_iff_isTorsion.mpr Submodule.torsion_isTorsion
  rw [h0, add_zero] at h
  unfold Module.finrank
  rw [h]

/-- The surjection `M → (R ⧸ 𝔪^n)^r`, `r = rank M`, through the free quotient `M ⧸ torsion`. -/
noncomputable def latMap (n : ℕ) :
    M →ₗ[R] (Fin (finrank R (M ⧸ torsion R M)) → R ⧸ maximalIdeal R ^ n) :=
  (LinearMap.pi fun i => (maximalIdeal R ^ n).mkQ ∘ₗ
    (Module.finBasis R (M ⧸ torsion R M)).coord i) ∘ₗ (torsion R M).mkQ

theorem latMap_surjective (n : ℕ) : Function.Surjective (latMap (R := R) (M := M) n) := by
  intro f
  choose g hg using fun i => Submodule.mkQ_surjective (maximalIdeal R ^ n) (f i)
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (torsion R M)
    ((Module.finBasis R (M ⧸ torsion R M)).equivFun.symm g)
  refine ⟨x, ?_⟩
  funext i
  show (maximalIdeal R ^ n).mkQ
      ((Module.finBasis R (M ⧸ torsion R M)).coord i ((torsion R M).mkQ x)) = f i
  rw [hx, Basis.coord_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, hg]

theorem smul_top_le_ker_latMap (n : ℕ) :
    (maximalIdeal R ^ n) • (⊤ : Submodule R M) ≤ LinearMap.ker (latMap (R := R) (M := M) n) := by
  rw [Submodule.smul_le]
  intro a ha m _
  rw [LinearMap.mem_ker, map_smul]
  funext i
  simp only [Pi.smul_apply, Pi.zero_apply, latMap, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.pi_apply, Submodule.mkQ_apply]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ ha

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Crd =====
section

/-!
# S4-MomentB, part 6c: from an order bound to a rank bound (lattice bound, order form)

The upper bound of `Def_RP_MomentB_Upb` is a bound on the ORDER of `H^4_c(A^2, E_n)`. For a lattice
`T` (a finitely generated module over a DVR `R` with finite residue field of order `q`) the lattice
bound in order form reads `q^(n · rank T) ≤ |T ⧸ 𝔪^n T|`; so `|T ⧸ 𝔪^n T| ≤ q^(k n)` for one
`n > 0` forces `rank T ≤ k` (this is how `M4 ≤ 2 (3)` over `E_λ` follows from `length ≤ 2n (3n)`).

* `card_quot_maxPow`: `|R ⧸ 𝔪^n| = |R ⧸ 𝔪|^n`;
* `card_pow_le`: `|R ⧸ 𝔪|^(n · rank M) ≤ |M ⧸ 𝔪^n M|` (if the latter is finite);
* `finrank_le_of_card_le`: `|M ⧸ 𝔪^n M| ≤ |R ⧸ 𝔪|^(k n)`, `n > 0` ⇒ `rank M ≤ k`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.MomentB

open Module IsLocalRing Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

omit [Module.Finite R M] in
theorem card_quot_maxPow (n : ℕ) :
    Nat.card (R ⧸ maximalIdeal R ^ n) = Nat.card (R ⧸ maximalIdeal R) ^ n := by
  have h := _root_.cardQuot_pow_of_prime (S := R) (P := maximalIdeal R)
    (IsDiscreteValuationRing.not_a_field R) (i := n)
  rwa [cardQuot_apply, cardQuot_apply] at h

/-- **Lattice bound, order form.** -/
theorem card_pow_le (n : ℕ) [Finite (M ⧸ (maximalIdeal R ^ n) • (⊤ : Submodule R M))] :
    Nat.card (R ⧸ maximalIdeal R) ^ (n * finrank R M) ≤
      Nat.card (M ⧸ (maximalIdeal R ^ n) • (⊤ : Submodule R M)) := by
  have hs : Function.Surjective
      (((maximalIdeal R ^ n) • (⊤ : Submodule R M)).liftQ (latMap (R := R) (M := M) n)
        (smul_top_le_ker_latMap n)) := by
    intro f
    obtain ⟨x, hx⟩ := latMap_surjective (R := R) (M := M) n f
    exact ⟨Submodule.Quotient.mk x, by simpa using hx⟩
  have h := Nat.card_le_card_of_surjective _ hs
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    finrank_quotient_torsion, card_quot_maxPow, ← pow_mul] at h
  exact h

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Tb =====
section

/-!
# S4-MomentB, item 6b (B5): counting `H²_c ⊗ H²_c`

* `card_ker_le_of_surj`: `|A| ≤ |R| · Q` and `f : A ↠ R` give `|ker f| ≤ Q`;
* **`card_tensor_trace_le`**: `|A ⊗ B| ≤ |R| · (Q · Q · Q^Q)` for `A, B` with surjections to `R` and `|A|, |B| ≤ |R| · Q`;
* `card_eq_pow_of_level`: `Λ = O ⧸ 𝔪^n` (through `algebraMap`) has `|Λ| = |O ⧸ 𝔪|^n`.
-/

set_option autoImplicit false

open TensorProduct IsLocalRing

noncomputable section

namespace RamanujanPetersson.MomentB

/-- `Λ = O ⧸ 𝔪^n` through `algebraMap` has `|Λ| = |O ⧸ 𝔪|^n`. -/
theorem card_eq_pow_of_level {O Λ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing Λ]
    [Algebra O Λ] (hsur : Function.Surjective (algebraMap O Λ)) {n : ℕ}
    (hkill : ∀ a ∈ maximalIdeal O ^ n, algebraMap O Λ a = 0)
    (hker : ∀ a, algebraMap O Λ a = 0 → a ∈ maximalIdeal O ^ n) :
    Nat.card Λ = Nat.card (O ⧸ maximalIdeal O) ^ n := by
  have hk : RingHom.ker (algebraMap O Λ) = maximalIdeal O ^ n := by
    ext a; exact ⟨hker a, hkill a⟩
  rw [← card_quot_maxPow n, ← hk]
  exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsur).toEquiv.symm

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Lfk =====
section

/-!
# S4-MomentB, item 7 link: field coinvariants are bounded by the lattice coinvariants

Let `O` be a domain with fraction field `K`, `MO` a finite `O`-module with a
representation `ρO`, `MK` a finite-dimensional `K`-space with a representation `ρK`, and
`ι : MO → MK` an `O`-linear intertwining map whose image spans `MK` over `K` (in the
application `End (End T) → End (End V)`, `V = T ⊗ K`). Then
`finrank K (Coinvariants ρK) ≤ finrank O (Coinvariants ρO)`.

* `finrank_le_of_span`: `finrank K MK ≤ finrank O MO` for `f : MO →ₗ[O] MK` with `K`-spanning image.
* `finrank_coinv_le_of_lattice`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.MomentB

open Module Representation

variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]

theorem finrank_le_of_span {MO MK : Type*} [AddCommGroup MO] [Module O MO] [Module.Finite O MO]
    [AddCommGroup MK] [Module K MK] [Module O MK] [IsScalarTower O K MK] [FiniteDimensional K MK]
    (f : MO →ₗ[O] MK) (hspan : Submodule.span K (Set.range f) = ⊤) :
    finrank K MK ≤ finrank O MO := by
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent K (Set.range f)
  have hfin : s.Finite := hli.setFinite
  have : Fintype s := hfin.fintype
  have hcard : finrank K MK = Fintype.card s := by
    rw [← finrank_top K MK, ← hspan, ← hsp, finrank_span_set_eq_card hli, Set.toFinset_card]
  choose y hy using fun x : s => hs x.2
  have hinj : Function.Injective fun r : O => r • (1 : K) := by
    intro a b h
    simp only [Algebra.smul_def, mul_one] at h
    exact IsFractionRing.injective O K h
  have hliO : LinearIndependent O ((↑) : s → MK) := hli.restrict_scalars hinj
  have hcomp : (f ∘ y) = ((↑) : s → MK) := funext hy
  have hy' : LinearIndependent O y := by
    rw [← hcomp] at hliO
    exact LinearIndependent.of_comp f hliO
  rw [hcard]
  exact hy'.fintype_card_le_finrank

theorem finrank_coinv_le_of_lattice {Γ : Type*} [Monoid Γ]
    {MO MK : Type*} [AddCommGroup MO] [Module O MO] [Module.Finite O MO]
    [AddCommGroup MK] [Module K MK] [Module O MK] [IsScalarTower O K MK] [FiniteDimensional K MK]
    (ρO : Representation O Γ MO) (ρK : Representation K Γ MK) (ι : MO →ₗ[O] MK)
    (hι : ∀ g x, ι (ρO g x) = ρK g (ι x)) (hspan : Submodule.span K (Set.range ι) = ⊤) :
    finrank K (Coinvariants ρK) ≤ finrank O (Coinvariants ρO) := by
  let q : MK →ₗ[O] MK ⧸ Coinvariants.ker ρK :=
    (Coinvariants.ker ρK).mkQ.restrictScalars O
  have hle : Coinvariants.ker ρO ≤ LinearMap.ker (q ∘ₗ ι) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.comp_apply, LinearMap.comp_apply,
      hι]
    show (Submodule.Quotient.mk (ρK g (ι x)) : MK ⧸ Coinvariants.ker ρK) -
      Submodule.Quotient.mk (ι x) = 0
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨(g, ι x), rfl⟩
  let f : Coinvariants ρO →ₗ[O] MK ⧸ Coinvariants.ker ρK :=
    (Coinvariants.ker ρO).liftQ (q ∘ₗ ι) hle
  have hspan' : Submodule.span K (Set.range f) = ⊤ := by
    have hr : Set.range f = (Coinvariants.ker ρK).mkQ '' Set.range ι := by
      ext z
      constructor
      · rintro ⟨c, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        exact ⟨ι x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨Submodule.Quotient.mk x, rfl⟩
    rw [hr, Submodule.span_image, hspan, Submodule.map_top, Submodule.range_mkQ]
  have h := finrank_le_of_span f hspan'
  exact h

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Slk =====
section

/-!
# S4-MomentB, item 7 with slack: `M4 ≤ k` from `|(End (End T_Λ))_Γ| ≤ |O/𝔪|^(k n + c)`, `c < n`

The finite-level bound may carry a constant (the torsion length `t` of the `O`-coinvariants, as in
`card_H2cEnd_le`, independent of `n`); one level `n > c` still gives `rank ≤ k`.

* `finrank_le_of_card_le_add`, `M4_le_of_card_coinv_red_add`, `M4_le_of_card_coinvEndEnd_add`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.MomentB

open Module Representation IsLocalRing

section Rank

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem finrank_le_of_card_le_add [Finite (R ⧸ maximalIdeal R)] {n k c : ℕ} (hc : c < n)
    [Finite (M ⧸ (maximalIdeal R ^ n) • (⊤ : Submodule R M))]
    (h : Nat.card (M ⧸ (maximalIdeal R ^ n) • (⊤ : Submodule R M)) ≤
      Nat.card (R ⧸ maximalIdeal R) ^ (k * n + c)) :
    finrank R M ≤ k := by
  have hq : 1 < Nat.card (R ⧸ maximalIdeal R) := by
    have : Nontrivial (R ⧸ maximalIdeal R) :=
      Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal R).ne_top
    exact Finite.one_lt_card
  have h2 := (card_pow_le (R := R) (M := M) n).trans h
  rw [Nat.pow_le_pow_iff_right hq] at h2
  by_contra hk
  have hk' : k + 1 ≤ finrank R M := Nat.lt_of_not_le hk
  have : n * (k + 1) ≤ n * finrank R M := Nat.mul_le_mul_left n hk'
  nlinarith

end Rank

end RamanujanPetersson.MomentB


end


