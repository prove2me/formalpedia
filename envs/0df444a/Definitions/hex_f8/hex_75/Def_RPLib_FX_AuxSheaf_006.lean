-- Prove2me | Definitions.hex_f8.hex_75.Def_RPLib_FX_AuxSheaf_006
-- name    : RPLib_FX_AuxSheaf_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:40:01.3539+00:00
-- url     : https://prove2.me/theorems/f8754c82-7b60-5b95-b02f-d0825083a7b5
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 006
-- statement:
--   File 006 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdCmp`: S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`
--   * `S4.Def_RP_EtCompact_BdHc`: S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks
--   * `S4.Def_RP_Swan_GlobS`: S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction
--   * `S4.Def_RP_Swan_Brk`: S4-Swan (K2), part 5: breaks, twists by characters, totally wild representations
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_EtLpsi_TensAut`: S4-EtLpsi, part 3: stalks of a tensor product are equivariant
--   * `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
--   * `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
--   * `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
--   * `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
--   * `S4.Def_RP_AuxSheaf_Tw`: S4-AuxSheaf L2a: twisting a `Λ`-representation by a character
--   * `S4.Def_RP_AuxSheaf_CntR`: S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`
--   * `S4.Def_RP_EtH2W_TwS`: S4-EtH2-W, phase 3 (TwS): towers of K-model local data (perfect residue fields)
--   * `S4.Def_RP_EtH2W_Tns`: S4-EtH2-W (f2), `Tns`: `F ⊗ L_ψ(f)` is totally wild at `∞` for `F` tame at `∞`
--   * `S4.Def_RP_AuxSheaf_TwFib`: S4-AuxSheaf L2i: the fibre representation of `F ⊗ L_ψ(f)` is `twistL (fibRep F) (lpsiChar f)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8e.hex_9b.Def_RPLib_FX_AuxSheaf_001
import Definitions.hex_3c.hex_cd.Def_RPLib_FX_AuxSheaf_002
import Definitions.hex_69.hex_e1.Def_RPLib_FX_AuxSheaf_003
import Definitions.hex_4a.hex_98.Def_RPLib_FX_AuxSheaf_004

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 006

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdCmp`: S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`
* `S4.Def_RP_EtCompact_BdHc`: S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks
* `S4.Def_RP_Swan_GlobS`: S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction
* `S4.Def_RP_Swan_Brk`: S4-Swan (K2), part 5: breaks, twists by characters, totally wild representations
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_EtLpsi_TensAut`: S4-EtLpsi, part 3: stalks of a tensor product are equivariant
* `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
* `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
* `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
* `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
* `S4.Def_RP_AuxSheaf_Tw`: S4-AuxSheaf L2a: twisting a `Λ`-representation by a character
* `S4.Def_RP_AuxSheaf_CntR`: S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`
* `S4.Def_RP_EtH2W_TwS`: S4-EtH2-W, phase 3 (TwS): towers of K-model local data (perfect residue fields)
* `S4.Def_RP_EtH2W_Tns`: S4-EtH2-W (f2), `Tns`: `F ⊗ L_ψ(f)` is totally wild at `∞` for `F` tame at `∞`
* `S4.Def_RP_AuxSheaf_TwFib`: S4-AuxSheaf L2i: the fibre representation of `F ⊗ L_ψ(f)` is `twistL (fibRep F) (lpsiChar f)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdCmp =====
section

/-!
# S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`

* when `H^(m+1)(X, Q) = 0` for all `m`: **`cmp_surjective`** (degree `n + 1`), `cmp_injective` and **`cmpEquiv`**
  (degree `n + 2`).

(`cmp_injective_zero` and `h0Push` moved to `Def_RP_EtCompact_BdH0` in s36 to keep this file under the 150 user-s limit.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

section Acyclic

variable {j} {G : EtSh Λ U} (hQ : ∀ (m : ℕ) (e : H Λ (bdQ j G) (m + 1)), e = 0)

include hQ

/-- **`H^(n+2)(X, j_! G) ≃ H^(n+2)(X, j_* G)`** when `Q` is acyclic. -/
def cmpEquiv (n : ℕ) : H Λ ((lsh j Λ).obj G) (n + 2) ≃+ H Λ ((push j Λ).obj G) (n + 2) :=
  AddEquiv.ofBijective (cmp j G (n + 2)) ⟨cmp_injective hQ n, cmp_surjective hQ (n + 1)⟩

end Acyclic

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_BdHc =====
section

/-!
# S4-EtCompact, E6d (O9c-1/2): compact supports on opens of `P¹` and the boundary stalks

* `bdStkIso j G x hx`: for `x ∉ U` the boundary sheaf has the stalk of `j_* G`: `Q_x̄ ≅ (j_* G)_x̄`;
* for a nonempty open `j : U ⟶ P¹` (`k = k̄`): **`P1.hcPushEquiv`**: `H^(n+2)_c(U, G) ≃ H^(n+2)(P¹, j_* G)`,
  **`P1.hc_one_surjective`** onto `H^1(P¹, j_* G)`, and **`P1.h0BdPushEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} (j_* G)_s̄`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtCompact.BdSeq

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- **`H^(n+2)_c(U, G) ≃ H^(n+2)(P¹, j_* G)`** for a nonempty open `U ⊆ P¹`. -/
def P1.hcPushEquiv (hη : P1.genPt k ∈ Set.range j) (G : EtSh Λ U) (n : ℕ) :
    (P1.cptOf j).Hc Λ Set.univ G (n + 2) ≃+ H Λ ((push j Λ).obj G) (n + 2) :=
  (P1.hcLshEquiv j G (n + 2)).trans (cmpEquiv (P1.bdQ_acyclic j hη G) n)

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_Swan_GlobS =====
section

/-!
# S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction

Let `R → S → S'` be finite extensions of Dedekind domains, `G` a Galois group of `S / R`, `G'` one of `S' / R`,
and `r : G' →* G` compatible with `S → S'`. Then

* `ker r` is a Galois group of `S' / S` (`isGaloisGroup_ker`; Galois theory of the fraction fields, as in
  Mathlib's `IsGaloisGroup.restrictHom`);
* for a height-one prime `Q'` of `S'` with finite residue field, `r` maps the inertia group of `Q'` onto the
  inertia group of `Q = Q' ∩ S` (`inertiaRes`, `inertiaRes_surjective`): orders of inertia groups are
  ramification indices (`GlobE`), which multiply in towers (`Ideal.ramificationIdx_tower`);
* the inertia local data of `Q` and `Q'` form a `LocData.Tower` along `L → L'` and `inertiaRes`
  (`inertiaTower`), so Serre's quotient formula, Herbrand's theorem and the Swan conductor are compatible with
  passing to a bigger level (`Tower.quotFormula`, `Tower.map_upper`, `Tower.swan_comp`).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.Swan

section KerGalois

end KerGalois

section Inertia

variable {R S S' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [CommRing S'] [IsDedekindDomain S'] [Algebra R S] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
  [FaithfulSMul R S] [FaithfulSMul S S'] [Module.Finite R S] [Module.Finite R S'] [Module.Finite S S']
  [Module.IsTorsionFree R S] [Module.IsTorsionFree R S'] [Module.IsTorsionFree S S']
  {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G'] [MulSemiringAction G S]
  [MulSemiringAction G' S'] [IsGaloisGroup G R S] [IsGaloisGroup G' R S']
  {r : G' →* G} (hr : ∀ (σ : G') (s : S), σ • algebraMap S S' s = algebraMap S S' (r σ • s))
  (Q' : HeightOneSpectrum S')

variable [Finite (S' ⧸ Q'.asIdeal)] [Finite (S ⧸ (Q'.under S).asIdeal)]

include R hr in
/-- `|I(Q')| = |I(Q)| · |I(Q') ∩ ker r|` (ramification indices multiply in the tower `R → S → S'`). -/
theorem card_inertia_eq :
    Nat.card (Q'.asIdeal.inertia G') =
      Nat.card ((Q'.under S).asIdeal.inertia G) * Nat.card (Q'.asIdeal.inertia r.ker) := by
  have : IsGaloisGroup r.ker S S' := isGaloisGroup_ker (R := R) hr
  have h1l := liesOver_under (A := R) Q'
  have h2l := liesOver_under (A := R) (Q'.under S)
  have h3l := liesOver_under (A := S) Q'
  have h1 := ramificationIdx'_under_eq_card (A := R) G' Q'
  have h2 := ramificationIdx'_under_eq_card (A := R) G (Q'.under S)
  have h3 := ramificationIdx'_under_eq_card (A := S) r.ker Q'
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (Q'.under R).ne_bot] at h1
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ ((Q'.under S).under R).ne_bot] at h2
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (Q'.under S).ne_bot] at h3
  rw [← h1, ← h2, ← h3]
  exact Ideal.ramificationIdx_tower (R := R) (Q'.under S).asIdeal Q'.asIdeal

end Inertia

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Swan_Brk =====
section

/-!
# S4-Swan (K2), part 5: breaks, twists by characters, totally wild representations

Break conditions through the upper numbering (Katz, Gauss sums, Kloosterman sums and monodromy, 1.0-1.1):
* `BrkLE ρ x` : all breaks `≤ x` (`G^v` acts trivially for `v > x`);
* `BrkGT ρ x` : all breaks `> x` (`V^{G^v} = 0` for some `v > x`);
* `AllBrk ρ x` : all breaks equal `x`.
Results: every break is `≤ Sw` (`brkLE_swan`); `Sw = x dim V` when all breaks are `x > 0` (`swan_of_allBrk`);
twisting by a character `χ` with all breaks `x > Sw(ρ)` gives all breaks `x` (`allBrk_twist`, `swan_twist`,
Katz p.13), and then `V^{G_1} = 0` (totally wild) and the `G_1`-coinvariants vanish (`span_sub_eq_top`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Module

namespace RamFn

variable {G : Type*} [Group G] [Fintype G] (R : RamFn G)

theorem upper_le_lower_one {x : ℚ} (hx : 0 < x) : R.upper x ≤ R.lower 1 :=
  R.lower_antitone (R.one_le_upperIdx hx)

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobP =====
section

/-!
# S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level

For a morphism of Galois covers `f : CoverHom C C'` with function fields `L ⊆ L'` (compatible with `f`), the
infinity charts form a tower `O_∞ → infChart L → infChart L'` (`infChartAlg`), every place `Q'` of `L'` over `∞`
lies over the place `underInf Q'` of `L`, and the inertia local data at the two places form a `LocData.Tower`
along `f.grpHom` (`infTower`, from `GlobS.inertiaTower`). Hence (`swanInf_comp`, `allBrkInf_comp`):

* `Sw_{Q'}(ρ ∘ f) = Sw_{Q' ∩ L}(ρ)` for every representation `ρ` of the cover group of `C`;
* `ρ ∘ f` has all breaks `x` at `Q'` iff `ρ` has all breaks `x` at `Q' ∩ L` (Herbrand's theorem).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace Swan.LocData

end Swan.LocData

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ChartMap

attribute [local instance] infChartAlg

end ChartMap

section Action

end Action

section Level

variable {A : Type} [CommRing A] [IsDomain A] {C C' : GalCover A} (f : CoverHom C C')
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable {L : Type} [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable {L' : Type} [Field L'] [Algebra C'.B L'] [IsFractionRing C'.B L'] [Algebra (RatFunc Fq) L']
  [Algebra A L'] [IsScalarTower A (RatFunc Fq) L'] [IsScalarTower A C'.B L'] [MulSemiringAction C'.G L']
  [SMulDistribClass C'.G C'.B L'] [Algebra L L'] [IsScalarTower (RatFunc Fq) L L']
variable (hf : ∀ b : C.B, algebraMap L L' (algebraMap C.B L b) = algebraMap C'.B L' (f.ringHom b))

include hf in
/-- The function fields are compatible with `f`. -/
theorem smul_algebraMap_frac (σ : C'.G) (x : L) :
    σ • algebraMap L L' x = algebraMap L L' (f.grpHom σ • x) := by
  have key : ∀ (τ : C'.G) (b : C.B), τ • algebraMap L L' (algebraMap C.B L b) =
      algebraMap L L' (f.grpHom τ • algebraMap C.B L b) := by
    intro τ b
    rw [hf, ← algebraMap.smul', ← f.equivariant, ← hf, algebraMap.smul']
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := C.B) x
  rw [map_div₀, smul_div₀', key, key, smul_div₀', map_div₀]

attribute [local instance] infChartAlg infChartAction infChart_isGaloisGroup infChart_faithfulSMul

include hf in
theorem chart_compat (σ : C'.G) (s : infChart Fq L) :
    σ • algebraMap (infChart Fq L) (infChart Fq L') s =
      algebraMap (infChart Fq L) (infChart Fq L') (f.grpHom σ • s) :=
  Subtype.ext (smul_algebraMap_frac f hf σ (s : L))

end Level

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_EtLpsi_TensAut =====
section

/-!
# S4-EtLpsi, part 3: stalks of a tensor product are equivariant

For points `Φ₁ ⟶ Φ₂` of a site, the induced map of presheaf fibres is compatible with the comultiplication `δ` of the
oplax monoidal fibre functors (**`presheafFiber_δ_natural`**, by germs: `toPresheafFiber_δ`). For etale sheaves
`P`, `Q` and a geometric point `s`, **`tensStalk s P Q : (P ⊗ Q)_s ≅ P_s ⊗ Q_s`** (inverse of the fibre of
`tensPre`, then `δ`) intertwines the action of an automorphism `τ` of `Spec Ω` over `X` with `τ ⊗ τ`
(**`stalkAut_tensStalk`**, `stalkAut_tensStalk_apply`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology Functor

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves

section General

universe w v v' u₁ u'

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Type u'} [Category.{v'} A] [MonoidalCategory A] [HasColimitsOfSize.{w, w} A]

/-- **Morphisms of points are compatible with `δ`.** -/
theorem presheafFiber_δ_natural {Φ₁ Φ₂ : Point.{w} J} (h : Φ₁ ⟶ Φ₂) (P Q : Cᵒᵖ ⥤ A) :
    h.presheafFiber.app (P ⊗ Q) ≫ OplaxMonoidal.δ Φ₁.presheafFiber P Q =
      OplaxMonoidal.δ Φ₂.presheafFiber P Q ≫ (h.presheafFiber.app P ⊗ₘ h.presheafFiber.app Q) := by
  refine Φ₂.presheafFiber_hom_ext (fun U x => ?_)
  rw [← Category.assoc, toPresheafFiber_hom_presheafFiber, Point.toPresheafFiber_δ, ← Category.assoc,
    Point.toPresheafFiber_δ, tensorHom_comp_tensorHom, toPresheafFiber_hom_presheafFiber, toPresheafFiber_hom_presheafFiber]

end General

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **`tensStalk` is equivariant**: `τ` acts on `(P ⊗ Q)_s` as `τ ⊗ τ`. -/
theorem stalkAut_tensStalk (s : GeomPt X) {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (P Q : EtSh Λ X) :
    (s.stalkAut Λ τ hτ).app (P ⊗ Q) ≫ (tensStalk s P Q).hom =
      (tensStalk s P Q).hom ≫ ((s.stalkAut Λ τ hτ).app P ⊗ₘ (s.stalkAut Λ τ hτ).app Q) := by
  have hnat := (s.autHom τ hτ).presheafFiber.naturality (tensPre Λ P Q)
  have h2 : (s.autHom τ hτ).presheafFiber.app (P ⊗ Q).obj ≫
        inv (s.point.presheafFiber.map (tensPre Λ P Q)) =
      inv (s.point.presheafFiber.map (tensPre Λ P Q)) ≫
        (s.autHom τ hτ).presheafFiber.app (P.obj ⊗ Q.obj) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  simp only [tensStalk, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, GeomPt.stalkAut,
    Functor.whiskerLeft_app]
  erw [← Category.assoc, h2, Category.assoc, presheafFiber_δ_natural, Category.assoc]
  rfl

theorem stalkAut_tensStalk_apply (s : GeomPt X) {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (P Q : EtSh Λ X) (x : (s.stalkF Λ).obj (P ⊗ Q)) :
    (tensStalk s P Q).hom.hom (((s.stalkAut Λ τ hτ).app (P ⊗ Q)).hom x) =
      ((s.stalkAut Λ τ hτ).app P ⊗ₘ (s.stalkAut Λ τ hτ).app Q).hom ((tensStalk s P Q).hom.hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (stalkAut_tensStalk s hτ P Q)) x

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_AbsWild_Res =====
section

/-!
# S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`

Setting of `Fin`, plus `k` algebraically closed with `k → A`, a prime `Q` of `integralClosure A Ω` with
`p = Q ∩ A ≠ ⊥` and residue field `k` (`hk : ∀ a, ∃ c : k, a - c ∈ p`).

* `res_Q`, `res_QL`: every element of `integralClosure A Ω` (of `S_L`) is congruent mod `Q` (mod `Q_L`) to an
  element of `A` (the residue ring is integral over `A/p ≅ k`, which is algebraically closed);
* `mem_inertia_of_smul_eq`: the decomposition group of `Q_L` in `Gal(L/K)` is its inertia group
  (`smul_mem_iff_of_mem_inertia`: inertia elements preserve the ideal);
* `perfectField_of_res`: residue fields that are images of `k` are perfect (`perfectField_under`, `_QL`);
* K-model copies of `Swan.GlobE` with `[PerfectField]` in place of a finite residue field:
  `ramificationIdx'_under_eq_card'`, `intValuation_algebraMap_eq_pow'`, `adicAdd_algebraMap_eq'`
  (`|inertia Q| = e(Q | Q ∩ A)`, via Mathlib's `card_inertia_eq_ramificationIdxIn`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain WithZero
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Perfect

end Perfect

section Fix

end Fix

section ResQ

end ResQ

section GlobE'

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  (H : Type*) [Group H] [Finite H] [MulSemiringAction H S] [IsGaloisGroup H A S]
  (Q : HeightOneSpectrum S) [PerfectField (Q.under A).asIdeal.ResidueField]

theorem intValuation_algebraMap_eq_pow' (c : A) :
    Q.intValuation (algebraMap A S c) =
      (Q.under A).intValuation c ^ Nat.card (Q.asIdeal.inertia H) := by
  have := Swan.liesOver_under (A := A) Q
  rw [← ramificationIdx'_under_eq_card' (A := A) H Q]
  exact (HeightOneSpectrum.intValuation_liesOver (Q.under A) Q c).symm

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A S L]

/-- `v_Q(x) = |inertia Q| · v_{Q ∩ A}(x)` on `K = Frac A` (copy of `Swan.adicAdd_algebraMap_eq`). -/
theorem adicAdd_algebraMap_eq' (x : K) (m : ℤ) (hm : Swan.adicAdd (Q.under A) x = m) :
    Swan.adicAdd Q (algebraMap K L x) =
      (((Nat.card (Q.asIdeal.inertia H) : ℤ) * m : ℤ) : WithTop ℤ) := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hm
    exact WithTop.top_ne_coe hm
  have hx' : algebraMap K L x ≠ 0 := (map_ne_zero _).2 hx
  have := Swan.liesOver_under (A := A) Q
  rw [Swan.adicAdd_apply, Swan.negLogV_of_ne (L := K) _ hx] at hm
  have hm' : -log ((Q.under A).valuation K x) = m := WithTop.coe_inj.1 hm
  rw [Swan.adicAdd_apply, Swan.negLogV_of_ne Q hx', ← HeightOneSpectrum.valuation_liesOver L (Q.under A) Q x,
    ramificationIdx'_under_eq_card' (A := A) H Q, log_pow, nsmul_eq_mul, ← hm']
  congr 1
  ring

end GlobE'

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Loc =====
section

/-!
# S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`

* `resLocData`: the inertia group of a height-one prime `Q` with the `Q`-adic valuation is `Swan.LocData`
  as soon as every element is congruent mod `Q` to an inertia-fixed one (no finiteness of the residue field:
  a copy of `Swan.inertiaLocData` with that hypothesis `hres`);
* `locData k h0 hk L`: the case `Q_L` of `S_L / A`, `res` from constants (`res_QL`);
* `W k h0 hk L := (G_1 of locData).map subtype ⊆ inertia Q_L ⊆ Gal(L/K)`, with `not_dvd_card_W` (`l ∤ |W|` for
  primes `l ≠ p = char K`) and `conj_mem_W` (`W` is normalised by the inertia group of `Q_L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section GenLoc

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S] {G : Type*}
  [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S)
  (hres : ∀ b : S, ∃ a : S, (∀ σ ∈ Q.asIdeal.inertia G, σ • a = a) ∧ b - a ∈ Q.asIdeal)

theorem resLocData_v : (resLocData (R := R) hc Q hres).v = Swan.adicAdd Q := rfl

end GenLoc

section Spec

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Tow =====
section

/-!
# S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)

Here `Ω / K` is Galois (later `Ω = SeparableClosure K`).

* `fixH h12 ⊆ Gal(L2/K)`: the elements fixing `L1`; `mem_L1_of_fixH`: its fixed points in `L2` lie in `L1`
  (infinite Galois theory of `Ω / K`, `InfiniteGalois.fixedField_fixingSubgroup`);
* `exists_fixH_stab`: `fixH` acts transitively on the primes of `S_L2` over `Q_L1`
  (`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subalgebra), in elementwise form;
* `exists_rst_inertia`: every `τ` in the inertia group of `Q_L1` is `rst L1 σ` with `rst L2 σ` in the inertia
  group of `Q_L2` (decomposition group = inertia group, `mem_inertia_of_forall`);
* **`exists_rst_W`**: every `τ ∈ W L1` is `rst L1 σ` with `rst L2 σ ∈ W L2` (the `p`-part of a lift, `PEl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω] {L1 L2 : FiniteGaloisIntermediateField K Ω}

theorem mem_fixH {g : L2 ≃ₐ[K] L2} :
    g ∈ fixH (L1 := L1) (L2 := L2) ↔ ∀ y : L2, (y : Ω) ∈ L1.toIntermediateField → g y = y := Iff.rfl

end Tow

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtArtinVan_Ind =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`

`C` a finite Galois cover with group `G`, `ρ` a representation of `G` on `V`.

* `indRep`: `G` acting on `G → V` by `(σ f)(τ) = f(σ⁻¹ τ)` (`Ind_1^G Res V`);
* `normMap`: `f ↦ ∑ τ, ρ τ (f τ)`, `G`-equivariant (`normMap_comm`), `normMap (Pi.single 1 v) = v`;
* **`epi_FVMap_norm`**: `FVMap (normMap) : F_{Ind V} ⟶ F_V` is an epimorphism (stalks at every geometric point are
  `normMap` up to `stalkFVAt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V : Type} [AddCommGroup V] [Module Λ V]

theorem indRep_apply (σ : C.G) (f : C.G → V) (τ : C.G) : indRep Λ σ f τ = f (σ⁻¹ * τ) := rfl

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_IndIso =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`

`C` a Galois cover with group `G`, `V` a `Λ`-module, `indRep` the action of `G` on `G → V`.

* `bijective_proj`: an additive functor `E` of `Λ`-modules splits `E(ι → V)` as `ι → E V`;
* `cpt T τ`: the `τ`-component on sections of `(G → V)_X` over `T`; `cpt_bijective`, `cpt_map`, `cpt_th`;
* `tL_mul`, `tL_one`, `tE_mul`, `tE_one`: `1 × σ_Y` is an action;
* **`indIso : F_{Ind V} ≅ SV`** (the component at `1`), so `F_{Ind V} ≅ π_* π^* V_X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Split

end Split

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

theorem cpt_bijective (T : (SX A).Etale) :
    Function.Bijective (fun s (τ : C.G) => cpt (C := C) (V := V) Λ T τ s) :=
  bijective_proj (constantSheaf (SX A).smallEtaleTopology (ModuleCat.{0} Λ) ⋙
    sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op T)) C.G V

theorem cpt_ext (T : (SX A).Etale) {s s' : (VX A Λ (C.G → V)).obj.obj (op T)}
    (h : ∀ τ : C.G, cpt Λ T τ s = cpt Λ T τ s') : s = s' :=
  (cpt_bijective (C := C) (V := V) Λ T).1 (funext h)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_A1Ex =====
section

/-!
# S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`

* `H_eq_zero_of_epi`: `H^n(X, G) = 0` for an epi `P ⟶ G` with `H^n(X, P) = 0` and `H^(n+1)(X, ker) = 0`;
* **`A1.H_add_three_eq_zero_all`**: `H^(n+3)(A¹_k, F) = 0` for every sheaf `F` (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`);
* **`A1.H_two_eq_zero_of_epi`**: an epi `P ⟶ G` on `A¹_k` with `H²(A¹_k, P) = 0` gives `H²(A¹_k, G) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **Right exactness of `H²` on `A¹_k`**: an epi `P ⟶ G` with `H²(A¹_k, P) = 0` gives `H²(A¹_k, G) = 0`. -/
theorem A1.H_two_eq_zero_of_epi {P G : EtSh Λ (Spec (CommRingCat.of k[X]))} (f : P ⟶ G) [Epi f]
    (hP : ∀ e : H Λ P 2, e = 0) (e : H Λ G 2) : e = 0 :=
  H_eq_zero_of_epi f 2 hP (fun e' => A1.H_add_three_eq_zero_all k l hl m hΛ (kernel f) 0 e') e

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_ClDiv =====
section

/-!
# S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is

For a function field `F / K(x)` over an algebraically closed `K`:
* `count_spanSingleton`: the `v`-adic count of the principal fractional ideal `(f)` is `ord_v f`;
* `classGroup_pow_surj`: if every class of `Pic⁰(F / K)` is `d`-divisible, so is every class of
  `ClassGroup (Rfin K F)` (the class of `I` comes from `Σ count_v(I)·v − deg·∞` in `Pic⁰`);
* `pow_surj_of_mulEquiv`, `classGroup_pow_surj_of_ringEquiv`: divisibility moves along ring isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace RamanujanPetersson.EtArtinVan.ClDiv

open RamanujanPetersson.Places (Rfin Rinf Place Divisor)
open RamanujanPetersson.JacComplete (PicK Pic0K clsK PrincK)

/-- `d`-divisibility of the class group moves along a ring isomorphism. -/
theorem classGroup_pow_surj_of_ringEquiv {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) {d : ℕ} (h : ∀ c : ClassGroup R, ∃ c', c' ^ d = c) (c : ClassGroup S) :
    ∃ c', c' ^ d = c :=
  pow_surj_of_mulEquiv (ClassGroup.mulEquiv e) h c

end RamanujanPetersson.EtArtinVan.ClDiv


end

-- ===== S4.Def_RP_EtH2W_IPro =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map

* `proUnit_comap`: for `φ : G₁ →* G₂` such that every open `N ≤ G₁` contains `φ⁻¹ N'` for an open normal
  `N' ≤ G₂`, `ProUnit Λ P → P ≤ range φ → ProUnit Λ (P.comap φ)`.
* `phi_apply`: `phi σ = T⁻¹ ∘ σ ∘ T` for `T := GalTrE.sepE ∘ sepCongr⁻¹`.
* `phi_open`: `phi` has the property above (Krull topology: a finite subextension `E` upstairs, a basis of `E`
  pulled back by `T`, the normal closure of what it generates downstairs).
* **`proUnit_comap_phi`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPro

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W.IPl

theorem proUnit_comap {Λ : Type*} [CommRing Λ] {G₁ G₂ : Type*} [Group G₁] [Group G₂] [TopologicalSpace G₁]
    [TopologicalSpace G₂] (φ : G₁ →* G₂) (P : Subgroup G₂) (hP : P ≤ φ.range)
    (hopen : ∀ N : Subgroup G₁, IsOpen (N : Set G₁) → ∃ N' : Subgroup G₂, IsOpen (N' : Set G₂) ∧ N'.Normal ∧
      ∀ x : G₁, φ x ∈ N' → x ∈ N)
    (h : ProUnit Λ P) : ProUnit Λ (P.comap φ) := by
  intro N hN _
  obtain ⟨N', hN'o, hN'n, hN'⟩ := hopen N hN
  have hu := h N' hN'o hN'n
  let ψ : P.comap φ →* P := (φ.comp (P.comap φ).subtype).codRestrict P (fun x => x.2)
  have hψ : Function.Surjective ψ := by
    rintro ⟨p, hp⟩
    obtain ⟨x, hx⟩ := hP hp
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    show φ x ∈ P
    rw [hx]
    exact hp
  have hle : (N'.subgroupOf P).comap ψ ≤ N.subgroupOf (P.comap φ) := by
    intro x hx
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at hx
    rw [Subgroup.mem_subgroupOf]
    exact hN' x hx
  have hd : (N.subgroupOf (P.comap φ)).index ∣ (N'.subgroupOf P).index := by
    rw [← Subgroup.index_comap_of_surjective _ hψ]
    exact Subgroup.index_dvd_of_le hle
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

end RamanujanPetersson.EtH2W.IPro

end

end

-- ===== S4.Def_RP_AuxSheaf_Tw =====
section

/-!
# S4-AuxSheaf L2a: twisting a `Λ`-representation by a character

`twistL ρ χ : g ↦ χ g • ρ g` for a multiplicative character `χ : G →* Λ`; this is the
`Λ`-coefficient form of `Swan.twist` (`twistL_units`). It carries equivariant maps to equivariant
maps, its kernel contains `ker ρ ⊓ ker χ` (so it is open when both are), and `ρ ⊗ scalRep χ`
is identified with `twistL ρ χ` through `V ⊗ Λ ≃ V` (`isEquivariant_rid`), where `scalRep χ` is
the rank-one representation `g ↦ (χ g * ·)` (the shape of `ArtinSchreier.lpsi`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.AuxSheaf

open CurveCoh

section Tw

variable {G Λ V : Type} [Group G] [CommRing Λ] [AddCommGroup V] [Module Λ V]

theorem twistL_apply (ρ : Representation Λ G V) (χ : G →* Λ) (g : G) (v : V) :
    twistL ρ χ g v = χ g • ρ g v := rfl

theorem twistL_comp {H : Type} [Group H] (ρ : Representation Λ G V) (χ : G →* Λ) (φ : H →* G) :
    (twistL ρ χ).comp φ = twistL (ρ.comp φ) (χ.comp φ) := rfl

end Tw

section Prod

variable {G G1 G2 : Type} [Group G] [Group G1] [Group G2] (π1 : G →* G1) (π2 : G →* G2)

variable {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V]

/-- On the joint image: `ρ ∘ pr₁` twisted by `χ ∘ pr₂`. -/
abbrev twistP (ρ : Representation Λ G1 V) (χ : G2 →* Λ) : Representation Λ (π1.prod π2).range V :=
  twistL (ρ.comp (prFst π1 π2)) (χ.comp (prSnd π1 π2))

theorem twistP_comp (ρ : Representation Λ G1 V) (χ : G2 →* Λ) :
    (twistP π1 π2 ρ χ).comp (prodR π1 π2) = twistL (ρ.comp π1) (χ.comp π2) := rfl

end Prod

end RamanujanPetersson.AuxSheaf


end

-- ===== S4.Def_RP_AuxSheaf_CntR =====
section

/-!
# S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`

For the count over a finite local ring `Λ` the representations are `Λ`-linear, not over a field.
* `chiRes χ`: the residue character `G → (Λ/𝔪)ˣ` of `χ : G →* Λ`; if `χ g ≠ 1` forces `χ g - 1` to be a unit
  (`hχu`, true for `p`-th roots of unity with `p` a unit in `Λ`), `chiRes χ` has the kernel of `χ`.
* `upperTriv_sup_left`: if `I^x` acts trivially on a `Λ`-representation `ρ` at every place of `M₁` over `∞`, it does
  on `ρ ∘ res₁` at every place of `M₁ ⊔ M₂` (Herbrand, `Tower.map_upper`).
* `chiUnit_sup_right`: for a nontrivial `Λ`-valued Artin-Schreier character of conductor `N`, `I^v` (`v > N`) is in
  its kernel and some `σ ∈ I^N` at every place of `M₁ ⊔ M₂` over `∞` has `χ σ - 1` a unit.
* `coinvKer_eq_top_of_surj`, `surj_sub_of_unit`: an element `w` with `ρ w - 1` onto kills all coinvariants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine Representation

section Res

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {G : Type} [Group G]

theorem chiRes_ne_one_iff (χ : G →* Λ) (g : G) : chiRes χ g ≠ 1 ↔ IsUnit (χ g - 1) := by
  have e : ((chiRes χ g : (IsLocalRing.ResidueField Λ)ˣ) : IsLocalRing.ResidueField Λ) =
      IsLocalRing.residue Λ (χ g) := rfl
  rw [Ne, Units.ext_iff, e, Units.val_one, ← sub_eq_zero, ← map_one (IsLocalRing.residue Λ), ← map_sub,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem chiRes_eq_one_iff (χ : G →* Λ) (hχu : ∀ g, χ g ≠ 1 → IsUnit (χ g - 1)) (g : G) :
    chiRes χ g = 1 ↔ χ g = 1 := by
  constructor
  · intro h
    by_contra h'
    exact (chiRes_ne_one_iff χ g).2 (hχu g h') h
  · intro h
    by_contra h'
    have hu := (chiRes_ne_one_iff χ g).1 h'
    rw [h, sub_self] at hu
    exact not_isUnit_zero hu

end Res

section Coinv

end Coinv

section Up

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end Up

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_EtH2W_TwS =====
section

/-!
# S4-EtH2-W, phase 3 (TwS): towers of K-model local data (perfect residue fields)

Copies of `Swan.exists_adicAdd_fixed_eq` / `Swan.inertiaLocData_val` / `Swan.inertiaTower` for the K-model, where
residue fields are images of an algebraically closed `k` (so perfect, not finite):

* `perfectField_under_of_res`: every residue field under such a prime is perfect;
* `exists_adicAdd_fixed_eq'`: for `H ≤ inertia Q`, `v_Q(x) ∈ |H| ℤ` for nonzero `H`-fixed `x`;
* `resLocData_val`: the `val` condition for `AbsWild.resLocData`;
* `resTower`: `AbsWild.resLocData` at `Q ⊆ S` and `Q' ⊆ S'` (with `Q' ∩ S = Q`) form a `Swan.LocData.Tower` along
  `L → L'` and any `rI : I(Q') →* I(Q)` lifting `r`, given that `rI` is onto. Herbrand (`Tower.map_upper`) follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W.Tw

/-- Residue fields under a prime whose residue ring is the image of `k = k̄` are perfect. -/
theorem perfectField_under_of_res {R A S : Type*} [CommRing R] [CommRing A] [IsDedekindDomain A]
    [CommRing S] [IsDomain S] [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    [Algebra.IsIntegral A S]
    (k : Type) [Field k] [IsAlgClosed k] (fk : k →+* R) (Q : HeightOneSpectrum S)
    (hk' : ∀ s : S, ∃ c : k, s - algebraMap R S (fk c) ∈ Q.asIdeal) :
    PerfectField (Q.under A).asIdeal.ResidueField := by
  have := (Q.under A).isMaximal
  refine AbsWild.perfectField_of_res k _ ((algebraMap R A).comp fk) fun a => ?_
  obtain ⟨c, hc⟩ := hk' (algebraMap A S a)
  refine ⟨c, ?_⟩
  show algebraMap A S (a - (algebraMap R A).comp fk c) ∈ Q.asIdeal
  rwa [map_sub, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]

/-- Copy of `Swan.exists_adicAdd_algebraMap_eq` with a perfect residue field. -/
theorem exists_adicAdd_algebraMap_eq' {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S]
    [IsDedekindDomain S] [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
    (H : Type*) [Group H] [Finite H] [MulSemiringAction H S] [IsGaloisGroup H A S]
    (Q : HeightOneSpectrum S) [PerfectField (Q.under A).asIdeal.ResidueField]
    {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] (c : A) (hc : c ≠ 0) :
    ∃ n : ℤ, Swan.adicAdd Q (algebraMap S L (algebraMap A S c)) =
      (((Nat.card (Q.asIdeal.inertia H) : ℤ) * n : ℤ) : WithTop ℤ) := by
  have hc' : algebraMap S L (algebraMap A S c) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective S L)]
    exact (FaithfulSMul.algebraMap_injective A S).ne_iff' (map_zero _) |>.2 hc
  refine ⟨-WithZero.log ((Q.under A).intValuation c), ?_⟩
  rw [Swan.adicAdd_apply, Swan.negLogV_of_ne Q hc', HeightOneSpectrum.valuation_of_algebraMap,
    AbsWild.intValuation_algebraMap_eq_pow' H Q c, WithZero.log_pow, nsmul_eq_mul]
  congr 1
  ring

section Val

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S) (k : Type) [Field k] [IsAlgClosed k] (fk : k →+* R)
  (hk' : ∀ s : S, ∃ c : k, s - algebraMap R S (fk c) ∈ Q.asIdeal)

include hc hk' in
/-- For `H ≤ Q.inertia G`, `v_Q(x) ∈ |H| ℤ` for every nonzero `H`-fixed `x ∈ L` (perfect residue fields). -/
theorem exists_adicAdd_fixed_eq' (H : Subgroup G) (hH : H ≤ Q.asIdeal.inertia G) (x : L)
    (hx : ∀ h ∈ H, h • x = x) (hx0 : x ≠ 0) :
    ∃ n : ℤ, Swan.adicAdd Q x = (((Nat.card H : ℤ) * n : ℤ) : WithTop ℤ) := by
  obtain ⟨c1, c2, h1, h2, hc2, hx12⟩ := Swan.exists_fixed_mul_eq hc H x hx
  let A := FixedPoints.subalgebra R S H
  have : IsDedekindDomain A := Swan.isDedekindDomain_fixed H
  have : Module.Finite A S := Swan.finite_fixed H
  have : PerfectField (Q.under A).asIdeal.ResidueField := perfectField_under_of_res k fk Q hk'
  have hI : Nat.card (Q.asIdeal.inertia H) = Nat.card H := by
    have : Q.asIdeal.inertia H = ⊤ := by
      ext σ
      simp only [Subgroup.mem_top, iff_true]
      exact hH σ.2
    rw [this, Subgroup.card_top]
  have hinj := IsFractionRing.injective S L
  have hc1 : c1 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx12
    exact hx0 ((mul_eq_zero.1 hx12).resolve_right ((map_ne_zero_iff _ hinj).2 hc2))
  let a1 : A := ⟨c1, (Swan.mem_fixedSubalgebra_iff H c1).2 fun h => h1 h h.2⟩
  let a2 : A := ⟨c2, (Swan.mem_fixedSubalgebra_iff H c2).2 fun h => h2 h h.2⟩
  obtain ⟨k1, hk1⟩ := exists_adicAdd_algebraMap_eq' (L := L) H Q a1
    (fun h => hc1 (congrArg Subtype.val h))
  obtain ⟨k2, hk2⟩ := exists_adicAdd_algebraMap_eq' (L := L) H Q a2
    (fun h => hc2 (congrArg Subtype.val h))
  rw [hI] at hk1 hk2
  change Swan.adicAdd Q (algebraMap S L c1) = _ at hk1
  change Swan.adicAdd Q (algebraMap S L c2) = _ at hk2
  have hv := congrArg (Swan.adicAdd Q) hx12
  rw [AddValuation.map_mul, hk1, hk2] at hv
  obtain ⟨t, ht⟩ : ∃ t : ℤ, Swan.adicAdd Q x = t := by
    induction h : Swan.adicAdd Q x with
    | top => exact absurd ((AddValuation.top_iff _).1 h) hx0
    | coe t => exact ⟨t, rfl⟩
  rw [ht, ← WithTop.coe_add, WithTop.coe_inj] at hv
  refine ⟨k1 - k2, ?_⟩
  rw [ht, WithTop.coe_inj]
  linarith [mul_sub (Nat.card H : ℤ) k1 k2]

include hc hk' in
/-- The `val` condition of `QData`/`Tower` for `AbsWild.resLocData` and any subgroup of the inertia group. -/
theorem resLocData_val
    (hres : ∀ b : S, ∃ a : S, (∀ σ ∈ Q.asIdeal.inertia G, σ • a = a) ∧ b - a ∈ Q.asIdeal)
    (H : Subgroup (Q.asIdeal.inertia G)) [Fintype H] (x : L)
    (hx : ∀ h ∈ H, h • x = x) (hx0 : x ≠ 0) :
    ∃ n : ℤ, (AbsWild.resLocData (R := R) hc Q hres).v x =
      (((Fintype.card H : ℤ) * n : ℤ) : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := exists_adicAdd_fixed_eq' hc Q k fk hk' (H.map (Q.asIdeal.inertia G).subtype)
    (Subgroup.map_subtype_le H) x (by
      rintro _ ⟨h, hh, rfl⟩
      exact hx h hh) hx0
  refine ⟨n, ?_⟩
  rw [AbsWild.resLocData_v, hn, Subgroup.card_map_of_injective (Subgroup.subtype_injective _),
    Nat.card_eq_fintype_card]

end Val

section Tow

variable {R S S' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [CommRing S'] [IsDedekindDomain S'] [Algebra R S] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
  [FaithfulSMul R S] [FaithfulSMul S S'] [Module.Finite R S] [Module.Finite R S'] [Module.Finite S S']
  [Module.IsTorsionFree R S] [Module.IsTorsionFree R S'] [Module.IsTorsionFree S S']
  {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G'] [MulSemiringAction G S]
  [MulSemiringAction G' S'] [IsGaloisGroup G R S] [IsGaloisGroup G' R S']
  {r : G' →* G} (hr : ∀ (σ : G') (s : S), σ • algebraMap S S' s = algebraMap S S' (r σ • s))
  {L L' : Type*} [Field L] [Field L'] [Algebra S L] [IsFractionRing S L] [Algebra S' L']
  [IsFractionRing S' L'] [Algebra L L'] [Algebra S L'] [IsScalarTower S L L'] [IsScalarTower S S' L']
  [MulSemiringAction G L] [MulSemiringAction G' L']
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (hc' : ∀ (σ : G') (s : S'), σ • algebraMap S' L' s = algebraMap S' L' (σ • s))
  (Q : HeightOneSpectrum S) (Q' : HeightOneSpectrum S') (hQ : Q'.under S = Q)
  (k : Type) [Field k] [IsAlgClosed k] (fk : k →+* R)
  (hk' : ∀ s : S', ∃ c : k, s - algebraMap R S' (fk c) ∈ Q'.asIdeal)
  (hres : ∀ b : S, ∃ a : S, (∀ σ ∈ Q.asIdeal.inertia G, σ • a = a) ∧ b - a ∈ Q.asIdeal)
  (hres' : ∀ b : S', ∃ a : S', (∀ σ ∈ Q'.asIdeal.inertia G', σ • a = a) ∧ b - a ∈ Q'.asIdeal)
  (rI : Q'.asIdeal.inertia G' →* Q.asIdeal.inertia G) (hrI : ∀ σ, (rI σ : G) = r σ)

include hr hc hc' hQ hk' hrI in
/-- **K-model tower**: the local data at `Q = Q' ∩ S` and at `Q'` form a `Swan.LocData.Tower` along `L → L'`
and `rI` (given `rI` onto), so Herbrand's theorem `Tower.map_upper` applies. -/
theorem resTower [Fintype rI.ker] (hsurj : Function.Surjective rI) :
    Swan.LocData.Tower (AbsWild.resLocData (R := R) hc Q hres)
      (AbsWild.resLocData (R := R) hc' Q' hres') (algebraMap L L') rI where
  surj := hsurj
  compat σ x := by
    show (σ : G') • algebraMap L L' x = algebraMap L L' ((rI σ : G) • x)
    rw [hrI]
    exact Swan.smul_algebraMap_field hr hc hc' (σ : G') x
  v_iota x m hm := by
    have : IsGaloisGroup r.ker S S' := Swan.isGaloisGroup_ker (R := R) hr
    have : PerfectField (Q'.under S).asIdeal.ResidueField := perfectField_under_of_res k fk Q' hk'
    subst hQ
    rw [AbsWild.resLocData_v, AbsWild.adicAdd_algebraMap_eq' (A := S) r.ker Q' x m hm,
      Nat.card_congr (kerEquiv (Q'.under S) Q' rI hrI), Nat.card_eq_fintype_card]
  val x hx hx0 := resLocData_val hc' Q' k fk hk' hres' rI.ker x hx hx0

end Tow

end RamanujanPetersson.EtH2W.Tw

end

end

-- ===== S4.Def_RP_EtH2W_Tns =====
section

/-!
# S4-EtH2-W (f2), `Tns`: `F ⊗ L_ψ(f)` is totally wild at `∞` for `F` tame at `∞`

* `noFix_tens` (generic): if `σ ∈ S` acts on `L_x̄ ≅ Λ` by a scalar `χ σ` with `χ σ - 1` a unit and trivially on
  `F_x̄`, then no nonzero vector of `(F ⊗ L)_x̄` is fixed by `S` (through `EtLpsi.tensStalk`);
* `bridgeA1`, `bridgeA1_aut`: the bridge `L_ψ(f)_η̄ ≅ Λ` stated on `A¹_k` itself (from the generic `stalkL`, so no
  `A1 k` / `Spec k[X]` conversion happens under a functor);
* **`wInf_tens_Lpsi_of_tame`**: `WInf k (F ⊗ L_ψ(f))` for `WTame k F`, `1 ≤ deg f`, `p ∤ deg f`;
* `galRep_constSh`, **`wTame_const`**: constant sheaves `M_{A¹}` are tame at `∞`;
* **`hc2_eq_zero_const_tens_Lpsi`**: `H²_c(A¹_k, M_{A¹} ⊗ L_ψ(c t + d)) = 0` for `c ≠ 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.ArtinSchreier
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

/-- **Fixed vectors of a twist by a rank-one sheaf** (generic): `σ ∈ S` acts on `L_x̄ ≅ Λ` by `χ σ`, trivially on
`F_x̄`, and `χ σ - 1` is a unit for some `σ ∈ S`; then `NoFix (F ⊗ L) x S`. -/
theorem noFix_tens {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (F L : EtSh Λ X) (x : X) (S : Set (Gal x))
    (e : ((geomPtAt x).stalkF Λ).obj L ≅ ModuleCat.of Λ Λ) (χ : Gal x → Λ)
    (hχ : ∀ σ, ((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L ≫ e.hom =
      e.hom ≫ smulHom Λ (χ σ))
    (hF : ∀ σ ∈ S, ∀ v : stalk Λ F x, galRep Λ F x σ v = v)
    (hS : ∃ σ ∈ S, IsUnit (χ σ - 1)) : NoFix (F ⊗ L) x S := by
  intro v hv
  obtain ⟨σ, hσ, hu⟩ := hS
  have hL : ∀ w, (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L).hom w = χ σ • w := by
    intro w
    apply e.toLinearEquiv.injective
    change e.hom.hom _ = e.hom.hom _
    rw [apply_of_aut e (hχ σ) w, map_smul, smul_eq_mul]
  have hFσ : ∀ w, (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F).hom w = w := by
    intro w
    have h := hF σ hσ w
    rwa [galRep_apply] at h
  have hmapM : (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F ⊗ₘ
      ((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L) =
      χ σ • 𝟙 (((geomPtAt x).stalkF Λ).obj F ⊗ ((geomPtAt x).stalkF Λ).obj L) := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    rw [ModuleCat.hom_tensorHom, TensorProduct.map_tmul, hFσ, hL, ModuleCat.hom_smul, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.tmul_smul]
  have hT := stalkAut_tensStalk_apply (geomPtAt x) (galSpec_comp x σ) F L v
  have hv' := hv σ hσ
  rw [galRep_apply] at hv'
  rw [hv', hmapM, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply] at hT
  have h2 : (χ σ - 1) • (tensStalk (geomPtAt x) F L).hom.hom v = 0 := by
    rw [sub_smul, one_smul, ← hT, sub_self]
  exact (tensStalk (geomPtAt x) F L).toLinearEquiv.map_eq_zero_iff.1 (hu.smul_eq_zero.1 h2)

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AuxSheaf_TwFib =====
section

/-!
# S4-AuxSheaf L2i: the fibre representation of `F ⊗ L_ψ(f)` is `twistL (fibRep F) (lpsiChar f)`

**`tensOneEquiv`**: `(F ⊗ L)_x̄ ≃ F_x̄` for a stalk trivialisation `e : L_x̄ ≅ Λ`; **`tensOneEquiv_galRep`**: it turns the
Galois action on `(F ⊗ L)_x̄` into `χ(σ) • σ` when `σ` acts on `L_x̄` through `χ`; **`isEquivariant_tensLpsi`**: for
`L = L_ψ(f)` on `Spec A` (S4-EtLpsi's bridge), `fibRep (F ⊗ L_ψ(f)) ≅ twistL (fibRep F) (lpsiChar f)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.ArtinSchreier
  RamanujanPetersson.EtLpsi RamanujanPetersson.K0

section Gen

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

/-- `(F ⊗ L)_x̄ ≃ₗ F_x̄` for a stalk trivialisation `e : L_x̄ ≅ Λ`. -/
def tensOneEquiv (F L : EtSh Λ X) (x : X) (e : ((geomPtAt x).stalkF Λ).obj L ≅ ModuleCat.of Λ Λ) :
    stalk Λ (F ⊗ L) x ≃ₗ[Λ] stalk Λ F x :=
  ((tensStalk (geomPtAt x) F L).toLinearEquiv.trans
    (LinearEquiv.lTensor (stalk Λ F x) e.toLinearEquiv)).trans (TensorProduct.rid Λ (stalk Λ F x))

theorem tensOneEquiv_galRep (F L : EtSh Λ X) (x : X) (e : ((geomPtAt x).stalkF Λ).obj L ≅ ModuleCat.of Λ Λ)
    (χ : Gal x → Λ)
    (hχ : ∀ σ, ((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L ≫ e.hom =
      e.hom ≫ smulHom Λ (χ σ))
    (σ : Gal x) (v : stalk Λ (F ⊗ L) x) :
    tensOneEquiv F L x e (galRep Λ (F ⊗ L) x σ v) = χ σ • galRep Λ F x σ (tensOneEquiv F L x e v) := by
  rw [galRep_apply, galRep_apply]
  have hT := stalkAut_tensStalk_apply (geomPtAt x) (galSpec_comp x σ) F L v
  have key : ∀ w : TensorProduct Λ (stalk Λ F x) (stalk Λ L x),
      TensorProduct.rid Λ (stalk Λ F x) (LinearEquiv.lTensor (stalk Λ F x) e.toLinearEquiv
        (TensorProduct.map (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F).hom
          (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L).hom w)) =
      χ σ • (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F).hom
        (TensorProduct.rid Λ (stalk Λ F x) (LinearEquiv.lTensor (stalk Λ F x) e.toLinearEquiv w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul a b =>
      rw [TensorProduct.map_tmul, LinearEquiv.lTensor_tmul, LinearEquiv.lTensor_tmul, TensorProduct.rid_tmul,
        TensorProduct.rid_tmul, map_smul, smul_smul]
      congr 1
      exact apply_of_aut e (hχ σ) b
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  have h2 := key ((tensStalk (geomPtAt x) F L).hom.hom v)
  rw [← ModuleCat.hom_tensorHom, ← hT] at h2
  exact h2

end Gen

section Bridge

variable (Fq : Type) [Field Fq] [Fintype Fq] (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K]
  [IsIntegrallyClosed A] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- Generic in `L` and `e`: a stalk trivialisation `L_η̄ ≅ Λ` on which `Gal` acts through `χ ∘ genToPi1` turns
`fibRep (F ⊗ L)` into `twistL (fibRep F) χ`. -/
theorem isEquivariant_tens_of_aut (F L : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F)
    (hFL : IsLisse Λ (F ⊗ L)) (e : ((geomPtAt (genPt A)).stalkF Λ).obj L ≅ ModuleCat.of Λ Λ) (χ : Pi1 A K →* Λ)
    (h : ∀ σ : Gal (genPt A), ((geomPtAt (genPt A)).stalkAut Λ (galSpec (genPt A) σ)
      (galSpec_comp (genPt A) σ)).app L ≫ e.hom = e.hom ≫ smulHom Λ (χ (genToPi1 A K σ))) :
    CurveCoh.IsEquivariant (EssSurj.fibRep A K (F ⊗ L) hFL) (twistL (EssSurj.fibRep A K F hF) χ)
      (tensOneEquiv F L (genPt A) e).toLinearMap := by
  intro σ v
  obtain ⟨τ, rfl⟩ := genToPi1_surjective A K σ
  have h1 := tensOneEquiv_galRep F L (genPt A) e (fun τ => χ (genToPi1 A K τ)) h τ v
  rw [twistL_apply, EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1]
  exact h1

/-- **L2i**: `(F ⊗ L_ψ(f))_η̄ ≃ₗ F_η̄` turns `fibRep (F ⊗ L_ψ(f))` into `twistL (fibRep F) (lpsiChar f)`. -/
theorem isEquivariant_tensLpsi (f : A) (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F)
    (hFL : IsLisse Λ (F ⊗ (pull (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) Λ).obj (Lu Fq Λ ψ))) :
    CurveCoh.IsEquivariant (EssSurj.fibRep A K _ hFL) (twistL (EssSurj.fibRep A K F hF) (lpsiChar Fq A K ψ f))
      (tensOneEquiv F _ (genPt A) (bridgeStalk Fq A K Λ ψ f)).toLinearMap :=
  isEquivariant_tens_of_aut A K Λ F _ hF hFL (bridgeStalk Fq A K Λ ψ f) (lpsiChar Fq A K ψ f)
    (bridgeStalk_aut Fq A K Λ ψ f)

end Bridge

end RamanujanPetersson.AuxSheaf

end

end


