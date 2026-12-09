-- Prove2me | Definitions.hex_b1.hex_9e.Def_RPLib_FX_AuxSheaf_012
-- name    : RPLib_FX_AuxSheaf_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:54:28.217185+00:00
-- url     : https://prove2.me/theorems/b19e6d72-699c-570a-b807-487a6e90b4d8
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 012
-- statement:
--   File 012 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Swan_GlobS`: S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
--   * `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
--   * `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
--   * `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
--   * `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
--   * `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
--   * `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
--   * `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
--   * `S4.Def_RP_EtH2W_ASR`: S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia
--   * `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
--   * `S4.Def_RP_EtH2W_Brk1`: S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_de.hex_d7.Def_RPLib_FX_AuxSheaf_010
import Definitions.hex_1b.hex_50.Def_RPLib_FX_AuxSheaf_011

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 012

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Swan_GlobS`: S4-Swan (K2), part 18: towers of Galois extensions of Dedekind domains, inertia restriction
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
* `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
* `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
* `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
* `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
* `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
* `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
* `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
* `S4.Def_RP_EtH2W_ASR`: S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia
* `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
* `S4.Def_RP_EtH2W_Brk1`: S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`
-/

set_option autoImplicit false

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
/-- Inertia groups surject along the tower. -/
theorem inertiaRes_surjective : Function.Surjective (inertiaRes hr Q') := by
  rw [← MonoidHom.range_eq_top]
  apply Subgroup.eq_top_of_card_eq
  have h := card_inertia_eq (R := R) hr Q'
  have hk : Nat.card (inertiaRes hr Q').ker = Nat.card (Q'.asIdeal.inertia r.ker) :=
    (Nat.card_congr (inertiaResKerEquiv hr Q')).symm
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup (inertiaRes hr Q').ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (inertiaRes hr Q')).toEquiv, hk, h] at hq
  have hpos : 0 < Nat.card (Q'.asIdeal.inertia r.ker) := Nat.card_pos
  exact (Nat.eq_of_mul_eq_mul_right hpos hq).symm

variable {L L' : Type*} [Field L] [Field L'] [Algebra S L] [IsFractionRing S L] [Algebra S' L']
  [IsFractionRing S' L'] [Algebra L L'] [Algebra S L'] [IsScalarTower S L L'] [IsScalarTower S S' L']
  [MulSemiringAction G L] [MulSemiringAction G' L']
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (hc' : ∀ (σ : G') (s : S'), σ • algebraMap S' L' s = algebraMap S' L' (σ • s))

include hr hc hc' in
/-- The inertia local data at `Q = Q' ∩ S` and at `Q'` form a tower along `L → L'` and `inertiaRes`. -/
theorem inertiaTower [Fintype (inertiaRes hr Q').ker] :
    LocData.Tower (inertiaLocData (R := R) hc (Q'.under S)) (inertiaLocData (R := R) hc' Q')
      (algebraMap L L') (inertiaRes hr Q') where
  surj := inertiaRes_surjective (R := R) hr Q'
  compat σ x := smul_algebraMap_field hr hc hc' (σ : G') x
  v_iota x m hm := by
    have : IsGaloisGroup r.ker S S' := isGaloisGroup_ker (R := R) hr
    rw [inertiaLocData_v, adicAdd_algebraMap_eq (A := S) r.ker Q' x m hm,
      Nat.card_congr (inertiaResKerEquiv hr Q'), Nat.card_eq_fintype_card]
  val x hx hx0 := inertiaLocData_val (R := R) hc' Q' (inertiaRes hr Q').ker x hx hx0

end Inertia

end RamanujanPetersson.Swan

end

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

attribute [local instance] infChartAlg infChartAction infChart_isGaloisGroup infChart_faithfulSMul infChart_faithfulSMul' infChart_isScalarTower infChart_isScalarTower' infChart_isIntegral

variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L]
  [FiniteDimensional (RatFunc Fq) L'] [Algebra.IsSeparable (RatFunc Fq) L'] [Fintype Fq]

attribute [local instance] infChart_finite'

/-- The local data at `Q'` and at `Q' ∩ L` form a tower along `f`. -/
theorem infTower (Q' : HeightOneSpectrum (infChart Fq L')) [Fintype (infInertiaRes f Fq hf Q').ker] :
    Swan.LocData.Tower (C.infLocData Fq L (underInf Fq L L' Q')) (C'.infLocData Fq L' Q')
      (algebraMap L L') (infInertiaRes f Fq hf Q') := by
  letI : Fintype (Swan.inertiaRes (S := infChart Fq L) (S' := infChart Fq L') (G := C.G) (G' := C'.G)
      (r := f.grpHom) (chart_compat f Fq hf) Q').ker := ‹Fintype (infInertiaRes f Fq hf Q').ker›
  have h := Swan.inertiaTower (R := Places.Oinf Fq) (S := infChart Fq L) (S' := infChart Fq L') (G := C.G)
    (G' := C'.G) (r := f.grpHom) (L := L) (L' := L') (chart_compat f Fq hf) Q' (hc := fun _ _ => rfl)
    (hc' := fun _ _ => rfl)
  convert h using 1 <;> first | rfl | exact HEq.rfl | exact Subsingleton.elim _ _

end Level

end GalCover

end RamanujanPetersson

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

end GenLoc

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω)

include h0 hk in
/-- **Local data at `Q_L`**: the inertia group of `Q_L` in `Gal(L/K)`, `v = adicAdd Q_L`, `res` from constants. -/
def locData : Swan.LocData ((QL Q L).inertia (L ≃ₐ[K] L)) L :=
  resLocData (R := A) (fun _ _ => rfl) (QLh h0 L) fun b => by
    obtain ⟨a, ha⟩ := res_QL k h0 hk L b
    exact ⟨algebraMap A (integralClosure A L) a, fun σ _ => smul_algebraMap_SL L σ a, ha⟩

theorem locData_v : (locData k h0 hk L).v = Swan.adicAdd (QLh h0 L) := rfl

/-- **Finite-level wild inertia** `W L Q = G_1 ⊆ inertia Q_L ⊆ Gal(L/K)`. -/
def W : Subgroup (L ≃ₐ[K] L) :=
  ((locData k h0 hk L).ramFn.lower 1).map ((QL Q L).inertia (L ≃ₐ[K] L)).subtype

theorem W_le_inertia : W k h0 hk L ≤ (QL Q L).inertia (L ≃ₐ[K] L) := by
  rintro _ ⟨σ, -, rfl⟩
  exact σ.2

theorem mem_W_iff (σ : (QL Q L).inertia (L ≃ₐ[K] L)) :
    (σ : L ≃ₐ[K] L) ∈ W k h0 hk L ↔ σ ∈ (locData k h0 hk L).ramFn.lower 1 :=
  Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)

theorem card_W : Nat.card (W k h0 hk L) = Nat.card ((locData k h0 hk L).ramFn.lower 1) :=
  Subgroup.card_map_of_injective (Subgroup.subtype_injective _)

/-- **`W L Q` is an `l'`-group**: `l ∤ |W L Q|` for every prime `l ≠ p = char K`. -/
theorem not_dvd_card_W {p : ℕ} [Fact p.Prime] [CharP K p] {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) :
    ¬ l ∣ Nat.card (W k h0 hk L) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [card_W]
  exact GOS.not_dvd_card_lower (locData k h0 hk L) le_rfl hl hlp

/-- **`W L Q` is normalised by the inertia group of `Q_L`.** -/
theorem conj_mem_W {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ (QL Q L).inertia (L ≃ₐ[K] L)) (hτ : τ ∈ W k h0 hk L) :
    σ⁻¹ * τ * σ ∈ W k h0 hk L := by
  obtain ⟨τ', hτ', rfl⟩ := hτ
  have hn : ((locData k h0 hk L).ramFn.lower 1).Normal := inferInstance
  refine ⟨(⟨σ, hσ⟩ : (QL Q L).inertia (L ≃ₐ[K] L))⁻¹ * τ' * (⟨σ, hσ⟩ : (QL Q L).inertia (L ≃ₐ[K] L)), ?_, ?_⟩
  · simpa using hn.conj_mem τ' hτ' (⟨σ, hσ⟩ : (QL Q L).inertia (L ≃ₐ[K] L))⁻¹
  · simp

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_PEl =====
section

/-!
# S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`

* `mem_lower_one_of_pow_eq_one` (generic `Swan.LocData G L` with `CharP L p`): if `σ ^ (p ^ a) = 1` then
  `σ ∈ G_1`. Proof: `σ ϖ = u ϖ` with `v u ≥ 0`; `σ` acts trivially on integral elements mod `𝔭` (`res`), so
  `v(σ^n ϖ - u^n ϖ) ≥ 2`; at `n = p^a` this gives `v((1 - u)^(p^a)) ≥ 1`, so `v(1 - u) ≥ 1` and
  `v(σ ϖ - ϖ) ≥ 2`.
* `mem_W_of_pow`: `σ ∈ inertia Q_L`, `σ ^ (p ^ a) = 1` ⇒ `σ ∈ W L Q`;
  `exists_pow_eq_one_of_mem_W`: every `τ ∈ W L Q` has `τ ^ (p ^ b) = 1` (`|W L Q|` is a power of `p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section GenPEl

end GenPEl

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω) {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **`p`-elements of the inertia group lie in `W L Q`.** -/
theorem mem_W_of_pow {σ : L ≃ₐ[K] L} (hσ : σ ∈ (QL Q L).inertia (L ≃ₐ[K] L)) {a : ℕ}
    (hpa : σ ^ (p ^ a) = 1) : σ ∈ W k h0 hk L := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have h1 : (⟨σ, hσ⟩ : (QL Q L).inertia (L ≃ₐ[K] L)) ^ (p ^ a) = 1 := Subtype.ext (by simpa using hpa)
  exact (mem_W_iff k h0 hk L ⟨σ, hσ⟩).2 (mem_lower_one_of_pow_eq_one (locData k h0 hk L) h1)

/-- **`|W L Q|` is a power of `p`.** -/
theorem card_W_eq_pow : ∃ b : ℕ, Nat.card (W k h0 hk L) = p ^ b := by
  have hpos : Nat.card (W k h0 hk L) ≠ 0 := Nat.card_pos.ne'
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hpos fun {d} hd hdvd => by
    by_contra hne
    exact not_dvd_card_W k h0 hk L (p := p) hd hne hdvd⟩

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Rst =====
section

/-!
# S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels

* `rst L : Gal(Ω/K) →* Gal(L/K)` (`restrictNormalHom`), `iota_rst_smul`: `iota (rst σ • s) = σ • iota s`;
* `inclS h : S_L1 → S_L2` for `L1 ≤ L2`, `rst_eq_of_le`: `rst L1 σ` only depends on `rst L2 σ`;
* `rst_mem_inertia_iff`: `rst L σ` is in the inertia group of `Q_L` iff `σ • y - y ∈ Q` for `y ∈ S_L`;
  `rst_mem_inertia_of_le`, and (`W` = `p`-elements of inertia, `PEl`) `rst_mem_W_of_le`: if `rst L2 σ ∈ W L2`
  then `rst L1 σ ∈ W L1`;
* `mem_inertia_of_forall`: the elementwise form of `mem_inertia_of_smul_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Rst

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

variable (Q : Ideal (integralClosure A Ω))

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk in
/-- Elementwise form of `mem_inertia_of_smul_eq`. -/
theorem mem_inertia_of_forall (L : FiniteGaloisIntermediateField K Ω) (σ : L ≃ₐ[K] L)
    (hσ : ∀ x : integralClosure A L, σ • x ∈ QL Q L ↔ x ∈ QL Q L) :
    σ ∈ (QL Q L).inertia (L ≃ₐ[K] L) := by
  intro s
  obtain ⟨a, ha⟩ := res_QL k h0 hk L s
  have h1 : σ • (s - algebraMap A (integralClosure A L) a) ∈ QL Q L := (hσ _).2 ha
  have e : σ • s - s = σ • (s - algebraMap A (integralClosure A L) a) -
      (s - algebraMap A (integralClosure A L) a) := by
    rw [smul_sub, smul_algebraMap_SL L σ a]; abel
  show σ • s - s ∈ QL Q L
  rw [e]
  exact sub_mem h1 ha

end Rst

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

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

variable {Q : Ideal (integralClosure A Ω)} [Q.IsPrime]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h12 h0 hk in
/-- **Inertia groups lift along `L1 ≤ L2`**, read through `Gal(Ω/K)`. -/
theorem exists_rst_inertia {τ : L1 ≃ₐ[K] L1} (hτ : τ ∈ (QL Q L1).inertia (L1 ≃ₐ[K] L1)) :
    ∃ σ : Ω ≃ₐ[K] Ω, rst L2 σ ∈ (QL Q L2).inertia (L2 ≃ₐ[K] L2) ∧ rst L1 σ = τ := by
  obtain ⟨σ1, hσ1⟩ := rst_surjective L1 τ
  obtain ⟨h, hh, hst⟩ := exists_fixH_stab h12 (Q := Q) (g1 := rst L2 σ1) (fun x hx => by
    have hxL1 := mem_L1_of_fixH h12 (x := (x : L2)) (fun g hg => congrArg Subtype.val (hx g hg))
    have hint : IsIntegral A (⟨((x : L2) : Ω), hxL1⟩ : L1) :=
      (isIntegral_algHom_iff ((IntermediateField.inclusion h12).restrictScalars A)
        (IntermediateField.inclusion h12).toRingHom.injective).1 x.2
    obtain ⟨s, rfl⟩ : ∃ s : integralClosure A L1, inclS h12 s = x := ⟨⟨_, hint⟩, rfl⟩
    have e : iota L2 ((rst L2 σ1)⁻¹ • inclS h12 s) = iota L1 (τ⁻¹ • s) := by
      rw [← map_inv, iota_rst_smul, iota_inclS, ← hσ1, ← map_inv, iota_rst_smul]
    show iota L2 ((rst L2 σ1)⁻¹ • inclS h12 s) ∈ Q ↔ iota L2 (inclS h12 s) ∈ Q
    rw [e, iota_inclS]
    exact smul_mem_iff_of_mem_inertia (QL Q L1) (inv_mem hτ) s)
  obtain ⟨σh, hσh⟩ := rst_surjective L2 h
  refine ⟨σh * σ1, ?_, ?_⟩
  · rw [map_mul, hσh]
    exact mem_inertia_of_forall k h0 hk L2 _ hst
  · rw [map_mul, hσ1, rst_eq_one_of_fixH h12 (by rw [hσh]; exact hh), one_mul]

end Tow

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_LocVan =====
section

/-!
# S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants

`G` a profinite group, `ρ : G → End_Λ(M)`, `I ≤ G` a subgroup and `P ≤ I` a subgroup normalised by `I` which is
*pro-(unit in `Λ`)*: every open normal subgroup of `G` meets `P` in a subgroup whose index is a unit of `Λ`
(`ProUnit`; a pro-`p` group with `p` invertible in `Λ` is an example). Hypothesis W: `M^P = 0`.

* `exists_cobdry_on`: a cocycle vanishing on an open normal subgroup is a coboundary on `P` (averaging over the
  finite quotient `P/(P ∩ N)`, whose order is a unit of `Λ`);
* **`cobdry_of_wild`**: under W every locally constant cocycle is a coboundary on `I`
  (`c(πg) = c(g(g⁻¹πg))` puts `c(g) - (gm - m)` into `M^P = 0`);
* **`exists_fixed_lift_of_wild`**: an extension `0 → M → E → Λ → 0` of representations with open kernel on `E`
  has an `I`-fixed lift of `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtCompact

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable {ρ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Fixed lift.** An extension `0 → M → E → Λ → 0` of representations (open kernel on `E`) has an `I`-fixed lift
of `1` when `P ⊴ I` is pro-(unit in `Λ`) and `M^P = 0`. -/
theorem exists_fixed_lift_of_wild {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
    {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ} (h : IsRepExt ρ ρE i p) (hρE : IsOpen (ρE.ker : Set G)) (w : E)
    (hw : p w = 1) (I P : Subgroup G) (hPn : ∀ g ∈ I, ∀ π ∈ P, g⁻¹ * π * g ∈ P) (hP : ProUnit Λ P)
    (hM : ∀ m : M, (∀ π ∈ P, ρ π m = m) → m = 0) : ∃ w' : E, p w' = 1 ∧ ∀ g ∈ I, ρE g w' = w' := by
  have hcl : IsLocallyConstant (extCocycle h w) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (ρE.ker : Set G), hρE.preimage (continuous_const.mul continuous_id),
      by simp, fun y hy => h.inj ?_⟩
    have hy' : ρE (x⁻¹ * y) = 1 := hy
    have hxy : ρE y = ρE x := by
      rw [show y = x * (x⁻¹ * y) by group, map_mul, hy', mul_one]
    rw [i_extCocycle, i_extCocycle, hxy]
  obtain ⟨m, hm⟩ := cobdry_of_wild (isCocycle_extCocycle h w) hcl I P hPn hP hM
  have hpi : p (i m) = 0 := by
    have : i m ∈ LinearMap.ker p := h.exact ▸ LinearMap.mem_range_self i m
    exact this
  refine ⟨w - i m, by rw [map_sub, hw, hpi, sub_zero], fun g hg => ?_⟩
  have hi : ρE g (i m) = i (ρ g m) := (LinearMap.congr_fun (h.equiv_i g) m).symm
  have hw' : ρE g w = w + i (extCocycle h w g) := by rw [i_extCocycle]; abel
  rw [map_sub, hi, hw', hm g hg, map_sub]
  abel

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AbsWild_Def =====
section

/-!
# S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`

`Pw0 K k h0 hk := ⨅ L, (W L Q).comap (rst L)` over all finite Galois `L ⊆ Ω` (`Ω / K` Galois). Then

* `exists_iota_eq`: every `y ∈ integralClosure A Ω` lies in some `S_L`;
* `pw0_stab`: elements of `Pw0` stabilise `Q` (they are in every finite-level inertia group);
* `pw0_normal`: `Pw0` is normalised by the stabiliser of `Q` (restrictions lie in the inertia groups of the
  `Q_L`, which normalise the `W L Q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Def

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

variable (K) in
/-- **The absolute wild inertia** `Pw0 = ⨅ L, (W L Q).comap (rst L) ⊆ Gal(Ω/K)`. -/
def Pw0 : Subgroup (Ω ≃ₐ[K] Ω) :=
  ⨅ L : FiniteGaloisIntermediateField K Ω, (W k h0 hk L).comap (rst L)

theorem mem_Pw0 {π : Ω ≃ₐ[K] Ω} : π ∈ Pw0 K k h0 hk ↔ ∀ L, rst L π ∈ W k h0 hk L :=
  Subgroup.mem_iInf

/-- **`Pw0` stabilises `Q`.** -/
theorem pw0_stab {π : Ω ≃ₐ[K] Ω} (hπ : π ∈ Pw0 K k h0 hk) (y : integralClosure A Ω) :
    π • y ∈ Q ↔ y ∈ Q := by
  obtain ⟨L, s, rfl⟩ := exists_iota_eq (K := K) y
  have hI := W_le_inertia k h0 hk L ((mem_Pw0 (K := K) k h0 hk).1 hπ L)
  rw [← iota_rst_smul]
  exact smul_mem_iff_of_mem_inertia (QL Q L) hI s

include h0 hk in
/-- An element of `Gal(Ω/K)` stabilising `Q` restricts into every finite-level inertia group. -/
theorem rst_mem_inertia_of_stab {σ : Ω ≃ₐ[K] Ω} (hσ : ∀ y : integralClosure A Ω, σ • y ∈ Q ↔ y ∈ Q)
    (L : FiniteGaloisIntermediateField K Ω) : rst L σ ∈ (QL Q L).inertia (L ≃ₐ[K] L) :=
  mem_inertia_of_forall k h0 hk L _ fun x => by
    show iota L (rst L σ • x) ∈ Q ↔ iota L x ∈ Q
    rw [iota_rst_smul]
    exact hσ _

/-- **`Pw0` is normalised by the stabiliser of `Q`.** -/
theorem pw0_normal {σ : Ω ≃ₐ[K] Ω} (hσ : ∀ y : integralClosure A Ω, σ • y ∈ Q ↔ y ∈ Q)
    {π : Ω ≃ₐ[K] Ω} (hπ : π ∈ Pw0 K k h0 hk) : σ⁻¹ * π * σ ∈ Pw0 K k h0 hk := by
  rw [mem_Pw0 (K := K) k h0 hk] at hπ ⊢
  intro L
  rw [map_mul, map_mul, map_inv]
  exact conj_mem_W k h0 hk L (rst_mem_inertia_of_stab k h0 hk hσ L) (hπ L)

end Def

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Onto =====
section

/-!
# S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)

* `exists_pw0_rst`: every `τ ∈ W L` is `rst L σ` for some `σ ∈ Pw0` (finite-intersection property in the
  compact group `Gal(Ω/K)`; the closed sets `{σ | rst L' σ ∈ W L' ∧ rst L σ = τ}` are nonempty by
  `exists_rst_W` and decrease along `⊔` by `rst_mem_W_of_le`);
* `proUnit_pw0`: for `N` open normal, `N = ker (rst L)` for a finite Galois `L` (infinite Galois theory), so
  `(Pw0 : Pw0 ∩ N) = |rst L (Pw0)|` divides `|W L|`, which is prime to `l`; with `l ^ m = 0` in `Λ` it is a unit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Onto

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **`Pw0` is pro-(prime to `l`)**: `ProUnit Λ Pw0` when `l ≠ p` and `l ^ m = 0` in `Λ`. -/
theorem proUnit_pw0 (Λ : Type*) [CommRing Λ] {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) : EtH2W.ProUnit Λ (Pw0 K k h0 hk) := by
  intro N hN hNn
  have hcl : IsClosed (N : Set (Ω ≃ₐ[K] Ω)) := Subgroup.isClosed_of_isOpen N hN
  let F : IntermediateField K Ω := IntermediateField.fixedField N
  have hFN : F.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hcl⟩
  have hfg : FiniteDimensional K F ∧ IsGalois K F :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois F).1
      ⟨by rw [hFN]; exact hN, by rw [hFN]; exact hNn⟩
  have := hfg.1
  have := hfg.2
  let L : FiniteGaloisIntermediateField K Ω := ⟨F⟩
  have hker : (rst L).ker = N := by
    rw [← hFN]
    exact IntermediateField.restrictNormalHom_ker F
  let f : Pw0 K k h0 hk →* (L ≃ₐ[K] L) := (rst L).comp (Pw0 K k h0 hk).subtype
  have hsub : N.subgroupOf (Pw0 K k h0 hk) = f.ker := by
    rw [← hker]
    exact MonoidHom.comap_ker _ _
  have hle : f.range ≤ W k h0 hk L := by
    rintro _ ⟨x, rfl⟩
    exact (mem_Pw0 (K := K) k h0 hk).1 x.2 L
  rw [hsub, Subgroup.index_ker]
  refine isUnit_natCast_of_not_dvd hl hΛ fun hd => not_dvd_card_W k h0 hk L (p := p) hl hlp ?_
  exact hd.trans (Subgroup.card_dvd_of_le hle)

end Onto

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_Leray =====
section

/-!
# S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`), a variant of `LerayG.H_push_two_eq_zero'` that needs
`Ext²(B, N) = 0` for the one object `N` only (not for all objects):
* **`LerayG.H_push_two_eq_zero_of`**: `Ext²(A, R N) = 0` when `Ext²(B, N) = 0` and every `A`-section of `R¹R N`
  lifts to `R (I/N)`;
* `LerayG.H_push_two_eq_zero_of_epi`: the same when `R I ⟶ R (I/N)` is an epimorphism (`R¹R N = 0`).
Specialised to `pull g ⊣ push g` (étale cohomology `H Λ`):
* **`H_push_two_eq_zero_of_epi`**: `H²(X, g_* N) = 0` when `H²(Y, N) = 0` and `g_* I ⟶ g_* (I/N)` is epi.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms]
  [L.PreservesMonomorphisms] {A : C} {B : D} (eAB : L.obj A ≅ B) [HasExt.{w} C] [HasExt.{w} D]

include adj eAB in
/-- **`Ext²(A, R N) = 0`** when `Ext²(B, N) = 0` and every `A`-section of `R¹R N` lifts to `R (I/N)`. -/
theorem H_push_two_eq_zero_of (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0)
    (hs : ∀ b : A ⟶ R1 R N, ∃ a : A ⟶ R.obj (Qt N), a ≫ cokernel.π (pushπ R N) = b)
    (e : Ext.{w} A (R.obj N) 2) : e = 0 := by
  have : Injective (presA R N).X₂ := injective_push adj (Injective.under N)
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presA_shortExact adj N) e
    (Ext.eq_zero_of_injective _) (show 1 + 1 = 2 from rfl)
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presB_shortExact R N) x₃
    (H_push_one_eq_zero adj eAB (Qt N) (H_Qt_one_eq_zero_of N h2) _) (show 0 + 1 = 1 from rfl)
  obtain ⟨a, ha⟩ := hs (Ext.homEquiv₀ y)
  have hy : y = (Ext.mk₀ a).comp (Ext.mk₀ (cokernel.π (pushπ R N))) (zero_add 0) := by
    rw [Ext.mk₀_comp_mk₀, ha, Ext.mk₀_homEquiv₀_apply]
  have hc : (Ext.mk₀ (cokernel.π (pushπ R N))).comp (presB_shortExact R N).extClass (zero_add 1) = 0 :=
    (presB_shortExact R N).comp_extClass
  rw [hy, Ext.comp_assoc_of_second_deg_zero, hc, Ext.comp_zero, Ext.zero_comp]

include adj eAB in
/-- `Ext²(A, R N) = 0` when `Ext²(B, N) = 0` and `R I ⟶ R (I/N)` is an epimorphism. -/
theorem H_push_two_eq_zero_of_epi (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0) (hepi : Epi (pushπ R N))
    (e : Ext.{w} A (R.obj N) 2) : e = 0 :=
  H_push_two_eq_zero_of adj eAB N h2
    (fun _ => ⟨0, (isZero_cokernel_of_epi (pushπ R N)).eq_of_tgt _ _⟩) e

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {Λ : Type u} [CommRing Λ]

/-- **`H²(X, g_* N) = 0`** when `H²(Y, N) = 0` and `g_* I ⟶ g_* (I/N)` is an epimorphism (`R¹g_* N = 0`). -/
theorem H_push_two_eq_zero_of_epi (N : EtSh Λ Y) (h2 : ∀ e : H Λ N 2, e = 0)
    (hepi : Epi (LerayG.pushπ (push g Λ) N)) (e : H Λ ((push g Λ).obj N) 2) : e = 0 := by
  have := LerayG.pzm (pullAdj g Λ)
  exact LerayG.H_push_two_eq_zero_of_epi (pullAdj g Λ) (pullConst Λ g (ModuleCat.of Λ Λ)) N h2 hepi e

end RamanujanPetersson.EtH2W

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

instance isIso_indMap : IsIso (indMap (C := C) (V := V) Λ) := by
  have : ∀ U : ((SX A).Etale)ᵒᵖ, IsIso ((indMap (C := C) (V := V) Λ).hom.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2 (indMap_bijective Λ U.unop)
  have : IsIso (indMap (C := C) (V := V) Λ).hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf _ _).map (indMap (C := C) (V := V) Λ)) := by assumption
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- **`F_{Ind V} ≅ SV = π_* π^* V_X`.** -/
def indIso : FV C Λ (indRep (C := C) (V := V) Λ) ≅ SV C Λ V := asIso (indMap Λ)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_KumLoc =====
section

/-!
# S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)

* `LocGen x π`: `π ∈ x` generates `x` near `x` (`s * x ⊆ (π)` for some `s ∉ x`);
* `LocPow d y π`: near `y`, `π` is a unit times a `d`-th power (`π * s ^ n = w * t ^ d`, `s, w ∉ y`);
* `KumUnif A d`: every nonzero prime `x` has a `π` with `LocGen x π` and `LocPow d y π` at every other `y`
  (the class group of a Dedekind `A` is `d`-divisible: `div π = x + d D`);
* **`exists_mul_eq_unit_mul_pow'`**, **`exists_lf'`**: `KumEt.exists_mul_eq_unit_mul_pow` and `LFq.exists_lf` for a
  prime `x` with `LocGen x π` in place of `x = (π)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

section LF

end LF

section LFq

variable {A B Ω : Type} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
  [Field Ω] [Algebra A Ω]

/-- **Local factorisation after `φ`** at a prime over `x` with `LocGen x π`. -/
theorem exists_lf' (φ : B →ₐ[A] Ω) (P₀ : Ideal B) [P₀.IsPrime] (hker : RingHom.ker φ ≤ P₀) (x : Ideal A) (π : A)
    (hP₀ : P₀.comap (algebraMap A B) = x) (hπx : LocGen x π) (hπ : algebraMap A Ω π ≠ 0) {c : B}
    (hc : φ c ≠ 0) :
    ∃ (n : ℕ) (v s : B), v ∉ P₀ ∧ s ∉ P₀ ∧ φ s * φ c = φ v * algebraMap A Ω π ^ n := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : x.IsPrime := hP₀ ▸ Ideal.comap_isPrime (algebraMap A B) P₀
  have hJ : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hmk : RingHom.ker (Ideal.Quotient.mk (RingHom.ker φ)) ≤ P₀ := by rw [Ideal.mk_ker]; exact hker
  have hw : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hmk
  have hcm : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).comap (Ideal.Quotient.mk (RingHom.ker φ)) = P₀ := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hmk
  have hwA : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).comap (algebraMap A (B ⧸ RingHom.ker φ)) = x := by
    rw [IsScalarTower.algebraMap_eq A B (B ⧸ RingHom.ker φ), ← Ideal.comap_comap, Ideal.Quotient.algebraMap_eq,
      hcm, hP₀]
  have hmem : ∀ z : B, Ideal.Quotient.mk (RingHom.ker φ) z = 0 ↔ φ z = 0 := fun z => by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact RingHom.mem_ker
  have hπ' : algebraMap A (B ⧸ RingHom.ker φ) π ≠ 0 := by
    rw [← Ideal.Quotient.mk_algebraMap]
    intro h
    rw [hmem, AlgHom.commutes] at h
    exact hπ h
  have hc' : Ideal.Quotient.mk (RingHom.ker φ) c ≠ 0 := fun h => hc ((hmem c).1 h)
  obtain ⟨n, v', s', hv, hs, heq⟩ := exists_mul_eq_unit_mul_pow' x π hπx _ hwA hπ' hc'
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
  refine ⟨n, v, s, fun h => hv (Ideal.mem_map_of_mem _ h), fun h => hs (Ideal.mem_map_of_mem _ h), ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, ← map_pow, ← map_mul, Ideal.Quotient.eq, RingHom.mem_ker,
    map_sub, sub_eq_zero, map_mul, map_mul, map_pow, AlgHom.commutes] at heq
  exact heq

end LFq

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc2 =====
section

/-!
# S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group

For `E ⊆ k` and `α ∈ Ω = (k(X))^alg` (scoped instances `E(X) → Ω` by `ratE`, `E[X] → Ω`):
* `Fun E α := E(X)⟮α⟯ ⊆ Ω`, with the function-field package over `E` (towers `towerFunPR`, `towerFunEP`);
* `classGroup_fbar`: for `KF` the constant field of `Fun E α` and `l ≠ char`, every class of
  `ClassGroup (Rfin k̄ (Fun · k̄))` (inside `Ω`) is an `l`-th power (`pic0K_divisible` + `ClDiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

-- (AuxSheaf G0) pack env also has Lefschetz.algPolyKc; prefer the lib env's PicDescent.algebra_polyK
attribute [local instance 2000] RamanujanPetersson.PicDescent.algebra_polyK in
/-- **The geometric class group is `l`-divisible** (`k̄ = alg. closure of KF in Ω`, `F̄ = Fun · k̄`). -/
theorem classGroup_fbar (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
    [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]
    (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
    (c : ClassGroup (Rfin (JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)))
      (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))))) :
    ∃ c', c' ^ l = c := by
  have hk := PicDescent.constField_K E (Fun E α)
  have hdiv := CupDuality.pic0K_divisible (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) hk l
    (not_dvd_card E α l hl) 1
  exact ClDiv.classGroup_pow_surj (fun x hx => by simpa using hdiv x hx) c

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc4 =====
section

/-!
# S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`

* `eLF : L ≃+* F̄` and the coercion lemmas `coe_algebraMap_L`, `coe_eLF`, `coe_X`;
  `comp_eq` and `classGroup_div` (the `l`-divisibility of `ClassGroup (integralClosure k[X] L)`) are in `Desc5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

/-- `L ≃ F̄` (the same elements of `Ω`). -/
def eLF (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (hL : L = (RatFunc k)⟮α⟯) :
    L ≃+* JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) where
  toFun z := ⟨z.1, (mem_Fbar_iff (Fp := Fp) E α L hL z.1).2 z.2⟩
  invFun z := ⟨z.1, (mem_Fbar_iff (Fp := Fp) E α L hL z.1).1 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Final

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtH2W_Loc =====
section

/-!
# S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts

`k` algebraically closed, `t` a closed point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `FixAt k t jI G'`: on every etale chart `Spec B ⟶ A¹` (`B` a domain) and every point `v` over `t`, every lisse
  extension of `Λ` by `G'` (pulled back to `Spec B ×_{A¹} U`) has an `II B v`-fixed generic lift of `1`;
* `exists_pre_of_natIso`: preimages transported along a natural isomorphism;
* `exists_gg_lift`: on one chart, global germs of `j_* Q` lift through `j_* I` (`exists_lift_of_fix'`, `pushResBC`);
* **`epi_stalk_of_fixAt`**: for `0 → G' → I → Q → 0` on `U` with `G'` lisse, `FixAt` makes `(jI_* I)_t̄ → (jI_* Q)_t̄`
  onto (germs, `GenPt.exists_chart_lift`, `germ_mem_range`);
* **`locInf_of_fixAt`**: hence `LocInf k G` for `G` lisse on `A¹`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- On one etale chart over `t`, global germs of `jI_* Q` lift through `jI_* I`. -/
theorem exists_gg_lift (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap k[X] B) = ⊥ →
      P₂.asIdeal.comap (algebraMap k[X] B) = ⊥ → P₁ = P₂)
    (v : Spec (CommRingCat.of B)) (ht : IsClosed ({chMap k B v} : Set (A1 k)))
    {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] [Nonempty U]
    (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (hfix : FixAt k (chMap k B v) jI S.X₁)
    (z0 : ((res (chMap k B) Λ).obj ((push jI Λ).obj S.X₃)).obj.obj (op (etId _))) :
    ∃ y, (((geomPtAt v).stalkF Λ).map ((res (chMap k B) Λ).map ((push jI Λ).map S.g))).hom y =
      GGerm.gg (geomPtAt v) _ z0 := by
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨v⟩
  have : IsDedekindDomain B := isDedekindDomain_of_uniq k B huniq
  let _ : Algebra k B := ((algebraMap k[X] B).comp (algebraMap k k[X])).toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have hv : IsClosed ({v} : Set (Spec (CommRingCat.of B))) := Cech.isClosed_pt (T := LT.specEt k[X] B) v ht
  have : Nonempty (pullback (chMap k B) jI : Scheme.{0}) := by
    obtain ⟨p, ⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_preirreducible_inter
      (chMap k B).isOpenMap.isOpen_range jI.isOpenEmbedding.isOpen_range ⟨_, v, rfl⟩
      (Set.range_nonempty _)
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y (hx.trans hy.symm)
    exact ⟨z⟩
  obtain ⟨y, hy⟩ := exists_lift_of_fix' k B v hv (pullback.fst (chMap k B) jI)
    (S.map (res (pullback.snd (chMap k B) jI) Λ)) (hS.map_of_exact _) (PushBC.isLisse_res _ hG)
    (PtSec.ofSec ((((PushBC.pushResBC (chMap k B) jI Λ).hom.app S.X₃).hom.app
      (op (etId _))).hom z0)) (hfix B v rfl)
  refine exists_pre_of_natIso _ (PushBC.pushResBC (chMap k B) jI Λ) S.g
    (GGerm.gg (geomPtAt v) _ z0) ⟨y, hy.trans ?_⟩
  rw [GGerm.map_gg, gg_eq_ofSec]
  rfl

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IFld =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)

`B` an `A`-algebra with `A → B → Ω` (`Ω` a field algebraic over `A`), `PB` a prime of `integralClosure B Ω` and
`Q := PB ∩ integralClosure A Ω`. Assume `B_f` is standard étale over `A` for some `f ∉ PB` and that every element of
`integralClosure A Ω` is congruent modulo `PB` to an element of `A` (residue field of the base point algebraically
closed). Then every `A`-automorphism `ρ` of `Ω` stabilizing `Q` fixes `B` pointwise (`fix_of_stab`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtH2W.IFld

open RamanujanPetersson.EtCompact.SpecLift

variable {A B Ω : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  [Field Ω] [Algebra A Ω] [Algebra B Ω] [IsScalarTower A B Ω]

/-- HEADLINE: an `A`-automorphism of `Ω` stabilizing `Q = PB ∩ integralClosure A Ω` fixes `B` pointwise. -/
theorem fix_of_stab [Algebra.IsAlgebraic A Ω] (hA : ∀ a : A, algebraMap A Ω a = 0 → a = 0)
    (PB : Ideal (integralClosure B Ω)) [PB.IsPrime]
    (hstd : ∃ f : B, algebraMap B (integralClosure B Ω) f ∉ PB ∧
      Algebra.IsStandardEtale A (Localization.Away f))
    (hres : ∀ x : integralClosure A Ω, ∃ a : A, eT x - algebraMap A (integralClosure B Ω) a ∈ PB)
    (ρ : Ω ≃ₐ[A] Ω) (hρ : ∀ x : integralClosure A Ω, eT (galB ρ x) ∈ PB ↔ eT x ∈ PB) (b : B) :
    ρ (algebraMap B Ω b) = algebraMap B Ω b := by
  obtain ⟨f, hf, hstd⟩ := hstd
  let P0 : StandardEtalePresentation A (Localization.Away f) := hstd.nonempty_standardEtalePresentation.some
  have : IsFractionRing (integralClosure A Ω) Ω := integralClosure.isFractionRing_of_algebraic hA
  have : IsIntegrallyClosed (integralClosure A Ω) :=
    (IsIntegrallyClosed.integralClosure_eq_bot_iff Ω).mp integralClosure_idem
  let O := Localization.AtPrime PB
  have hloc : IsLocalRing O := inferInstance
  let ι : integralClosure B Ω →ₐ[A] O := IsScalarTower.toAlgHom A (integralClosure B Ω) O
  have hι : Function.Injective ι :=
    IsLocalization.injective (M := PB.primeCompl) O (Ideal.primeCompl_le_nonZeroDivisors PB)
  let α : integralClosure A Ω →ₐ[A] O := ι.comp eT
  have heT : Function.Injective (eT (A := A) (B := B) (Ω := Ω)) := fun x y h => by
    apply Subtype.ext
    have h' := congrArg (fun z : integralClosure B Ω => (z : Ω)) h
    simpa only [eT_coe] using h'
  have hα : Function.Injective α := hι.comp heT
  have hfu : IsUnit (algebraMap B O f) := by
    rw [IsScalarTower.algebraMap_apply B (integralClosure B Ω) O]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff O PB _).mpr hf
  let β0 : Localization.Away f →+* O := IsLocalization.Away.lift f hfu
  let β : Localization.Away f →ₐ[A] O :=
    { β0 with
      commutes' := fun a => by
        show β0 (algebraMap A (Localization.Away f) a) = algebraMap A O a
        rw [IsScalarTower.algebraMap_apply A B (Localization.Away f), IsLocalization.Away.lift_eq,
          ← IsScalarTower.algebraMap_apply] }
  have hβ : ∀ c : B, β (algebraMap B (Localization.Away f) c) = ι (algebraMap B (integralClosure B Ω) c) := by
    intro c
    show β0 _ = _
    rw [IsLocalization.Away.lift_eq]
    exact IsScalarTower.algebraMap_apply B (integralClosure B Ω) O c
  have hτ : ∀ x, α (galE ρ x - x) ∈ IsLocalRing.maximalIdeal O := by
    intro x
    show ι (eT (galE ρ x - x)) ∈ IsLocalRing.maximalIdeal O
    rw [show ι (eT (galE ρ x - x)) = algebraMap (integralClosure B Ω) O (eT (galE ρ x - x)) from rfl,
      IsLocalization.AtPrime.to_map_mem_maximal_iff O PB]
    obtain ⟨a, ha⟩ := hres x
    have h1 : eT (galB ρ (x - algebraMap A (integralClosure A Ω) a)) ∈ PB := by
      rw [hρ, map_sub, AlgHom.commutes]
      exact ha
    rw [map_sub, AlgHom.commutes, map_sub, AlgHom.commutes] at h1
    have h2 : eT (galE ρ x - x) = (eT (galB ρ x) - algebraMap A (integralClosure B Ω) a) -
        (eT x - algebraMap A (integralClosure B Ω) a) := by
      rw [map_sub, show eT (galE ρ x) = eT (galB ρ x) from rfl]
      abel
    rw [h2]
    exact PB.sub_mem h1 ha
  obtain ⟨y, hy0, hyi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) (algebraMap B Ω b)).exists_integral_multiple
  let x : integralClosure A Ω := ⟨y • algebraMap B Ω b, hyi⟩
  have hxr : α x = β (algebraMap B (Localization.Away f) (algebraMap A B y * b)) := by
    rw [hβ]
    show ι (eT x) = _
    congr 1
    apply Subtype.ext
    show y • algebraMap B Ω b = ((algebraMap B (integralClosure B Ω) (algebraMap A B y * b) : _) : Ω)
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A B Ω, ← map_mul]
    rfl
  have hfix := IFix.fix_of_eq P0 α hα β (galE ρ) hτ x _ hxr
  have h3 : ρ (y • algebraMap B Ω b) = y • algebraMap B Ω b := congrArg Subtype.val hfix
  rw [map_smul, Algebra.smul_def, Algebra.smul_def] at h3
  have hy : algebraMap A Ω y ≠ 0 := fun h => hy0 (hA y h)
  exact mul_left_cancel₀ hy h3

end RamanujanPetersson.EtH2W.IFld

end

end

-- ===== S4.Def_RP_EtH2W_IStab =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs

For `A → B` injective and étale, `v ∈ Spec B`, put `QA := fA⁻¹ (PP B v)`, a prime of `integralClosure A Ω_A`
over `gM v` (`QA_comap`), where `fA x = EE x`. Then `phi` maps `II B v` into the stabilizer of `QA`
(`phi_mem_stab`), and, when every element of `integralClosure B Ω_B` is congruent mod `PP B v` to an element
of `A` (trivial residue extension), every element of that stabilizer is in the range of `phi`
(`exists_phi_of_stab`, through `IFld.fix_of_stab` and `IPl.exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IStab

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/- Low priority, so that `GenPt.algS` stays the instance on `Ω_A` (else `algAB A A` competes). -/
attribute [local instance 10] algAB

attribute [local instance] towerAB

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- `EE` as an `A`-algebra isomorphism. -/
def Ealg : (GenPt.genS A).Ω ≃ₐ[A] (GenPt.genS B).Ω :=
  AlgEquiv.ofRingEquiv (f := EE A B hAB) fun a => EE_algebraMap A B hAB a

include hAB in
theorem isAlg_B : Algebra.IsAlgebraic A (GenPt.genS B).Ω := by
  have := isAlg_A A
  exact Algebra.IsAlgebraic.of_injective (Ealg A B hAB).symm.toAlgHom (Ealg A B hAB).symm.injective

/-- `integralClosure A Ω_A → integralClosure B Ω_B`, `x ↦ EE x`. -/
def fA : integralClosure A (GenPt.genS A).Ω →+* integralClosure B (GenPt.genS B).Ω :=
  (IFld.eT (A := A) (B := B) (Ω := (GenPt.genS B).Ω)).toRingHom.comp
    (Ealg A B hAB).mapIntegralClosure.toRingEquiv.toRingHom

theorem fA_coe (x : integralClosure A (GenPt.genS A).Ω) :
    ((fA A B hAB x : integralClosure B (GenPt.genS B).Ω) : (GenPt.genS B).Ω) = EE A B hAB x := rfl

/-- The prime of `integralClosure A Ω_A` below `PP B v`. -/
def QA (v : Spec (CommRingCat.of B)) : Ideal (integralClosure A (GenPt.genS A).Ω) := (GenPt.PP B v).comap (fA A B hAB)

instance QA_isPrime (v : Spec (CommRingCat.of B)) : (QA A B hAB v).IsPrime := Ideal.comap_isPrime _ _

theorem QA_comap (v : Spec (CommRingCat.of B)) :
    (QA A B hAB v).comap (algebraMap A (integralClosure A (GenPt.genS A).Ω)) = (gM A B v).asIdeal := by
  ext a
  rw [Ideal.mem_comap, QA, Ideal.mem_comap]
  have e : fA A B hAB (algebraMap A (integralClosure A (GenPt.genS A).Ω) a) =
      algebraMap B (integralClosure B (GenPt.genS B).Ω) (algebraMap A B a) :=
    Subtype.ext (EE_algebraMap A B hAB a)
  rw [e, ← Ideal.mem_comap, ← GenPt.PP_ker, RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]
  rfl

/-- HEADLINE: `phi` maps the inertia `II B v` into the stabilizer of `QA`. -/
theorem phi_mem_stab (v : Spec (CommRingCat.of B)) (σ : Gal (GenBr.genPt B)) (hσ : σ ∈ GenPt.II B v)
    (y : integralClosure A (GenPt.genS A).Ω) :
    galB (GenPt.conj A (phi A B hAB σ)) y ∈ QA A B hAB v ↔ y ∈ QA A B hAB v := by
  have e : fA A B hAB (galB (GenPt.conj A (phi A B hAB σ)) y) = galB (GenPt.conj B σ) (fA A B hAB y) := by
    apply Subtype.ext
    rw [fA_coe, galB_coe, galB_coe, fA_coe, conj_phi, RingEquiv.apply_symm_apply]
  rw [QA, Ideal.mem_comap, Ideal.mem_comap, e]
  exact (GenPt.mem_II B v σ).mp hσ _

end RamanujanPetersson.EtH2W.IStab

end

end

-- ===== S4.Def_RP_AbsWild_Cnj =====
section

/-!
# S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`

`Ω_A = (genS A).Ω = SeparableClosure κ0` with `κ0 = Frac A`.

* `conjK : Gal(genPt A) ≃* Gal(Ω_A/κ0)` (conjugation by `sepE`), with `conjK_open` (the `IPro.phi_open` pattern);
* `Pw A k h0 hk := (Pw0 κ0 k h0 hk).comap conjK`, with **`pw_stab`**, **`pw_normal`**, **`proUnit_pw`** and
  **`exists_pw_restr`** (`Pw` maps onto every finite-level `W L`);
* `A = k[X]`, `t` closed: `PwT k t ht Q hQ hQt` and **`wildBase_of_pw`**: `WildBase t jI G'` as soon as every
  `Pw`-invariant stalk element vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.AbsWild

section Cnj

end Cnj

section Pw

variable (A : Type) [CommRing A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈
    Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))

/-- **The absolute wild inertia** `Pw ⊆ Gal(genPt A)`: the `conjK`-pullback of `Pw0 = ⨅ L, rst⁻¹ (W L)`. -/
def Pw : Subgroup (Gal (GenBr.genPt A)) :=
  (Pw0 (EtCompact.GenFrac.κ0 A) k h0 hk).comap (conjK A).toMonoidHom

theorem mem_Pw {π : Gal (GenBr.genPt A)} :
    π ∈ Pw A k h0 hk ↔ conjK A π ∈ Pw0 (EtCompact.GenFrac.κ0 A) k h0 hk :=
  Iff.rfl

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **`Pw` at a prime `Q` over a closed point `t` of `A¹_k`.** -/
def PwT (t : Spec (CommRingCat.of k[X])) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X]))))
    (Q : Ideal (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime)
    (hQt : Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) = t.asIdeal) :
    Subgroup (Gal (GenBr.genPt k[X])) :=
  haveI := hQ
  Pw k[X] k (h0_of_over ht hQt) (hk_of_over k ht hQt)

end Base

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AuxSheaf_Cmp =====
section

/-!
# S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`

For `M₁, M₂ ≤ maxUnram` (finite Galois over `K = F_q(T)`), the joint restriction
`cmpPi : π₁ → range (res₁ × res₂)` has kernel the fixing subgroup of `M₁ ⊔ M₂`
(`cmpPi_eq_one_iff`, the `hπM` input of GOS-C's `k4_h1c` for `Mf := M₁ ⊔ M₂`), is onto and has
open kernel. `restrict_sup` is the field-theory step `restrict (M₁ ⊔ M₂) = restrict M₁ ⊔ restrict M₂`.
-/

set_option autoImplicit false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS

section Cmp

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]
  (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

/-- `cmpPi σ = 1` iff `σ` fixes `M₁ ⊔ M₂` (GOS-C's `hπM` for `Mf := M₁ ⊔ M₂`). -/
theorem cmpPi_eq_one_iff (h : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (σ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    cmpPi Fq h1 h2 σ = 1 ↔ σ ∈ (IntermediateField.restrict h).fixingSubgroup := by
  rw [prodR_eq_one_iff, resPt_eq_one_iff Fq h1, resPt_eq_one_iff Fq h2, restrict_sup h1 h2 h,
    IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]

end Cmp

end RamanujanPetersson.AuxSheaf


end

-- ===== S4.Def_RP_EtH2W_ASR =====
section

/-!
# S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia

For `y ∈ Ω` with `y^q - y = g ∈ K` and `v_P(g) = -N` (`1 ≤ N`, `gcd(N, q) = 1`):

* `asFld`: `K⟮y⟯` is a finite Galois subextension of `Ω` (every `σ` moves `y` by a constant of `F_q`);
* `as_card_inertia`: above `P` it is totally ramified of degree `q` (`K`-model copy of `Swan.as_inertia_val`);
* **`exists_pw0_shift`** / **`exists_pw_shift`**: for every `c ∈ F_q` some `σ` in the absolute wild inertia
  (`AbsWild.Pw0` / `AbsWild.Pw`) maps `y` to `y + c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W

section Shift

end Shift

section Gen

end Gen

section Count

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

include hk ιq in
/-- **Total ramification** (`K`-model copy of `Swan.as_inertia_val`): `|inertia| = |Gal(L/K)| = q`. -/
theorem as_card_inertia (L : FiniteGaloisIntermediateField K Ω) {y : L} {g : K} {N : ℕ}
    (hy : y ^ Fintype.card Fq - y = algebraMap K L g)
    (hg : Swan.adicAdd ((AbsWild.QLh h0 L).under A) g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (hgen : ∀ σ : L ≃ₐ[K] L, σ y = y → σ = 1) :
    Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) = Fintype.card Fq ∧
      Nat.card (L ≃ₐ[K] L) = Fintype.card Fq := by
  have := AbsWild.perfectField_QLh_under k h0 hk L
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have he1 : 1 ≤ Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) := Nat.card_pos
  have heG : Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) ≤ Nat.card (L ≃ₐ[K] L) :=
    Subgroup.card_le_card_group _
  have hGq : Nat.card (L ≃ₐ[K] L) ≤ Fintype.card Fq := by
    choose d hd using as_exists_shift Fq ιq hy
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective d (as_shift_injective Fq ιq hgen d hd)
  have hF : Swan.adicAdd (AbsWild.QLh h0 L) (algebraMap K L g) =
      (((Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) : ℤ) * -(N : ℤ) : ℤ) : WithTop ℤ) :=
    AbsWild.adicAdd_algebraMap_eq' (A := A) (L ≃ₐ[K] L) (AbsWild.QLh h0 L) g (-(N : ℤ)) hg
  set e := Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) with he_def
  have hyF : algebraMap K L g = y ^ Fintype.card Fq - y := hy.symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), sub_zero, map_eq_zero_iff _ (algebraMap K L).injective] at hyF
    rw [hyF, AddValuation.map_zero] at hg
    exact WithTop.top_ne_coe hg
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff (Swan.adicAdd (AbsWild.QLh h0 L))).2 hy0)
  have hpow : Swan.adicAdd (AbsWild.QLh h0 L) (y ^ Fintype.card Fq) = ((Fintype.card Fq * m : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ← hm, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have heN : (1 : ℤ) ≤ (e : ℤ) * N := by
    have h1 : (1 : ℤ) ≤ e := by exact_mod_cast he1
    have h2 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hq' : (2 : ℤ) ≤ Fintype.card Fq := by exact_mod_cast hq
  have hm0 : m < 0 := by
    have hmin := AddValuation.map_sub (Swan.adicAdd (AbsWild.QLh h0 L)) (y ^ Fintype.card Fq) y
    rw [← hyF, hF, ← hm, hpow, ← WithTop.coe_min, WithTop.coe_le_coe] at hmin
    by_contra h
    have h := not_lt.1 h
    rcases min_le_iff.1 hmin with h' | h' <;> nlinarith
  have hlt : Swan.adicAdd (AbsWild.QLh h0 L) (y ^ Fintype.card Fq) <
      Swan.adicAdd (AbsWild.QLh h0 L) (-y) := by
    rw [AddValuation.map_neg, hpow, ← hm, WithTop.coe_lt_coe]; nlinarith
  have heq := hF
  rw [hyF, sub_eq_add_neg, AddValuation.map_add_eq_of_lt_left _ hlt, hpow, WithTop.coe_eq_coe] at heq
  have hdvd : Fintype.card Fq ∣ e * N := by
    have : ((Fintype.card Fq : ℕ) : ℤ) ∣ ((e * N : ℕ) : ℤ) := ⟨-m, by push_cast; linear_combination heq⟩
    exact Int.natCast_dvd_natCast.1 this
  have hqe : Fintype.card Fq ∣ e := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd
  have he : e = Fintype.card Fq := le_antisymm (heG.trans hGq) (Nat.le_of_dvd (by omega) hqe)
  exact ⟨he, le_antisymm hGq (he ▸ heG)⟩

end Count

section Cnj

open EtCompact.GenFrac

end Cnj

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_ASU =====
section

/-!
# S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)

For `L ⊆ Ω` generated over `K` by a root `y` of `y^q - y = g` with `v_P(g) = -N`, `1 ≤ N`, `(N, q) = 1`
(K-model copy of `Swan.infRamFn_constI_as`):

* `as_card_inertia_val`: `|I(Q_L)| = |Gal(L/K)| = q` and `v_{Q_L}(y) = -N`;
* `adicAdd_const`: nonzero constants `ιq c` have valuation `0`;
* **`as_constI`**: every `σ ≠ 1` in `I(Q_L)` has `i(σ) = N + 1` (`Swan.ramFn_i_of_as` with the uniformizer
  `t^m y^b`, `q m = 1 + N b`);
* `as_upper_top`, `as_upper_bot`: `I(Q_L)^v = ⊤` for `v ≤ N` and `= ⊥` for `v > N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W

section ASU

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

include hk ιq in
/-- `|I(Q_L)| = |Gal(L/K)| = q` and `v_{Q_L}(y) = -N` (`as_card_inertia` plus the valuation of `y`). -/
theorem as_card_inertia_val (L : FiniteGaloisIntermediateField K Ω) {y : L} {g : K} {N : ℕ}
    (hy : y ^ Fintype.card Fq - y = algebraMap K L g)
    (hg : Swan.adicAdd ((AbsWild.QLh h0 L).under A) g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (hgen : ∀ σ : L ≃ₐ[K] L, σ y = y → σ = 1) :
    Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) = Fintype.card Fq ∧
      Nat.card (L ≃ₐ[K] L) = Fintype.card Fq ∧
      Swan.adicAdd (AbsWild.QLh h0 L) y = ((-(N : ℤ) : ℤ) : WithTop ℤ) := by
  have := AbsWild.perfectField_QLh_under k h0 hk L
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have he1 : 1 ≤ Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) := Nat.card_pos
  have heG : Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) ≤ Nat.card (L ≃ₐ[K] L) :=
    Subgroup.card_le_card_group _
  have hGq : Nat.card (L ≃ₐ[K] L) ≤ Fintype.card Fq := by
    choose d hd using as_exists_shift Fq ιq hy
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective d (as_shift_injective Fq ιq hgen d hd)
  have hF : Swan.adicAdd (AbsWild.QLh h0 L) (algebraMap K L g) =
      (((Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) : ℤ) * -(N : ℤ) : ℤ) : WithTop ℤ) :=
    AbsWild.adicAdd_algebraMap_eq' (A := A) (L ≃ₐ[K] L) (AbsWild.QLh h0 L) g (-(N : ℤ)) hg
  set e := Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) with he_def
  have hyF : algebraMap K L g = y ^ Fintype.card Fq - y := hy.symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), sub_zero, map_eq_zero_iff _ (algebraMap K L).injective] at hyF
    rw [hyF, AddValuation.map_zero] at hg
    exact WithTop.top_ne_coe hg
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff (Swan.adicAdd (AbsWild.QLh h0 L))).2 hy0)
  have hpow : Swan.adicAdd (AbsWild.QLh h0 L) (y ^ Fintype.card Fq) = ((Fintype.card Fq * m : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ← hm, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have heN : (1 : ℤ) ≤ (e : ℤ) * N := by
    have h1 : (1 : ℤ) ≤ e := by exact_mod_cast he1
    have h2 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hq' : (2 : ℤ) ≤ Fintype.card Fq := by exact_mod_cast hq
  have hm0 : m < 0 := by
    have hmin := AddValuation.map_sub (Swan.adicAdd (AbsWild.QLh h0 L)) (y ^ Fintype.card Fq) y
    rw [← hyF, hF, ← hm, hpow, ← WithTop.coe_min, WithTop.coe_le_coe] at hmin
    by_contra h
    have h := not_lt.1 h
    rcases min_le_iff.1 hmin with h' | h' <;> nlinarith
  have hlt : Swan.adicAdd (AbsWild.QLh h0 L) (y ^ Fintype.card Fq) <
      Swan.adicAdd (AbsWild.QLh h0 L) (-y) := by
    rw [AddValuation.map_neg, hpow, ← hm, WithTop.coe_lt_coe]; nlinarith
  have heq := hF
  rw [hyF, sub_eq_add_neg, AddValuation.map_add_eq_of_lt_left _ hlt, hpow, WithTop.coe_eq_coe] at heq
  have hdvd : Fintype.card Fq ∣ e * N := by
    have : ((Fintype.card Fq : ℕ) : ℤ) ∣ ((e * N : ℕ) : ℤ) := ⟨-m, by push_cast; linear_combination heq⟩
    exact Int.natCast_dvd_natCast.1 this
  have hqe : Fintype.card Fq ∣ e := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd
  have he : e = Fintype.card Fq := le_antisymm (heG.trans hGq) (Nat.le_of_dvd (by omega) hqe)
  refine ⟨he, le_antisymm hGq (he ▸ heG), ?_⟩
  rw [he] at heq
  have hq0 : ((Fintype.card Fq : ℕ) : ℤ) ≠ 0 := by omega
  rw [← hm, mul_left_cancel₀ hq0 heq]

end ASU

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Brk1 =====
section

/-!
# S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`

* `UpperTriv k F v` (the `hbrk` form, K-model): for every prime `Q` over `t∞` there is a finite level `L0` such that
  every `x` with `rst L0 (conjK x) ∈ I(Q_L0)^v` acts trivially on `F_η̄` ("`G^v` acts trivially on `F`", i.e. all
  breaks `< v`);
* `exists_pw_shift_upper` (generic `A`): an Artin-Schreier shift realised in `Pw` by some `σ` with
  `rst L0 (conjK σ) ∈ I(Q_L0)^N` (`Tw.exists_pw0_shift_upper`, Herbrand at `L0 ⊔ L_f`);
* `exists_pwT_asVal_upper`: the same on `k[X]` with `asVal f`;
* **`wInf_tens_Lpsi_brk`** (f3): `WInf k (F ⊗ L_ψ(f))` for `UpperTriv k F (deg f)`, `1 ≤ deg f`, `p ∤ deg f`;
* **`hc2_eq_zero_tens_Lpsi_brk`**: `H²_c(A¹_k, F ⊗ L_ψ(f)) = 0` for such `F` lisse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

section Defs

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **`G^v` acts trivially on `F` at `∞`** (K-model, every prime `Q` over `t∞`, one finite level `L0`). -/
def UpperTriv (F : EtSh Λ (A1 k)) (v : ℚ) : Prop :=
  ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime) (hQt : OverInf k Q),
    haveI := hQ
    ∃ L0 : FiniteGaloisIntermediateField (κ0 k[X]) (GenPt.genS k[X]).Ω,
      letI := Fintype.ofFinite ((AbsWild.QL Q L0).inertia (L0 ≃ₐ[κ0 k[X]] L0))
      ∀ x : Gal (GenBr.genPt k[X]),
        AbsWild.rst L0 (AbsWild.conjK k[X] x) ∈
          ((AbsWild.locData k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
            (AbsWild.hk_of_over k (isClosed_tInf k) hQt) L0).ramFn.upper v).map (Subgroup.subtype _) →
        galRep Λ F (GenBr.genPt k[X]) (thInf k x) = 1

end Defs

section Cnj

end Cnj

section AS

end AS

section F3

end F3

end RamanujanPetersson.EtH2W

end

end


