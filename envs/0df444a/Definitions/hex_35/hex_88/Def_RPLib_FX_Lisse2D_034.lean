-- Prove2me | Definitions.hex_35.hex_88.Def_RPLib_FX_Lisse2D_034
-- name    : RPLib_FX_Lisse2D_034
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:07:31.466546+00:00
-- url     : https://prove2.me/theorems/3588c79b-df6c-5ad2-a421-ae50cd5e8c61
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 034
-- statement:
--   File 034 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_CP4a_HypC`: S4-CP4a, part g3: the place at infinity of `y² = x⁵ + 1`
--   * `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
--   * `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
--   * `S4.Def_RP_JacSymA_B`: S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacComplete_AJGreedy`: The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`
--   * `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_21.hex_3b.Def_RPLib_FX_Lisse2D_016
import Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
import Definitions.hex_7a.hex_66.Def_RPLib_FX_Lisse2D_028
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029
import Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 034

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_CP4a_HypC`: S4-CP4a, part g3: the place at infinity of `y² = x⁵ + 1`
* `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
* `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
* `S4.Def_RP_JacSymA_B`: S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacComplete_AJGreedy`: The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`
* `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
-/

set_option autoImplicit false

-- ===== S3.Places_A =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs -/

section CardQuot

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

theorem exists_sub_mem_span_piInf (z : Oinf Fq) :
    ∃ c : Fq, z - algebraMap Fq (Oinf Fq) c ∈ Ideal.span {piInf Fq} := by
  set f : RatFunc Fq := (z : RatFunc Fq) with hfz
  by_cases hf : f = 0
  · exact ⟨0, by rw [map_zero, sub_zero, mem_span_piInf_iff]; left; exact hf⟩
  have hdeg := (mem_Oinf_iff' Fq hf).mp z.2
  have hle : f.num.natDegree ≤ f.denom.natDegree := by
    have : f.intDegree = (f.num.natDegree : ℤ) - f.denom.natDegree := rfl
    omega
  set d := f.denom.natDegree
  set c := f.num.coeff d
  refine ⟨c, ?_⟩
  rw [mem_span_piInf_iff]
  set p : Fq[X] := f.num - C c * f.denom with hp
  have hden0 : f.denom ≠ 0 := f.denom_ne_zero
  have hrepr : ((z - algebraMap Fq (Oinf Fq) c : Oinf Fq) : RatFunc Fq) =
      algebraMap Fq[X] (RatFunc Fq) p / algebraMap Fq[X] (RatFunc Fq) f.denom := by
    have hden' : algebraMap Fq[X] (RatFunc Fq) f.denom ≠ 0 := by
      simpa using (map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr hden0
    rw [hp, map_sub, map_mul, sub_div, mul_div_assoc, div_self hden', mul_one, RatFunc.num_div_denom]
    simp [f, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
  rw [hrepr]
  by_cases hp0 : p = 0
  · left; simp [hp0]
  right
  rw [intDegree_div_polys Fq hp0 hden0]
  have hmon : f.denom.Monic := f.monic_denom
  have hlt : p.natDegree < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · exfalso; apply hp0
      have h1 : f.denom = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
      have h2 : f.num = C c := by
        rw [Polynomial.eq_C_of_natDegree_le_zero (by omega : f.num.natDegree ≤ 0)]
        simp [c, hd0]
      rw [hp, h1, h2, mul_one, sub_self]
    · rw [Polynomial.natDegree_lt_iff_degree_lt hp0, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [hp, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hm with h | h
      · subst h; rw [hmon.coeff_natDegree]; simp [c, d]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
  omega

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra Fq S]

variable {S}

variable [FiniteQuot S]

variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

@[simp] theorem ord_zero (P : HeightOneSpectrum S) : ord P (0 : K) = 0 := by simp [ord]

theorem finite_ord (f : K) : {P : HeightOneSpectrum S | ord P f ≠ 0}.Finite := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hf
  have ha' : algebraMap S K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr ha0
  have hb' : algebraMap S K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr hb0
  refine ((finite_cnt ha0).union (finite_cnt hb0)).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hP ⊢
  rw [ord_div P ha' hb', ord_algebraMap P ha0, ord_algebraMap P hb0] at hP
  by_contra hcon
  push Not at hcon
  rw [hcon.1, hcon.2] at hP
  simp at hP

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S4.Def_RP_EtCompact_SpInj =====
section

/-!
# S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective

`j : U ⟶ Spec A` an open immersion (`U` nonempty), `G` a locally constant sheaf on `U`.

* `openPtIso j u0 : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0)` (residue fields agree along `j`).
* **`push_eq_zero`**: a section of `j_* G` over `W` whose germs at all lifts of `geomPtAt (j u0)` vanish is zero
  (`u0` generic in `U`): through `pushFib` these are germs of `G` at lifts of `geomPtAt u0`, then
  `GenUniq.eq_zero_of_germ`.
* `exists_gen_open`: the generic point of `Spec A` is `j u0` for a generic point `u0` of `U`.
* `exists_chart_lift` (chart with one generic prime + lifted fibre point), `spEta_nat` (naturality of `spEta` on
  fibre points), `germ_spEta_restr`, `restr_zero_of_uniq`, `exists_restr_zero`.
* **`spEta_injective`**: a germ `y` at `(W, a)` with zero specialized germ: shrink `W` to a chart with one generic
  point (`Chart.exists_chart`); all lifts of `η̄` through it are one `Gal(η)`-orbit (`exists_galAct_eq_of_pt`), so all
  generic germs vanish (`Trans.galRep_germ`), so `y = 0` there (`push_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GPtIso

section Push

end Push

section Orbit

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- A germ of `j_* G` at `t̄` whose specialization vanishes vanishes on a smaller neighbourhood. -/
theorem exists_restr_zero [Nonempty U] {Λ : Type} [CommRing Λ] {G : EtSh Λ U} (hG : IsLocConst Λ G)
    (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t).point.fiber.obj W)
    (y : ((push j Λ).obj G).obj.obj (op W))
    (h0 : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a)
      ((push j Λ).obj G).obj).hom y = 0) :
    ∃ (W' : (Spec (CommRingCat.of A)).Etale) (Fm : W' ⟶ W) (a' : (geomPtAt t).point.fiber.obj W'),
      (geomPtAt t).point.fiber.map Fm a' = a ∧ (((push j Λ).obj G).obj.map Fm.op).hom y = 0 := by
  obtain ⟨B, _, _, _, Fm, a', ha', huniq⟩ := exists_chart_lift A t W a
  refine ⟨LT.specEt A B, Fm, a', ha', ?_⟩
  refine restr_zero_of_uniq A j hG huniq ((spEta k A t ht).hom.app (LT.specEt A B) a') _ ?_
  refine germ_spEta_restr k A t ht ((push j Λ).obj G) Fm a' y ?_
  exact (congrArg (fun z => ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W z)
    ((push j Λ).obj G).obj).hom y) ha').trans h0

/-- **C3**: for `G` locally constant on `U`, the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective. -/
theorem spEta_injective [Nonempty U] {Λ : Type} [CommRing Λ] {G : EtSh Λ U} (hG : IsLocConst Λ G) :
    Function.Injective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app
      ((push j Λ).obj G)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  obtain ⟨W, a, y, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective (A := ModuleCat.{0} Λ)
    (geomPtAt t).point (P := ((push j Λ).obj G).obj) ξ
  obtain ⟨W', Fm, a', ha', hy⟩ := exists_restr_zero k A t ht j hG W a y
    ((spEta_germ k A t ht ((push j Λ).obj G) W a y).symm.trans hξ)
  have hfin := Cech.germ_map ((push j Λ).obj G) Fm t a' y
  rw [hy, ha'] at hfin
  exact hfin.symm.trans (map_zero _)

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_CP4a_HypC =====
section

/-!
# S4-CP4a, part g3: the place at infinity of `y² = x⁵ + 1`

For `F = Fq(x, y)`, `y² = x⁵ + 1` (`2 ≠ 0` in `Fq`):
* `ord_tF_eq_two`, `deg_infPlace_eq_one`: every place over `x = ∞` has `ord(1/x) = 2` and degree one
  (`w = y/x³` has `w² = (1/x)(1 + 1/x⁵)`, so `ord(1/x)` is even, and `Σ ord(1/x) deg P = 2`);
* `infPlace_eq`: there is exactly one such place; `constField_hyp`: the full constant field is `Fq`;
* `ord_poly`: `ord_∞ a(x) = -2 deg a`; `ord_yF`: `ord_∞ y = -5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.CP4a.Hyp2

open Places ZetaSB

noncomputable section

section Gen

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [FiniteQuot S] {K : Type*} [Field K] [Algebra S K]
  [IsFractionRing S K]

theorem ord_alg_nonneg (P : HeightOneSpectrum S) (a : S) : 0 ≤ Places.ord P (algebraMap S K a) := by
  by_cases ha : a = 0
  · rw [ha, map_zero, Places.ord_zero]
  · rw [Places.ord_algebraMap P ha]; exact Int.natCast_nonneg _

end Gen

section Hyp

end Hyp

end

end RamanujanPetersson.CP4a.Hyp2


end

-- ===== S4.Def_RP_JacRRFam_A =====
section

/-!
# Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)

The abstract repartition calculus of `RamanujanPetersson.RR` (lib/S3/RR_A, RR_B) counts with
`AddSubgroup.relIndex` over a FINITE field.  Here the counting layer is redone over an ARBITRARY
field `K` (for instance a non-perfect function field `K = k(V)`) with the `ℕ∞`-valued codimension
`cd H H' = dim_K H' / (H ∩ H')`.  The definitions of part A of S3 (`Data`, `ball`, `AD`, `adeles`,
`Fs`, `LD`, `ell`, `div`, `degD`) are reused unchanged.

Main results: the codimension calculus (`cd_add`, `cd_split`, `cd_comap`, `cd_map_of_injective`,
`cd_eq_zero_iff`, `cd_of_le_fd`, `fd_of_cd`), the axioms `Data.AxiomsK0` / `Data.AxiomsK`
(local index `cd (ball i n) (ball i (n+1)) = deg i`), and the global index computation
`cd_AD_le`, `finite_LDK`, `ell_sub_leK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero Module

namespace RamanujanPetersson.RR

/-! ### The codimension of two subspaces -/

section Codim

end Codim

/-! ### The axioms over an arbitrary field and the global index -/

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] (d : Data K F ι)

variable {d}

theorem cd_AD_add_single_nat (hd : d.AxiomsK0) (D : ι →₀ ℤ) (i : ι) (n : ℕ) :
    cd (d.AD D) (d.AD (D + Finsupp.single i (n : ℤ))) = ((n * d.deg i : ℕ) : ℕ∞) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : D + Finsupp.single i ((n + 1 : ℕ) : ℤ) =
        (D + Finsupp.single i (n : ℤ)) + Finsupp.single i 1 := by
      rw [Nat.cast_succ, Finsupp.single_add, add_assoc]
    rw [e, ← cd_add (d.AD_mono (le_add_of_nonneg_right
        (Finsupp.single_nonneg.2 (Nat.cast_nonneg _))))
      (d.AD_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one))), ih,
      d.cd_AD_single, hd.localIndex]
    push_cast
    ring

theorem cd_AD_add (hd : d.AxiomsK0) {E : ι →₀ ℤ} (hE : 0 ≤ E) (D : ι →₀ ℤ) :
    cd (d.AD D) (d.AD (D + E)) = ((d.degD E).toNat : ℕ∞) := by
  classical
  induction E using Finsupp.induction generalizing D with
  | zero => simp
  | single_add a b f ha hb ih =>
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 ha
    have hb0 : 0 ≤ b := by have := hE a; simpa [hfa] using this
    have hf0 : 0 ≤ f := fun j => by
      by_cases hj : j = a
      · subst hj; simp [hfa]
      · have := hE j; simpa [Finsupp.single_apply, Ne.symm hj] using this
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
    rw [← add_assoc, ← cd_add (d.AD_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.2 hb0)))
      (d.AD_mono (le_add_of_nonneg_right hf0)), cd_AD_add_single_nat hd, ih hf0, ← Nat.cast_add,
      degD_add, degD_single]
    congr 1
    have hdf := d.degD_nonneg hf0
    have hm : ((k : ℤ) * (d.deg a : ℤ)) = ((k * d.deg a : ℕ) : ℤ) := by push_cast; ring
    rw [hm]
    generalize k * d.deg a = m
    omega

/-- `dim A(D') / A(D) = deg D' - deg D`. -/
theorem cd_AD_le (hd : d.AxiomsK0) {D D' : ι →₀ ℤ} (h : D ≤ D') :
    cd (d.AD D) (d.AD D') = ((d.degD D' - d.degD D).toNat : ℕ∞) := by
  have := cd_AD_add hd (sub_nonneg.2 h) D
  rwa [add_sub_cancel, degD_sub] at this

theorem cd_LD_add (hd : d.AxiomsK0) {D D' : ι →₀ ℤ} (h : D ≤ D') :
    cd (d.LD D) (d.LD D') + cd (d.AD D ⊔ d.Fs) (d.AD D' ⊔ d.Fs) =
      ((d.degD D' - d.degD D).toNat : ℕ∞) := by
  have := hd.nonempty
  rw [cd_LD, ← cd_split _ (d.AD_mono h), cd_AD_le hd h]

/-- `L(D)` is finite-dimensional. -/
theorem finite_LDK (hd : d.AxiomsK0) (D : ι →₀ ℤ) : FiniteDimensional K (d.LD D) := by
  have := hd.finite_L0
  have h1 : (0 : ι →₀ ℤ) ≤ D ⊔ 0 := le_sup_right
  have h2 : D ≤ D ⊔ 0 := le_sup_left
  have hne : cd (d.LD 0) (d.LD (D ⊔ 0)) ≠ ⊤ := by
    intro h0
    have := cd_LD_add hd h1
    rw [h0, top_add] at this
    exact ENat.top_ne_natCast _ this
  have : FiniteDimensional K (d.LD (D ⊔ 0)) := fd_of_cd (d.LD_mono h1) hne
  exact Submodule.finiteDimensional_of_le (d.LD_mono h2)

theorem ell_le_of_leK (hd : d.AxiomsK0) {D D' : ι →₀ ℤ} (h : D ≤ D') :
    d.ell D ≤ d.ell D' ∧ cd (d.LD D) (d.LD D') = ((d.ell D' - d.ell D : ℕ) : ℕ∞) := by
  have := finite_LDK hd D'
  exact cd_of_le_fd (d.LD_mono h)

/-- `ℓ(D') - ℓ(D) ≤ deg D' - deg D` for `D ≤ D'`, and the codimension of `A(D) + F` in `A(D') + F`. -/
theorem ell_sub_leK (hd : d.AxiomsK0) {D D' : ι →₀ ℤ} (h : D ≤ D') :
    (d.ell D' : ℤ) - d.ell D ≤ d.degD D' - d.degD D ∧
    cd (d.AD D ⊔ d.Fs) (d.AD D' ⊔ d.Fs) =
      (((d.degD D' - d.degD D).toNat - (d.ell D' - d.ell D) : ℕ) : ℕ∞) := by
  obtain ⟨hle, hr⟩ := ell_le_of_leK hd h
  have := cd_LD_add hd h
  rw [hr] at this
  obtain ⟨h1, h2⟩ := enat_add_eq this
  refine ⟨?_, h2⟩
  have := d.degD_mono h
  omega

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_C =====
section

/-!
# Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains

For a Dedekind domain `S` that is an algebra over a field `K`, `dq K I = dim_K (S ⧸ I)` (in `ℕ∞`)
is additive on products of nonzero ideals (`dq_mul`), so `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). This replaces the cardinality counting of S3-Places (which needs a finite
field). Also: `dim_K Oinf/(y) = -intDegree y` for the valuation ring at infinity of `K(x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.RR (cd cd_add cd_sup_left cd_comap cd_eq_zero_iff cd_eq_map)
open RamanujanPetersson.Places (Oinf piInf ord cnt ord_algebraMap mem_Oinf_iff' coe_piInf X_ne_zero' piInf_ne_zero)

section DimQuot

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [Algebra K S]

variable {K}

variable [IsDedekindDomain S]

theorem dq_prod {ι : Type*} (s : Finset ι) (f : ι → Ideal S) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    dq K (∏ i ∈ s, f i) = ∑ i ∈ s, dq K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      dq_mul (hf a (Finset.mem_insert_self a s))
        (by
          rw [← Ideal.zero_eq_bot]
          exact Finset.prod_ne_zero_iff.2 fun i hi => by
            rw [Ideal.zero_eq_bot]; exact hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end DimQuot

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' coe_piInf X_ne_zero' piInf_ne_zero)

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

variable {K S}

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]

theorem finite_ord (f : L) : {P : HeightOneSpectrum S | ord P f ≠ 0}.Finite := by
  by_cases hf : f = 0
  · simp [hf, ord]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hf
  have ha' : algebraMap S L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr ha0
  have hb' : algebraMap S L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hb0
  refine ((finite_cnt ha0).union (finite_cnt hb0)).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hP ⊢
  rw [ord_div P ha' hb', ord_algebraMap P ha0, ord_algebraMap P hb0] at hP
  by_contra hcon
  push Not at hcon
  rw [hcon.1, hcon.2] at hP
  simp at hP

end Generic

section OinfDim

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_E =====
section

/-!
# Places over an arbitrary field, part E: function fields over `K` and the product formula

For a function field `F / K(x)` over an arbitrary field `K`: the rings `Rfin`, `Rinf` of S3-Places have
finite-dimensional quotients (`FDQ`), `dim_K Rfin/(a) = deg_x N(a)`, `dim_K Rinf/(c) = -deg_x N(c)`
(Smith normal form over the PIDs `K[X]` and `Oinf K`), hence the product formula
`degS_fin_add_degS_inf` with no finiteness assumption on `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf)

section Smith

variable (K : Type*) [Field K] {R : Type*} [CommRing R] [IsPrincipalIdealRing R]
  [IsDedekindDomain R] [Algebra K R]
  {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra K S] [IsScalarTower K R S]
  [Module.Free R S] [Module.Finite R S]

/-- Smith normal form: `S/(f)` is finite-dimensional with `dim_K S/(f) = dim_K R/(N f)`. -/
theorem dq_span_eq_dq_norm (hR : ∀ d : R, d ≠ 0 → Module.Finite K (R ⧸ Ideal.span {d}))
    {f : S} (hf : f ≠ 0) :
    Module.Finite K (S ⧸ Ideal.span {f}) ∧
      dq K (Ideal.span {f}) = dq K (Ideal.span {Algebra.norm R f}) := by
  classical
  let b := Module.Free.chooseBasis R S
  have hI : Ideal.span {f} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hf
  have : ∀ i, Module.Finite K (R ⧸ Ideal.span {(Ideal.span {f}).smithCoeffs b hI i}) :=
    fun i => hR _ (Ideal.smithCoeffs_ne_zero b _ hI i)
  have hfin : Module.Finite K (S ⧸ Ideal.span {f}) :=
    Module.Finite.equiv (Ideal.quotientEquivDirectSum K b hI).symm
  refine ⟨hfin, ?_⟩
  rw [dq_eq_finrank hfin, Ideal.finrank_quotient_eq_sum K hI b,
    Ideal.span_singleton_eq_span_singleton.2 (associated_norm_prod_smith b hf),
    ← Ideal.prod_span_singleton,
    dq_prod _ _ fun i _ => Ideal.span_singleton_eq_bot.not.2 (Ideal.smithCoeffs_ne_zero b _ hI i),
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (dq_eq_finrank (hR _ (Ideal.smithCoeffs_ne_zero b _ hI i))).symm

end Smith

section FunctionFieldSetup

end FunctionFieldSetup

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacLaw_RRk =====
section

/-!
# S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`

* `IsInf H`: `H` vanishes at the finite places. `Linf H := L(H) ∩ B` as a `K`-subspace of `B`;
  `finrank_Linf` (`= ℓ(H)`, since `L(H) ⊆ B`), `finrank_Linf_eq` (`= deg H + 1 - g` for `deg H ≥ 2g - 1`).
* `mul_mem_Linf`, `poleDiv f = (-div f) ⊔ 0`, `mem_Linf_poleDiv`.
* `ExactPole s Pinf N`: `ord_P s = -N` at `Pinf` and `0` at the other infinite places. Then
  `s ∈ Linf (N • ptInf Pinf)`, `L(H) ∩ s B = s L(H - N Pinf)` (`mem_Linf_sub_of_mul`) and `dim_K B/(s) = N`
  (`finrank_quot_of_exactPole`, when `deg Pinf = 1`).
* `deg_eq_one`: over an algebraically closed `K` every place has degree one; `constField_eq_bot'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRk

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (K F) in
/-- The inclusion `B → F` as a `K`-algebra map. -/
noncomputable def incB : Places.Rfin K F →ₐ[K] F := IsScalarTower.toAlgHom K (Places.Rfin K F) F

theorem incB_apply (b : Places.Rfin K F) : incB K F b = algebraMap (Places.Rfin K F) F b := rfl

theorem incB_injective : Function.Injective (incB K F) := fun a b h => Subtype.ext h

theorem ord_incB_nonneg (P : HeightOneSpectrum (Places.Rfin K F)) (b : Places.Rfin K F) :
    0 ≤ Places.ord P (incB K F b) := by
  by_cases hb : b = 0
  · subst hb; simp [Places.ord]
  · rw [incB_apply, PlacesK.ord_algebraMap P hb]; exact Nat.cast_nonneg _

end RRk

section AlgClosed

end AlgClosed

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenFib =====
section

/-!
# S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets

`xB = x ∈ B` (the chart coordinate), `n = rank_{K[X]} B = [F : K(x)]`.
* `finrank_quot_poly`: `dim_K B/(q(x)) = deg q · n`.
* `exactPoleH_poly`: `q(x)` has exact pole divisor `poleDiv q(x)` at infinity (no zeros there).
* `exists_fib_card`: for all but finitely many `c` the fibre `x = c` has exactly `n` points (IsogDegA).
* `exists_fib_data`: for a finset `Λ` of good values, `s = ∏_{c∈Λ} (x - c)` has exact pole divisor of degree
  `|Λ| n` and exactly `|Λ| n` zeros, namely the points with `x ∈ Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section Fib

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem incB_poly (q : K[X]) :
    incB K F (algebraMap K[X] (Places.Rfin K F) q) =
      algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) q) := by
  rw [incB_apply, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]

section AlgClosed

end AlgClosed

end Fib

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacSymA_B =====
section

/-!
# S4-JacSymA, file B: the `k`-points of the chart `Sym^g X` (lemma L8 of S4_COREB_ROUTE.md)

For `k` algebraically closed, every `k`-point of `Sym^g = Spec (⨂ B)^(S_g)` lifts to a `k`-point of `X^g` (lying over,
`X^g` is integral over `Sym^g`), and two lifts differ by a permutation (`Algebra.IsInvariant.exists_smul_of_under_eq`).
Hence `k`-points of `Sym^g` are unordered `g`-tuples of `k`-points of `X`: `symPtsEquiv`.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.JacSym

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

theorem symPt_apply (a : Fin g → (B →ₐ[k] k)) (x : SymRing k B g) : symPt a x = ptOf a (x : XPow k B g) :=
  rfl

/-- Transitivity: tuples with the same point of `Sym^g` differ by a permutation. -/
theorem exists_perm_of_symPt_eq (a a' : Fin g → (B →ₐ[k] k)) (h : symPt a = symPt a') :
    ∃ σ : Equiv.Perm (Fin g), a' = a ∘ σ := by
  have := RingHom.ker_isPrime (ptOf a)
  have := RingHom.ker_isPrime (ptOf a')
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (SymRing k B g) (XPow k B g)
    (Equiv.Perm (Fin g)) (RingHom.ker (ptOf a)) (RingHom.ker (ptOf a')) (by
      ext x
      simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker]
      have hx := congrArg (fun f => f x) h
      simp only [symPt_apply] at hx
      change ptOf a (x : XPow k B g) = 0 ↔ ptOf a' (x : XPow k B g) = 0
      rw [hx])
  refine ⟨σ⁻¹, ptsEquiv.injective (algHom_eq_of_ker_eq ?_)⟩
  rw [ptsEquiv_apply, hσ]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, RingHom.mem_ker, RingHom.mem_ker, ptOf_smul,
    ptsEquiv_apply]

theorem mset_eq_of_symPt_eq (a a' : Fin g → (B →ₐ[k] k)) (h : symPt a = symPt a') : mset a = mset a' := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_symPt_eq a a' h
  exact (mset_comp_perm a σ).symm

theorem symPt_eq_of_mset_eq (a a' : Fin g → (B →ₐ[k] k)) (h : mset a = mset a') : symPt a = symPt a' := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_mset_eq a a' h
  exact (symPt_comp_perm a σ).symm

/-- Lifting (needs `k` algebraically closed): every `k`-point of `Sym^g` is the image of a `k`-point of `X^g`. -/
theorem exists_lift [IsAlgClosed k] (φ : SymRing k B g →ₐ[k] k) :
    ∃ ψ : XPow k B g →ₐ[k] k, ψ.comp (SymRing k B g).val = φ := by
  have := RingHom.ker_isPrime φ
  obtain ⟨P, -, hP, hPc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := XPow k B g)
    (RingHom.ker φ) ⊥ (by
      intro x hx
      have : x = 0 := Subtype.ext hx
      simp [this])
  have key : ∀ a : SymRing k B g,
      Ideal.Quotient.mk P (a : XPow k B g) = algebraMap k (XPow k B g ⧸ P) (φ a) := by
    intro a
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    have h1 : a - algebraMap k (SymRing k B g) (φ a) ∈ RingHom.ker φ := by simp [RingHom.mem_ker]
    rw [← hPc, Ideal.mem_comap] at h1
    simpa using h1
  have hint : Algebra.IsIntegral k (XPow k B g ⧸ P) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := SymRing k B g) x
    refine ⟨p.map (φ : SymRing k B g →+* k), hpm.map _, ?_⟩
    have hc : (algebraMap k (XPow k B g ⧸ P)).comp (φ : SymRing k B g →+* k) =
        (Ideal.Quotient.mk P).comp (algebraMap (SymRing k B g) (XPow k B g)) :=
      RingHom.ext fun a => (key a).symm
    rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, hp, map_zero]
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := XPow k B g ⧸ P)
  let e : k ≃ₐ[k] XPow k B g ⧸ P := AlgEquiv.ofBijective (Algebra.ofId k (XPow k B g ⧸ P)) hbij
  refine ⟨(e.symm : XPow k B g ⧸ P →ₐ[k] k).comp (Ideal.Quotient.mkₐ k P), ?_⟩
  ext a
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Subalgebra.coe_val]
  rw [key a]
  exact e.symm_apply_apply (φ a)

variable [IsAlgClosed k]

/-- A chosen ordered lift of a `k`-point of `Sym^g`. -/
noncomputable def liftTuple (φ : SymRing k B g →ₐ[k] k) : Fin g → (B →ₐ[k] k) :=
  ptsEquiv.symm (Classical.choose (exists_lift φ))

theorem symPt_liftTuple (φ : SymRing k B g →ₐ[k] k) : symPt (liftTuple φ) = φ := by
  rw [symPt, liftTuple, ← ptsEquiv_apply, Equiv.apply_symm_apply]
  exact Classical.choose_spec (exists_lift φ)

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Uniq =====
section

/-!
# S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps

* `ptSet y`: the support of a `k`-point `y` of `Sym^n` (a finset); `symPt_eq_of_image_eq` (reduced points with the same
  support are equal).
* `padMap φ c hd : Sym^d → R` with points `x ↦ φ(x) + c` and `sumMap φ ψ : Sym^(n+m) → R` with points
  `x ↦ φ(x) + ψ(x)`, both by the morphism criterion `liftPts`.
* `span_h`: the basis `h` of a `NuData` spans `L(Hn) ∩ B`; `nu_unique`: the zero set of the kernel section does not
  depend on the choice data, only on `Hn` and on any `d` of its zeros; `nuSet_eq_of_sub`: `ν(A') = Z \ A'` whenever
  `A' ⊆ Z = Z(s)` for a good section `s` with the same pole divisor.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Pts

open Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}

/-- The support of a `k`-point of `Sym^n`. -/
noncomputable def ptSet (y : SymRing k B n →ₐ[k] k) : Finset (B →ₐ[k] k) :=
  Finset.univ.image (liftTuple y)

theorem mem_ptSet (y : SymRing k B n →ₐ[k] k) (φ : B →ₐ[k] k) : φ ∈ ptSet y ↔ ∃ i, liftTuple y i = φ := by
  simp [ptSet]

theorem image_eq_of_symPt_eq (a a' : Fin n → (B →ₐ[k] k)) (h : symPt a = symPt a') :
    Finset.univ.image a = Finset.univ.image a' := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_symPt_eq a a' h
  ext φ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩

theorem symPt_eq_of_image_eq {a a' : Fin n → (B →ₐ[k] k)} (ha : Function.Injective a)
    (ha' : Function.Injective a') (h : Finset.univ.image a = Finset.univ.image a') : symPt a = symPt a' := by
  apply symPt_eq_of_mset_eq
  apply Subtype.ext
  show Finset.univ.val.map a = Finset.univ.val.map a'
  have e1 : (Finset.univ.image a).val = Finset.univ.val.map a :=
    (Finset.image_val _ _).trans (Multiset.Nodup.dedup (Finset.univ.nodup.map ha))
  have e2 : (Finset.univ.image a').val = Finset.univ.val.map a' :=
    (Finset.image_val _ _).trans (Multiset.Nodup.dedup (Finset.univ.nodup.map ha'))
  rw [← e1, ← e2, h]

end Pts

section Morph

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B]
  {R : Type*} [CommRing R] [Algebra k R] [IsReduced R] [Algebra.FiniteType k R]

/-- The point `φ(x) + c` of `Sym^d` (`d = n + r`, padding by the fixed tuple `c`). -/
noncomputable def padPt {n r d : ℕ} (φ : SymRing k B n →ₐ[k] R) (c : Fin r → (B →ₐ[k] k)) (hd : n + r = d)
    (x : R →ₐ[k] k) : SymRing k B d →ₐ[k] k :=
  symPt (fun i => Fin.append (liftTuple (x.comp φ)) c (Fin.cast hd.symm i))

/-- The point `φ(x) + ψ(x)` of `Sym^(n+m)`. -/
noncomputable def sumPt {n m : ℕ} (φ : SymRing k B n →ₐ[k] R) (ψ : SymRing k B m →ₐ[k] R) (x : R →ₐ[k] k) :
    SymRing k B (n + m) →ₐ[k] k :=
  symPt (Fin.append (liftTuple (x.comp φ)) (liftTuple (x.comp ψ)))

end Morph

section Uniq

namespace NuData

end NuData

end Uniq

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Step =====
section

/-!
# S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`

* `nuF D y = Z(sec y) \ A` for a point `y = A` of `Sym^d` (the negation `ν` as a finset); `card_nuF`,
  `zeroFin_eq_union`, `disjoint_nuF`.
* `swap_step`: if `A = P ⊔ Q` and `A' = P ∪ ν(A)` then `ν'(A') = Q` (any choice data with the same `Hn`): every law
  identity `r(a, m(a,b)) = b`, `m(a, r(a,c)) = c`, ... is two applications of it.
* `nuStep D ψ : Sym^g → T[1/ψ(good)]` for any `ψ : Sym^d → T` (`T` reduced f.g.): the composite of `ψ` and `ν`;
  `ptSet_nuStep` (its points are `nuF D (ψ x)`), `baseAway`, `exists_baseAway`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

open Classical in
theorem card_ptSet_le {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}
    (y : SymRing k B n →ₐ[k] k) : (ptSet y).card ≤ n := by
  refine (Finset.card_image_le).trans ?_
  simp

section Away

end Away

namespace NuData

end NuData

section Step

namespace NuData

end NuData

end Step

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_SecA =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)

* `ord_add_eq_of_lt'`: strict ultrametric equality for `Place.ord`.
* `cnt_eq_ord`: `cnt` at `ptP φ` is the order of `incB`.
* `exists_cnt_eq_one`: a uniformizer at a closed point; `finite_zero`: finitely many zeros.
* `exists_avoid`: prime avoidance: an element vanishing at `φ0` but at no point of a finite `S ∌ φ0`.
* **`exists_simple`**: for every closed point `φ0` of `Rfin` there is `g ≠ 0` with `φ0 g = 0` and only simple
  zeros (`g = t + μ (t·t + w·w·w)`, `t` a uniformizer at `φ0`, `w` vanishing at `φ0` but not at the other zeros of `t`,
  `μ` generic for the fibres of `(t·t + w·w·w)/t`, which has a simple zero at `φ0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecA

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

theorem incB_ne_zero {b : Rfin K F} (hb : b ≠ 0) : incB K F b ≠ 0 := fun h =>
  hb (incB_injective (h.trans (map_zero _).symm))

end SecA

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_SecB =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)

* `card_of_cnt_le_one`: converse of `div_of_card`: if all zeros of `s` are simple, `#Z = deg Hn`.
* `exactPoleH_of_nonpos`: no zeros at infinity gives `ExactPoleH s (poleDiv s)`.
* `ord_inr_prod`: `q(x) = ∏_{c ∈ Λ} (x - c)` has a pole of order `≥ #Λ` at every infinite place.
* `secOf g Λ := g · q_Λ(x)`; **`exists_secOf`**: for `g ≠ 0` with simple zeros, for all large generic `Λ`,
  `secOf g Λ` has exact poles, only simple zeros, and zero set `Z(g) ∪ {x ∈ Λ}`.
* **`exists_secP`**: through every closed point there is such a family of sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecB

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem incB_prod (Λ : Finset K) :
    incB K F (algebraMap K[X] (Rfin K F) (∏ c ∈ Λ, (X - C c))) =
      ∏ c ∈ Λ, (algebraMap K[X] F X - algebraMap K F c) := by
  rw [incB_apply, ← IsScalarTower.algebraMap_apply, map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGreedy =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`

* `exists_update_elt`: moving one entry of a tuple, `Q ↦ symPt (update t j Q) u` is a function on `B`.
* **`exists_greedy`**: if `u` does not vanish at some point of `Sym^n`, and good finite sets of candidates
  (`τ : Y ↪ Spec_max B`) can always be extended off any finite set, there is a good injective `n`-tuple `a`
  of candidates with `u(τ ∘ a) ≠ 0` (one point at a time).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.JacLaw

section Greedy

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] [IsReduced B]
  [Algebra.FiniteType k B]

theorem symPt_update_eq {r : ℕ} (t : Fin (r + 1) → (B →ₐ[k] k)) (j : Fin (r + 1)) (Q : B →ₐ[k] k) :
    symPt (fun i => Fin.append (fun _ : Fin 1 => Q) (t ∘ j.succAbove) (Fin.cast (Nat.add_comm 1 r).symm i)) =
      symPt (Function.update t j Q) := by
  apply symPt_eq_of_mset_eq
  apply Sym.coe_injective
  rw [mset_coe, mset_coe]
  conv_lhs => rw [map_univ_succAbove _ 0]
  conv_rhs => rw [map_univ_succAbove _ j]
  congr 1
  · have e : Fin.cast (Nat.add_comm 1 r).symm (0 : Fin (r + 1)) = Fin.castAdd r (0 : Fin 1) :=
      Fin.ext (by simp)
    simp only [e, Fin.append_left, Function.update_self]
  · congr 1
    funext m
    have e : Fin.cast (Nat.add_comm 1 r).symm ((0 : Fin (r + 1)).succAbove m) = Fin.natAdd 1 m :=
      Fin.ext (by simp; omega)
    simp only [Function.comp_apply, e, Fin.append_right, Function.update_of_ne (Fin.succAbove_ne j m)]

end Greedy

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_EtPBC_B_ProjB =====
section

/-!
# S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`

* `addBiprodIso F A B : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B` for an additive functor `F`;
* `hcBiprod`: `H^q_c(G ⊞ G') ≃+ H^q_c(G) × H^q_c(G')`;
* `unitPow Λ Y r = Λ ⊞ (Λ ⊞ ... )` (`r + 1` copies), `hcTensUnitPow`: `H^q_c(G ⊗ f'^* Λ^{r+1}) ≃+ H^q_c(G)^{r+1}`;
* `fibTensIsoGen`: `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* K'` for `s^* K ≅ K'`;
* **`proj_stalk`**: for `s^* K ≅ Λ^{r+1}`: `(R^q f_!(F ⊗ f^* K))_s ≃+ ((R^q f_! F)_s)^{r+1}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

section Gen

end Gen

section HcAdd

variable (Λ : Type u) [CommRing Λ] {Y B' : Scheme.{u}} {f' : Y ⟶ B'} (c' : Cpt f')

/-- `H^q_c` (`S = univ`) of a binary biproduct. -/
def hcBiprod (G G' : EtSh Λ Y) (q : ℕ) :
    c'.Hc Λ Set.univ (G ⊞ G') q ≃+ c'.Hc Λ Set.univ G q × c'.Hc Λ Set.univ G' q :=
  (Hiso Λ ((c'.ext Λ).mapIso (cutUnivIso (Λ := Λ) (G ⊞ G')) ≪≫ addBiprodIso (c'.ext Λ) G G' ≪≫
      biprod.mapIso ((c'.ext Λ).mapIso (cutUnivIso (Λ := Λ) G).symm)
        ((c'.ext Λ).mapIso (cutUnivIso (Λ := Λ) G').symm)) q).trans
    (Hbiprod Λ _ _ q)

end HcAdd

section Proj

end Proj

end RamanujanPetersson.EtPBC

end

end


