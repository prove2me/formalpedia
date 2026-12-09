-- Prove2me | Definitions.hex_00.hex_5e.Def_RPLib_FX_Lisse2D_053
-- name    : RPLib_FX_Lisse2D_053
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:17:08.783957+00:00
-- url     : https://prove2.me/theorems/005e5c01-3dd1-5fc0-88ea-327e8ee08214
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 053
-- statement:
--   File 053 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
--   * `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
--   * `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
--   * `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
--   * `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
--   * `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
--   * `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
--   * `S4.Def_RP_JacComplete_AJGreedy`: The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`
--   * `S4.Def_RP_JacSymB_Height`: S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`
--   * `S4.Def_RP_CdOne_KumGrp`: S4-PD (3)(iii)(K), part G: the decomposition group of a finite level
--   * `S4.Def_RP_CdOne_KumLev`: S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent
--   * `S4.Def_RP_CdOne_KumDesc`: S4-PD (3)(iii)(K), part D: valuations of a Kummer element are constant mod `n` on `Hgrp`-orbits
--   * `S4.Def_RP_Cone_KumAll`: S4-PD (4)/(5), E1 part K: the Kummer-closure property over every `E₀' ⊇ constFieldU`
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
--   * `S4.Def_RP_Cone_TwBdry`: S4-PD (4), arithmetic twist part 1: the boundary hypotheses `hD`, `ht` of `h2Equiv_frob`
--   * `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
--   * `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
--   * `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
--   * `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_42.hex_73.Def_RPLib_FX_Lisse2D_039
import Definitions.hex_17.hex_73.Def_RPLib_FX_Lisse2D_041
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042
import Definitions.hex_1c.hex_89.Def_RPLib_FX_Lisse2D_043
import Definitions.hex_46.hex_d5.Def_RPLib_FX_Lisse2D_044

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 053

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
* `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
* `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
* `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
* `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
* `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
* `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
* `S4.Def_RP_JacComplete_AJGreedy`: The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`
* `S4.Def_RP_JacSymB_Height`: S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`
* `S4.Def_RP_CdOne_KumGrp`: S4-PD (3)(iii)(K), part G: the decomposition group of a finite level
* `S4.Def_RP_CdOne_KumLev`: S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent
* `S4.Def_RP_CdOne_KumDesc`: S4-PD (3)(iii)(K), part D: valuations of a Kummer element are constant mod `n` on `Hgrp`-orbits
* `S4.Def_RP_Cone_KumAll`: S4-PD (4)/(5), E1 part K: the Kummer-closure property over every `E₀' ⊇ constFieldU`
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
* `S4.Def_RP_Cone_TwBdry`: S4-PD (4), arithmetic twist part 1: the boundary hypotheses `hD`, `ht` of `h2Equiv_frob`
* `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
* `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
* `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
* `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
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

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra Fq S]

variable {S}

variable [FiniteQuot S]

variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

@[simp] theorem divS_apply (f : K) (P : HeightOneSpectrum S) : divS S f P = ord P f := rfl

theorem divS_div {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) : divS S (f / g) = divS S f - divS S g := by
  ext P; simp [ord_div P hf hg]

variable [Infinite S]

theorem degS_divS_algebraMap {a : S} (ha : a ≠ 0) :
    degS Fq (divS S (algebraMap S K a)) =
      ((∑ P ∈ (finite_cnt ha).toFinset, cnt P a * deg Fq P : ℕ) : ℤ) := by
  unfold degS
  rw [Finsupp.sum_of_support_subset (s := (finite_cnt ha).toFinset)]
  · push_cast
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [divS_apply, ord_algebraMap P ha]
  · intro P hP
    simp only [Finsupp.mem_support_iff, divS_apply, ord_algebraMap P ha] at hP
    simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    exact_mod_cast hP
  · intro P _; simp

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U) (G : EtSh Λ U)

variable {j u0 G}

/-- **Sections of `j_* G` with a prescribed generic germ** (abstract form). -/
theorem exists_push_sec (hgen : ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart u0 G)
    (hone : ∀ (W : X.Etale) (d : (geomPtAt (j u0)).point.fiber.obj W), ∃ (W2 : X.Etale) (g : W2 ⟶ W)
      (d' : (geomPtAt (j u0)).point.fiber.obj W2), (geomPtAt (j u0)).point.fiber.map g d' = d ∧
      ∀ w₁ w₂ : W2.left, W2.hom w₁ = j u0 → W2.hom w₂ = j u0 → w₁ = w₂)
    (W : X.Etale) (b : (geomPtAt (j u0)).point.fiber.obj W) (m : stalk Λ ((push j Λ).obj G) (j u0))
    (hst : ∀ σ : Gal (j u0), (galAct (j u0) σ).app W b = b → galRep Λ ((push j Λ).obj G) (j u0) σ m = m) :
    ∃ y : ((push j Λ).obj G).obj.obj (op W),
      ((geomPtAt (j u0)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = m := by
  -- a representative `z2` of `m` at a lift `d'` above `b`, on a chart with one point over `j u0`
  obtain ⟨W0, c, z0, hz0⟩ :=
    (geomPtAt (j u0)).point.toPresheafFiber_jointly_surjective (P := ((push j Λ).obj G).obj) m
  let e1 : (geomPtAt (j u0)).point.fiber.Elements := ⟨W0, c⟩
  let e2 : (geomPtAt (j u0)).point.fiber.Elements := ⟨W, b⟩
  let h1 := IsCofiltered.minToLeft e1 e2
  let h2 := IsCofiltered.minToRight e1 e2
  let W1 : X.Etale := (IsCofiltered.min e1 e2).1
  let b1 : (geomPtAt (j u0)).point.fiber.obj W1 := (IsCofiltered.min e1 e2).2
  have hb1 : (geomPtAt (j u0)).point.fiber.map h1.1 b1 = c := h1.2
  have hb1' : (geomPtAt (j u0)).point.fiber.map h2.1 b1 = b := h2.2
  obtain ⟨W2, g2, d', hd', huniq⟩ := hone W1 b1
  let g : W2 ⟶ W := g2 ≫ h2.1
  have hg : (geomPtAt (j u0)).point.fiber.map g d' = b := by
    rw [Functor.map_comp_apply, hd', hb1']
  let z2 : ((push j Λ).obj G).obj.obj (op W2) := (((push j Λ).obj G).obj.map (g2 ≫ h1.1).op).hom z0
  have hz2 : ((geomPtAt (j u0)).point.toPresheafFiber W2 d' ((push j Λ).obj G).obj).hom z2 = m := by
    rw [Cech.germ_map, Functor.map_comp_apply, hd', hb1]
    exact hz0
  -- the transported data on `U`
  let bU : (geomPtAt u0).point.fiber.obj ((etPull j).obj W) := (openPtIso j u0).inv.hom.app W b
  let dU : (geomPtAt u0).point.fiber.obj ((etPull j).obj W2) := (openPtIso j u0).inv.hom.app W2 d'
  have hdU : (geomPtAt u0).point.fiber.map ((etPull j).map g) dU = bU :=
    (eInv_nat j u0 g d').trans (congrArg ((openPtIso j u0).inv.hom.app W) hg)
  have hz2U : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2) dU G.obj).hom z2 = pushTr j u0 G m := by
    rw [← hz2, ← pushTr_germ j u0 G W2 dU z2, eHom_inv j u0 W2 d']
  -- `pushTr m` is fixed by the stabilizer of `bU`
  have hstU : ∀ τ : Gal u0, (galAct u0 τ).app ((etPull j).obj W) bU = bU →
      galRep Λ G u0 τ (pushTr j u0 G m) = pushTr j u0 G m := by
    intro τ hτ
    let d'' : (geomPtAt (j u0)).point.fiber.obj W2 :=
      (openPtIso j u0).hom.hom.app W2 ((galAct u0 τ).app ((etPull j).obj W2) dU)
    have hpt : Cech.fpt (j u0) d' = Cech.fpt (j u0) d'' :=
      huniq _ _ (Cech.fib_over (j u0) d') (Cech.fib_over (j u0) d'')
    obtain ⟨σ, hσ⟩ := Cech.exists_galAct_eq_of_pt (j u0) d' d'' hpt
    have n1 := ConcreteCategory.congr_hom ((galAct (j u0) σ).naturality g) d'
    simp only [CategoryTheory.comp_apply] at n1
    have n2 := ConcreteCategory.congr_hom ((galAct u0 τ).naturality ((etPull j).map g)) dU
    simp only [CategoryTheory.comp_apply] at n2
    have hσb : (galAct (j u0) σ).app W b = b := by
      calc (galAct (j u0) σ).app W b
          = (galAct (j u0) σ).app W ((geomPtAt (j u0)).point.fiber.map g d') := by rw [hg]
        _ = (geomPtAt (j u0)).point.fiber.map g ((galAct (j u0) σ).app W2 d') := n1
        _ = (geomPtAt (j u0)).point.fiber.map g d'' := by rw [hσ]
        _ = (openPtIso j u0).hom.hom.app W ((comapPt j (geomPtAt u0)).fiber.map g
              ((galAct u0 τ).app ((etPull j).obj W2) dU)) := eHom_nat j u0 g _
        _ = (openPtIso j u0).hom.hom.app W ((galAct u0 τ).app ((etPull j).obj W) bU) := by
              rw [← hdU]
              exact congrArg ((openPtIso j u0).hom.hom.app W) n2.symm
        _ = (openPtIso j u0).hom.hom.app W bU := by rw [hτ]
        _ = b := eHom_inv j u0 W b
    have s1 : galRep Λ G u0 τ (pushTr j u0 G m) = ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2)
        ((galAct u0 τ).app ((etPull j).obj W2) dU) G.obj).hom z2 := by
      rw [← hz2U]
      exact Trans.galRep_germ u0 Λ G τ _ dU z2
    have s2 : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2)
        ((galAct u0 τ).app ((etPull j).obj W2) dU) G.obj).hom z2 =
        pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W2 d'' ((push j Λ).obj G).obj).hom z2) :=
      (pushTr_germ j u0 G W2 _ z2).symm
    have s3 : pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W2 d'' ((push j Λ).obj G).obj).hom z2) =
        pushTr j u0 G m := by
      rw [← hσ]
      exact congrArg (pushTr j u0 G) ((Trans.galRep_germ (j u0) Λ ((push j Λ).obj G) σ W2 d' z2).symm.trans
        ((congrArg (galRep Λ ((push j Λ).obj G) (j u0) σ) hz2).trans (hst σ hσb)))
    exact s1.trans (s2.trans s3)
  -- a section on `U` with germ `pushTr m` at `bU`
  obtain ⟨y, hy⟩ := exists_sec_orb hgen hG hch hstU
  refine ⟨y, ?_⟩
  -- its restriction to `W2` is `z2`: compare on `U`
  have e3 : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2) dU G.obj).hom
      ((G.obj.map ((etPull j).map g).op).hom y) = pushTr j u0 G m := by
    rw [Cech.germ_map, hdU]
    exact hy
  have hs' : (((push j Λ).obj G).obj.map g.op).hom y = z2 := by
    refine GenUniq.eq_of_germ u0 hgen hG ((etPull j).obj W2) _ _ fun a => ?_
    have hpt : Cech.fpt u0 dU = Cech.fpt u0 a :=
      uniq_pull j u0 W2 huniq _ _ (Cech.fib_over u0 dU) (Cech.fib_over u0 a)
    obtain ⟨τ, rfl⟩ := Cech.exists_galAct_eq_of_pt u0 dU a hpt
    exact (Trans.galRep_germ u0 Λ G τ _ dU ((G.obj.map ((etPull j).map g).op).hom y)).symm.trans
      ((congrArg (galRep Λ G u0 τ) (e3.trans hz2U.symm)).trans (Trans.galRep_germ u0 Λ G τ _ dU z2))
  have hfin : ((geomPtAt (j u0)).point.toPresheafFiber W ((geomPtAt (j u0)).point.fiber.map g d')
      ((push j Λ).obj G).obj).hom y = m :=
    (Cech.germ_map ((push j Λ).obj G) g (j u0) d' y).symm.trans
      ((congrArg ((geomPtAt (j u0)).point.toPresheafFiber W2 d' ((push j Λ).obj G).obj).hom hs').trans hz2)
  exact (congrArg (fun b' => ((geomPtAt (j u0)).point.toPresheafFiber W b' ((push j Λ).obj G).obj).hom y)
    hg).symm.trans hfin

end Push

section Spec

end Spec

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i] (Λ : Type u) [CommRing Λ] (η : U')

/-- The Galois isomorphism `Gal (j' η) ≃* Gal (i η)` through `Gal η`. -/
def chainGal : Gal (j' η) ≃* Gal (i η) := (galTrEquiv j' η).trans (galTrEquiv i η).symm

theorem galTr_chainGal (σ : Gal (j' η)) : galTr i η (chainGal j' i η σ) = galTr j' η σ :=
  (galTrEquiv i η).apply_symm_apply (galTrEquiv j' η σ)

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i] (η : U')

theorem chainGal_apply (σ : Gal (j' η)) (x : SeparableClosure (Y.residueField (i η))) :
    chainGal j' i η σ x = chainSep j' i η (σ ((chainSep j' i η).symm x)) := rfl

end Chain

section Tr

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

end P1

end RamanujanPetersson.EtCompact.GenFld

end

end

-- ===== S4.Def_RP_CP4a_Lift =====
section

/-!
# S4-CP4a, part f4: inertia lifting (`BdryLift`) holds

* `exists_mul_mem_inertia` (abstract, profinite): if `H` acts on `B` with invariants `A'` and `g₁` acts trivially on
  `A' / (P ∩ A')`, then some `g₁ h` (`h ∈ H`) lies in the inertia group of `P`.
* `exists_prime_comap_eq`: lying over along an injective integral algebra map.
* `bdryLift`: `BdryLift A K R0` for every chart ring `R0`: inertia groups of finite levels `L ≤ K_U` at nonzero primes
  are restrictions of inertia groups of boundary primes of the pro-chart.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section AbsLift

end AbsLift

section AbsLiftFix

end AbsLiftFix

section Concrete

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- The profinite step at the pro-chart: `g₁` trivial on `B^{Gal(K_U/L)}` mod `P` ⇒ `g₁ h ∈ I(P)`, `h ∈ Gal(K_U/L)`. -/
theorem exists_fix_mul_mem_inertia {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [FiniteDimensional K L] (P : Ideal (proChart A K R0)) [P.IsPrime] (g1 : Pi1 A K)
    (hg1 : ∀ b : proChart A K R0, (∀ σ ∈ (IntermediateField.restrict hLU).fixingSubgroup,
      σ (b : maxUnram A K) = b) → g1 • b - b ∈ P) :
    ∃ h ∈ (IntermediateField.restrict hLU).fixingSubgroup, ∀ b : proChart A K R0, (g1 * h) • b - b ∈ P := by
  haveI : FiniteDimensional K (IntermediateField.restrict hLU) :=
    (IntermediateField.restrictAlgEquiv hLU).toLinearEquiv.finiteDimensional
  letI : TopologicalSpace (proChart A K R0) := ⊥
  haveI : DiscreteTopology (proChart A K R0) := ⟨rfl⟩
  haveI : ContinuousSMul (Pi1 A K) (proChart A K R0) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    refine Subgroup.isOpen_mono (H₁ := fixElt A K (x : maxUnram A K)) (fun σ hσ => ?_) (fixElt_isOpen A K _)
    exact Subtype.ext hσ
  haveI : CompactSpace (IntermediateField.restrict hLU).fixingSubgroup :=
    isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed _).isCompact
  exact exists_mul_mem_inertia_fix (R0 := R0) (IntermediateField.restrict hLU).fixingSubgroup P g1
    fun b hb => hg1 b fun σ hσ => congrArg Subtype.val (hb σ hσ)

end Concrete

end

end RamanujanPetersson.CP4a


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

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' coe_piInf X_ne_zero' residue_bijective piInf_ne_zero)

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

variable {K S}

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]

@[simp] theorem divS_apply (f : L) (P : HeightOneSpectrum S) : divS S f P = ord P f := rfl

theorem divS_div {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) : divS S (f / g) = divS S f - divS S g := by
  ext P; simp [ord_div P hf hg]

theorem degS_divS_algebraMap {a : S} (ha : a ≠ 0) :
    degS K (divS S (algebraMap S L a)) =
      ((∑ P ∈ (finite_cnt ha).toFinset, cnt P a * deg K P : ℕ) : ℤ) := by
  unfold degS
  rw [Finsupp.sum_of_support_subset (s := (finite_cnt ha).toFinset)]
  · push_cast
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [divS_apply, ord_algebraMap P ha]
  · intro P hP
    simp only [Finsupp.mem_support_iff, divS_apply, ord_algebraMap P ha] at hP
    simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    exact_mod_cast hP
  · intro P _; simp

end Generic

section OinfDim

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

theorem dq_span_piInf : dq K (Ideal.span {piInf K}) = 1 := by
  have hb := residue_bijective K
  rw [← Ideal.Quotient.algebraMap_eq] at hb
  let e := LinearEquiv.ofBijective (Algebra.linearMap K (Oinf K ⧸ Ideal.span {piInf K})) hb
  rw [dq_eq_rank, ← e.rank_eq, rank_self]
  simp

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_B =====
section

/-!
# Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)

Port of the second half of `RR_B` (S3-RR) from a finite `Fq` to an arbitrary field `K`, using the
`ℕ∞`-valued codimension `cd` and `Data.AxiomsK` of part A.  The definitions (`gamma`, `iota`,
`genus`, `Omega`, `wsmul`, `IsCanonical`) and the `General` lemmas of `RR_B` are reused unchanged.
Main results: `cd_adelesK` (`dim A/(A(D)+F) = iota D`), `finrank_OmegaK`, `exists_eq_wsmulK`,
`exists_isCanonicalK`, `riemannRochK` (`ℓ D - ℓ (W - D) = deg D + ℓ 0 - g`), `degD_canonicalK`,
`ell_eq_of_large_degDK` (`ℓ D = deg D + ℓ 0 - g` once `deg D > 2g - 2ℓ 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] {d : Data K F ι}

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-- Any two Weil differentials, the first nonzero, satisfy `ω₂ = x • ω₁` (Stichtenoth 1.5.9). -/
theorem exists_eq_wsmulK (hd : d.AxiomsK) {ω1 ω2 : Module.Dual K d.adeles} {A1 A2 : ι →₀ ℤ}
    (h1 : ω1 ∈ d.Omega A1) (h2 : ω2 ∈ d.Omega A2) (hω1 : ω1 ≠ 0) : ∃ x : F, ω2 = d.wsmul x ω1 := by
  by_cases hω2 : ω2 = 0
  · exact ⟨0, by rw [hω2, zero_wsmul]⟩
  obtain ⟨P⟩ := hd.nonempty
  have hP := hd.deg_pos P
  set n : ℕ := (3 * d.gamma - d.degD A1 - d.degD A2).toNat + 1 with hn
  set B : ι →₀ ℤ := n • Finsupp.single P 1 with hB
  have hdegB : d.degD B = n * d.deg P := by rw [hB, degD_nsmul, degD_single, one_mul]
  have hnP : (n : ℤ) ≤ n * d.deg P := by
    have : (1 : ℤ) ≤ d.deg P := by exact_mod_cast hP
    nlinarith
  have hn1 : (n : ℤ) ≥ 3 * d.gamma - d.degD A1 - d.degD A2 + 1 := by omega
  -- dimension of Ω(-B)
  have hneg : d.degD (-B) < 0 := by rw [degD_neg, hdegB]; omega
  have hiota : (Module.finrank K (d.Omega (-B)) : ℤ) = n * d.deg P + d.gamma := by
    rw [finrank_OmegaK hd, iota_eqK hd, ell_eq_zero_of_degD_negK hd hneg, degD_neg, hdegB]; ring
  have := finite_OmegaK hd (-B)
  -- the two subspaces
  have hU : ∀ {ω : Module.Dual K d.adeles} {A : ι →₀ ℤ}, ω ∈ d.Omega A →
      (d.LD (A + B)).map (d.wsmulL ω) ≤ d.Omega (-B) := by
    rintro ω A hω _ ⟨x, hx, rfl⟩
    refine d.wsmul_mem_Omega (D' := A) ?_ hω
    rwa [sub_neg_eq_add]
  have hdim : ∀ {ω : Module.Dual K d.adeles} {A : ι →₀ ℤ}, ω ≠ 0 →
      Module.finrank K ((d.LD (A + B)).map (d.wsmulL ω)) = d.ell (A + B) := fun hω =>
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (d.wsmulL_injective hω) _)).symm
  have hl : ∀ A : ι →₀ ℤ, d.degD A + n * d.deg P - d.gamma ≤ d.ell (A + B) := fun A => by
    have := defect_le_gammaK hd (A + B); rw [degD_add, hdegB] at this; linarith
  set U1 := (d.LD (A1 + B)).map (d.wsmulL ω1)
  set U2 := (d.LD (A2 + B)).map (d.wsmulL ω2)
  have hU1 : U1 ≤ d.Omega (-B) := hU h1
  have hU2 : U2 ≤ d.Omega (-B) := hU h2
  have : FiniteDimensional K U1 := Submodule.finiteDimensional_of_le hU1
  have : FiniteDimensional K U2 := Submodule.finiteDimensional_of_le hU2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U1 U2
  have hsup : Module.finrank K ↥(U1 ⊔ U2) ≤ Module.finrank K (d.Omega (-B)) :=
    Submodule.finrank_mono (sup_le hU1 hU2)
  rw [hdim hω1, hdim hω2] at hsum
  have hinf : U1 ⊓ U2 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, add_zero] at hsum
    have := hl A1
    have := hl A2
    have : (Module.finrank K ↥(U1 ⊔ U2) : ℤ) ≤ Module.finrank K (d.Omega (-B)) := by exact_mod_cast hsup
    have hs : (Module.finrank K ↥(U1 ⊔ U2) : ℤ) = d.ell (A1 + B) + d.ell (A2 + B) := by exact_mod_cast hsum
    nlinarith
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x1, -, hx1⟩, ⟨x2, -, hx2⟩⟩ := hη
  simp only [wsmulL_apply] at hx1 hx2
  have hx20 : x2 ≠ 0 := by
    rintro rfl; rw [zero_wsmul] at hx2; exact hη0 hx2.symm
  refine ⟨x1 * x2⁻¹, ?_⟩
  rw [← wsmul_wsmul, hx1, ← hx2, inv_wsmul_wsmul _ hx20]

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

/-- `Ω(D) = L(W - D) • ω` for `ω` with divisor `W`. -/
theorem map_LD_eq_OmegaK (hd : d.AxiomsK) {ω : Module.Dual K d.adeles} (hω : ω ≠ 0) {W : ι →₀ ℤ}
    (hW : ∀ D, ω ∈ d.Omega D ↔ D ≤ W) (D : ι →₀ ℤ) :
    (d.LD (W - D)).map (d.wsmulL ω) = d.Omega D := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact d.wsmul_mem_Omega hx ((hW W).2 le_rfl)
  · intro η hη
    obtain ⟨x, rfl⟩ := exists_eq_wsmulK hd ((hW W).2 le_rfl) hη hω
    refine ⟨x, ?_, rfl⟩
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    rw [d.wsmul_mem_Omega_iff hx, hW] at hη
    rw [SetLike.mem_coe, d.mem_LD_iff_div hx, Finsupp.le_def]
    rw [Finsupp.le_def] at hη
    intro i; have := hη i
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this ⊢
    omega

/-- `dim Ω(D) = ℓ(W - D)`. -/
theorem iota_eq_ellK (hd : d.AxiomsK) {W : ι →₀ ℤ} (hW : d.IsCanonical W) (D : ι →₀ ℤ) :
    d.iota D = d.ell (W - D) := by
  obtain ⟨ω, hω, hWω⟩ := hW
  rw [← finrank_OmegaK hd, ← map_LD_eq_OmegaK hd hω hWω D, ell]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (d.wsmulL_injective hω) _)).symm

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacSymB_Noeth =====
section

/-!
# S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`

`X^g` and `Sym^g X` are of finite type over `k` (Artin-Tate for the invariants), `X^g` is a finite `Sym^g X`-module,
`Sym^g X` is Noetherian, `symMap` is functorial, and the kernel of a `k`-point of a ring `≃ₐ` a polynomial ring in `g`
variables is generated by `g` elements.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Comp

end Comp

section Noeth

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] {g : ℕ}

instance : Algebra.FiniteType (SymRing k B g) (XPow k B g) :=
  Algebra.FiniteType.of_restrictScalars_finiteType (R := k) (S := SymRing k B g) (A := XPow k B g)

instance moduleFinite_symRing : Module.Finite (SymRing k B g) (XPow k B g) := Algebra.IsIntegral.finite

instance finiteType_symRing : Algebra.FiniteType k (SymRing k B g) :=
  ⟨fg_of_fg_of_fg (A := k) (B := SymRing k B g) (C := XPow k B g) Algebra.FiniteType.out
    Module.Finite.fg_top Subtype.val_injective⟩

instance isNoetherianRing_symRing : IsNoetherianRing (SymRing k B g) :=
  Algebra.FiniteType.isNoetherianRing k _

instance isNoetherianRing_xPow : IsNoetherianRing (XPow k B g) :=
  Algebra.FiniteType.isNoetherianRing k _

end Noeth

section Point

variable {k : Type*} [Field k] {g : ℕ}

/-- The kernel of a `k`-point of a ring isomorphic to `k[X_1, ..., X_g]` is generated by `g` elements. -/
theorem ker_eq_span_of_equiv {R : Type*} [CommRing R] [Algebra k R] (e : R ≃ₐ[k] MvPolynomial (Fin g) k)
    (ψ : R →ₐ[k] k) :
    RingHom.ker ψ = Ideal.span (Set.range fun j : Fin g =>
      e.symm (MvPolynomial.X j) - algebraMap k R (ψ (e.symm (MvPolynomial.X j)))) := by
  set I := Ideal.span (Set.range fun j : Fin g =>
      e.symm (MvPolynomial.X j) - algebraMap k R (ψ (e.symm (MvPolynomial.X j))))
  have hq : (Ideal.Quotient.mkₐ k I).comp (e.symm : MvPolynomial (Fin g) k →ₐ[k] R) =
      ((Algebra.ofId k (R ⧸ I)).comp ψ).comp (e.symm : MvPolynomial (Fin g) k →ₐ[k] R) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply]
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hq' : ∀ r : R, Ideal.Quotient.mk I r = algebraMap k (R ⧸ I) (ψ r) := fun r => by
    have h := DFunLike.congr_fun hq (e r)
    have he : (e.symm : MvPolynomial (Fin g) k →ₐ[k] R) (e r) = r := e.symm_apply_apply r
    simp only [AlgHom.comp_apply, he, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply] at h
    exact h
  apply le_antisymm
  · intro r hr
    rw [← Ideal.Quotient.eq_zero_iff_mem, hq', (RingHom.mem_ker).1 hr, map_zero]
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker]

end Point

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacChunkA_G =====
section

/-!
# Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`

For a subgroup `H` of `Bir k X`: charts `X` indexed by `H`, overlaps `V σ τ := W (τ⁻¹ σ)` and transitions
`x ↦ (τ⁻¹ σ) x` form pointwise gluing data `gD H`. `G H` is the glued scheme, `ι H σ : X ⟶ G H` the charts
(open immersions), `sG H` the structure morphism to `Spec k` (lft), `G H` is reduced and irreducible, and
`L H h` (chart `σ ↦ h σ`) is the left action of `H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

variable (H : Subgroup (Bir k X))

noncomputable instance : (G H).Over (Spec (.of k)) where
  hom := sG H

instance (σ : H) : (ι H σ).IsOver (Spec (.of k)) := ⟨ι_sG H σ⟩

instance (σ : H) : IsOpenImmersion (ι H σ) := Scheme.GlueData.ι_isOpenImmersion (gD H).toGlueData σ

instance : LocallyOfFiniteType (G H ↘ Spec (.of k)) := by
  have hP : ∀ σ : H, LocallyOfFiniteType (ι H σ ≫ sG H) := fun σ => by
    rw [ι_sG]
    all_goals infer_instance
  first
  | exact IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (gD H).toGlueData.openCover hP
  | exact (set_option backward.isDefEq.respectTransparency.types false in
      IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (gD H).toGlueData.openCover hP)

instance : IsReduced (G H) := by
  have : ∀ σ, IsReduced ((gD H).toGlueData.openCover.X σ) := fun _ => (inferInstance : IsReduced X)
  exact IsReduced.of_openCover _ (gD H).toGlueData.openCover

lemma ι_meet (σ τ : H) : ∃ x y, ι H σ x = ι H τ y := by
  obtain ⟨x, hx⟩ := (dense_W ((τ : Bir k X)⁻¹ * (σ : Bir k X))).nonempty
  refine ⟨x, (tHH H σ τ ⟨x, hx⟩).1, ?_⟩
  exact (congrArg (fun φ => φ ⟨x, hx⟩) (ι_glue H σ τ)).symm

instance : IrreducibleSpace (G H) := by
  rw [irreducibleSpace_def]
  have hirr : ∀ σ : H, IsIrreducible (Set.range (ι H σ)) := fun σ => by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ X).image _ (ι H σ).continuous.continuousOn
  have hcl : closure (Set.range (ι H 1)) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨σ, x, rfl⟩ := (gD H).toGlueData.ι_jointly_surjective g
    obtain ⟨y, z, hyz⟩ := ι_meet H σ 1
    have hs := subset_closure_inter_of_isPreirreducible_of_isOpen (hirr σ).isPreirreducible
      (ι H 1).isOpenEmbedding.isOpen_range ⟨_, ⟨y, rfl⟩, ⟨z, hyz.symm⟩⟩
    exact closure_mono Set.inter_subset_right (hs ⟨x, rfl⟩)
  have h1 := isIrreducible_iff_closure.2 (hirr 1)
  rw [hcl] at h1
  exact h1

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_Pt =====
section

/-!
# Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`

For a strict chunk `C` with `H := C.H` and `G := G C.H`:
* `ι_eq_iff_mul`: for closed `x y`, `ι σ x = ι τ y ↔ σ λ_x = τ λ_y`;
* `Pt C : {g : G // IsClosed {g}} → C.H`, `ι σ x ↦ σ λ_x` (`Pt_ι`), equivariant for the left action (`Pt_L`);
* `PtEquiv C : {g : G // IsClosed {g}} ≃ C.H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Charts

variable (H : Subgroup (Bir k X))

lemma isClosed_ι (σ : H) (x : X) (hx : IsClosed {x}) : IsClosed {ι H σ x} :=
  isClosed_singleton_apply (X ↘ Spec (.of k)) (G H ↘ Spec (.of k)) (ι H σ) (ι_sG H σ) x hx

lemma isClosed_of_ι (σ : H) (x : X) (h : IsClosed {ι H σ x}) : IsClosed {x} := by
  have e : (ι H σ) ⁻¹' {ι H σ x} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (ι H σ).isOpenEmbedding.injective.eq_iff
  rw [← e]
  exact h.preimage (ι H σ).continuous

end Charts

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Ext =====
section

/-!
# Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise

* `G_ext`: two `k`-morphisms from a reduced `k`-scheme locally of finite type into `G H` that agree on closed
  points are equal (the charts of `G H` are separated, `G H` itself need not be known separated);
* `glueG`: morphisms into `G H` on the members of a family of open immersions covering the closed points glue,
  once they agree on closed points;
* `PtT`, `lamT`: total versions of `Pt` and `lamB` (value `1` away from closed points).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Ext

variable (H : Subgroup (Bir k X))

/-- `k`-morphisms into `G H` from a reduced `k`-scheme locally of finite type agree once they agree on closed
points. -/
theorem G_ext {T : Scheme.{u}} [IsReduced T] (sT : T ⟶ Spec (.of k)) [LocallyOfFiniteType sT]
    (f g : T ⟶ G H) (hf : f ≫ sG H = sT) (hg : g ≫ sG H = sT)
    (h : ∀ t, IsClosed {t} → f t = g t) : f = g := by
  haveI : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace sT
  refine Scheme.hom_ext_of_forall f g fun t => ?_
  obtain ⟨σ, x, hx⟩ := exists_chart H (f t)
  have hle : f ⁻¹ᵁ (ι H σ).opensRange ≤ g ⁻¹ᵁ (ι H σ).opensRange := by
    refine opens_le_of_closedPoints _ _ fun s hs hsc => ?_
    have e : f s = g s := h s hsc
    refine (Scheme.Hom.mem_preimage _).2 ?_
    rw [← e]
    exact (Scheme.Hom.mem_preimage _).1 hs
  let U : T.Opens := f ⁻¹ᵁ (ι H σ).opensRange
  have hfU : Set.range (U.ι ≫ f) ⊆ Set.range (ι H σ) := by
    rintro _ ⟨s, rfl⟩
    exact Scheme.Hom.mem_opensRange.1 ((Scheme.Hom.mem_preimage _).1 s.2)
  have hgU : Set.range (U.ι ≫ g) ⊆ Set.range (ι H σ) := by
    rintro _ ⟨s, rfl⟩
    exact Scheme.Hom.mem_opensRange.1 ((Scheme.Hom.mem_preimage _).1 (hle s.2))
  have efU : IsOpenImmersion.lift (ι H σ) (U.ι ≫ f) hfU ≫ ι H σ = U.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have egU : IsOpenImmersion.lift (ι H σ) (U.ι ≫ g) hgU ≫ ι H σ = U.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have key : IsOpenImmersion.lift (ι H σ) (U.ι ≫ f) hfU = IsOpenImmersion.lift (ι H σ) (U.ι ≫ g) hgU := by
    refine ext_X (U.ι ≫ sT) _ _ ?_ ?_ ?_
    · rw [← ι_sG H σ, ← Category.assoc, efU, Category.assoc, hf]
    · rw [← ι_sG H σ, ← Category.assoc, egU, Category.assoc, hg]
    · intro s hs
      apply (ι H σ).isOpenEmbedding.injective
      have hs' : IsClosed {s.1} := isClosed_singleton_apply (U.ι ≫ sT) sT U.ι rfl s hs
      have e1 : (ι H σ) (IsOpenImmersion.lift (ι H σ) (U.ι ≫ f) hfU s) = f s.1 :=
        congrArg (fun φ => φ s) efU
      have e2 : (ι H σ) (IsOpenImmersion.lift (ι H σ) (U.ι ≫ g) hgU s) = g s.1 :=
        congrArg (fun φ => φ s) egU
      rw [e1, e2]
      exact h s.1 hs'
  refine ⟨U, (Scheme.Hom.mem_preimage _).2 (Scheme.Hom.mem_opensRange.2 ⟨x, hx⟩), ?_⟩
  rw [← efU, ← egU, key]

end Ext

section Glue

variable (H : Subgroup (Bir k X)) {T : Scheme.{u}} [IsReduced T] (sT : T ⟶ Spec (.of k))
  [LocallyOfFiniteType sT] {J : Type u} (P : J → Scheme.{u}) (j : ∀ i, P i ⟶ T) [∀ i, IsOpenImmersion (j i)]

variable (φ : ∀ i, P i ⟶ G H) (hcov : ∀ t, IsClosed {t} → ∃ i, ∃ p : P i, j i p = t)
  (hφ : ∀ i, φ i ≫ sG H = j i ≫ sT)
  (hcomp : ∀ i i' (p : P i) (p' : P i'), IsClosed {p} → IsClosed {p'} → j i p = j i' p' → φ i p = φ i' p')

include hφ hcomp in
lemma glueG_compat (a b : J) :
    pullback.fst (j a) (j b) ≫ φ a = pullback.snd (j a) (j b) ≫ φ b := by
  haveI : IsReduced (pullback (j a) (j b)) := isReduced_of_isOpenImmersion (pullback.fst (j a) (j b) ≫ j a)
  refine G_ext H (pullback.fst (j a) (j b) ≫ j a ≫ sT) _ _ ?_ ?_ ?_
  · rw [Category.assoc, hφ]
  · rw [Category.assoc, hφ, pullback.condition_assoc]
  · intro r hr
    have h1 : IsClosed {pullback.fst (j a) (j b) r} :=
      isClosed_singleton_apply (pullback.fst (j a) (j b) ≫ j a ≫ sT) (j a ≫ sT) _ rfl r hr
    have h2 : IsClosed {pullback.snd (j a) (j b) r} :=
      isClosed_singleton_apply (pullback.fst (j a) (j b) ≫ j a ≫ sT) (j b ≫ sT) _
        (by rw [← pullback.condition_assoc]) r hr
    have e : j a (pullback.fst (j a) (j b) r) = j b (pullback.snd (j a) (j b) r) :=
      congrArg (fun ψ => ψ r) (pullback.condition (f := j a) (g := j b))
    exact hcomp a b _ _ h1 h2 e

/-- Pointwise gluing of morphisms into `G H`. -/
noncomputable def glueG : T ⟶ G H :=
  (coverOfClosed sT P j hcov).glueMorphisms φ (glueG_compat H sT P j φ hφ hcomp)

@[reassoc]
lemma glueG_fac (i : J) : j i ≫ glueG H sT P j φ hcov hφ hcomp = φ i :=
  Scheme.Cover.ι_glueMorphisms (coverOfClosed sT P j hcov) φ _ i

lemma glueG_over : glueG H sT P j φ hcov hφ hcomp ≫ sG H = sT :=
  Scheme.Cover.hom_ext (coverOfClosed sT P j hcov) _ _ fun (i : J) =>
    (glueG_fac_assoc H sT P j φ hcov hφ hcomp i (sG H)).trans (hφ i)

lemma glueG_apply (i : J) (p : P i) : glueG H sT P j φ hcov hφ hcomp (j i p) = φ i p :=
  congrArg (fun ψ => ψ p) (glueG_fac H sT P j φ hcov hφ hcomp i)

end Glue

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_PicSurj =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)

* `phi1 : Sym¹ B → B` (identity on points), `ptSet_phi1`, `liftTuple_phi1`;
* `rangeJ K F`: the image of `jacPic0` in `Pic`; `psiJ_mem_rangeJ`; `psiJ_of_pt` (points `y` of `S_g` with `y u0 ≠ 0`);
* **`jacPic0_surjective`**: for `g ≥ 1` the points `Q + c` (`c` = all but one point of a fixed point of `X0`) give
  `[Q] - [q0] ∈ rangeJ` for all `Q` off the zeros of `f = padMap phi1 c u0`, and `pic0_le_of_gen` finishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section One

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] [IsReduced B]
  [Algebra.FiniteType k B]

open Classical in
theorem ptSet_phi1 (x : B →ₐ[k] k) : ptSet (x.comp (phi1 (k := k) (B := B))) = {x} := by
  rw [comp_phi1, ptSet_symPt]
  ext y
  simp [eq_comm]

theorem liftTuple_phi1 (x : B →ₐ[k] k) : liftTuple (x.comp (phi1 (k := k) (B := B))) = fun _ => x := by
  classical
  funext i
  have h := (mem_ptSet (x.comp (phi1 (k := k) (B := B))) (liftTuple (x.comp phi1) i)).2 ⟨i, rfl⟩
  rw [ptSet_phi1] at h
  exact Finset.mem_singleton.1 h

end One

section Surj

end Surj

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJLoc =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point

* `exists_secE`: through a closed point `φ0` and any finite `E` avoiding the roots of some `b ≠ 0` (in `x`),
  a section `s` with exact poles, only simple zeros, and zero set `Z ⊇ E ∪ {φ0}` of any size.
* `exists_nuE`: `ν`-data `D` with `ν(Z \ E) = E` (`exists_role`), `Z \ E = {φ0} ∪ c`.
* `pieceF D c` (`good` at `Q + c`), `PieceR D c = B[1/pieceF]`, **`pieceMap D c : Sym^g B → B[1/pieceF]`**
  (points `Q ↦ ν(Q + c)`, `ptSet_pieceMap`); `clsK_nuF`: `[ν(A)] = [Hn] - [A]`.
* **`exists_piece`**: the package for a closed point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AJLoc

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {r : ℕ} (c : Fin r → (Rfin K F →ₐ[K] K))

theorem ptSet_padPt1 (Q : Rfin K F →ₐ[K] K) :
    ptSet (padPt (phi1 (k := K) (B := Rfin K F)) c rfl Q) = insert Q (Finset.univ.image c) := by
  rw [ptSet_padPt, ptSet_phi1, Finset.insert_eq]

end AJLoc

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

/-- **Moving one entry**: `Q ↦ u(t[j := Q])` is a function on `B`. -/
theorem exists_update_elt {n : ℕ} (t : Fin n → (B →ₐ[k] k)) (j : Fin n) (u : SymRing k B n) :
    ∃ w : B, ∀ Q : B →ₐ[k] k, Q w = symPt (Function.update t j Q) u := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by have := j.isLt; omega⟩
  refine ⟨padMap (phi1 (k := k) (B := B)) (t ∘ j.succAbove) (Nat.add_comm 1 r) u, fun Q => ?_⟩
  have e := comp_padMap (phi1 (k := k) (B := B)) (t ∘ j.succAbove) (Nat.add_comm 1 r) Q
  rw [padPt, liftTuple_phi1, symPt_update_eq] at e
  exact AlgHom.congr_fun e u

end Greedy

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Height =====
section

/-!
# S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`

Specialising the first `j` coordinates at a `k`-point gives a strictly increasing chain of `g + 1` primes of `X^g`
below the point; integrality (incomparability) keeps it strict on `Sym^g X`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Height

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

/-- The local ring of `Sym^g X` at a closed point has dimension at least `g`. -/
theorem le_ringKrullDim_localization (hB : ¬ IsField B) (M : Ideal (SymRing k B g)) [M.IsMaximal] :
    (g : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime M) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq (k := k) M
  have h := IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)
  refine le_of_le_of_eq ?_ h.symm
  rw [← hφ, ← symPt_liftTuple φ]
  exact_mod_cast le_height_ker hB (liftTuple φ)

end Height

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_CdOne_KumGrp =====
section

/-!
# S4-PD (3)(iii)(K), part G: the decomposition group of a finite level

For a normal finite level `ML ≤ K_U` and an intermediate field `E` of `K_U / E₀`:
* `resML`: restriction `π₁(U) → Gal(ML/K)`, `resML_apply`; `toPi1`: `Gal(K_U/E₀) → π₁(U)`;
* `Hgrp`: the image of `Gal(K_U/E)` in `Gal(ML/K)`; `exists_of_mem_Hgrp`, `Hgrp_fix` (it fixes `ML ∩ E`) and
  `mem_of_Hgrp_fix` (its fixed elements lie in `E`, by infinite Galois theory).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [Algebra A K]

variable (E₀ : IntermediateField K (maxUnram A K)) (E : IntermediateField E₀ (maxUnram A K))
  {ML : IntermediateField K (AlgebraicClosure K)} (hLU : ML ≤ maxUnram A K) [Normal K ML]

/-- `Hgrp` fixes `ML ∩ E`. -/
theorem Hgrp_fix {τ : ML ≃ₐ[K] ML} (hτ : τ ∈ Hgrp A E₀ E hLU) {x : ML}
    (hx : ∃ e : E, ((e : maxUnram A K) : AlgebraicClosure K) = x) : τ x = x := by
  obtain ⟨ρ, hρ, hτρ⟩ := exists_of_mem_Hgrp A E₀ E hLU hτ
  obtain ⟨e, he⟩ := hx
  have hxe : IntermediateField.inclusion hLU x = (e : maxUnram A K) := Subtype.ext he.symm
  apply Subtype.ext
  rw [hτρ, hxe, (mem_fixingSubgroup_iff _ _).1 hρ e e.2, he]

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_KumLev =====
section

/-!
# S4-PD (3)(iii)(K), part L: level lemmas for the Kummer-closure descent

* `exists_underI_eq`: every prime of `B_M` lies under a prime of `B_L` (`M ≤ L`);
* `hgrp_dvd`: for a Kummer element `b` of a Galois extension `L/E` inside `K_U` (every `σ b / b` an `l`-th power in
  `L`, stated as `σ b = c ^ l * b`) and a finite unramified level `ML ∋ b`, every `τ ∈ Hgrp` changes the valuations of `b` by multiples of `l`;
* `constLevel_le_map`: the constant level `K(𝔽_{p^m})` lies in every `E ⊇ E₀ = constFieldU`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField IsDedekindDomain RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

set_option synthInstance.maxHeartbeats 400000 in
/-- `τ ∈ Hgrp` moves the valuations of a Kummer element `b` by multiples of `l`. -/
theorem hgrp_dvd (hperf : ∀ (p : Ideal A) [p.IsMaximal], PerfectField p.ResidueField)
    (E₀ : IntermediateField K (maxUnram A K)) (E : IntermediateField E₀ (maxUnram A K))
    (L : IntermediateField E (maxUnram A K)) [Normal E L] (l : ℕ)
    {ML : IntermediateField K (AlgebraicClosure K)} (hLU : ML ≤ maxUnram A K) [Normal K ML]
    (hML : ML ∈ unramSet A K)
    [IsDedekindDomain (integralClosure A ML)] [IsFractionRing (integralClosure A ML) ML]
    (b : L) (hb0 : b ≠ 0) (hb : ∀ σ : L ≃ₐ[E] L, ∃ c : L, σ b = c ^ l * b)
    (bL : ML) (hbL : (bL : AlgebraicClosure K) = ((b : maxUnram A K) : AlgebraicClosure K))
    {τ : ML ≃ₐ[K] ML} (hτ : τ ∈ Hgrp A E₀ E hLU) (w : HeightOneSpectrum (integralClosure A ML)) :
    (l : ℤ) ∣ WithZero.log (w.valuation ML (τ bL)) - WithZero.log (w.valuation ML bL) := by
  obtain ⟨ρ, hρ, hτρ⟩ := exists_of_mem_Hgrp A E₀ E hLU hτ
  let σ : L ≃ₐ[E] L := (E.fixingSubgroupEquiv ⟨ρ, hρ⟩).restrictNormal L
  obtain ⟨c, hc'⟩ := hb σ
  have hβ0 : (bL : AlgebraicClosure K) ≠ 0 := by
    rw [hbL]
    simpa using hb0
  have hbL0 : bL ≠ 0 := by
    intro h
    apply hβ0
    rw [h, ZeroMemClass.coe_zero]
  have hτ0 : τ bL ≠ 0 := (map_ne_zero τ).2 hbL0
  have hx : IntermediateField.inclusion hLU bL = (b : maxUnram A K) := Subtype.ext hbL
  have h3 : ((σ b : L) : maxUnram A K) = ρ (b : maxUnram A K) :=
    AlgEquiv.restrictNormal_apply L _ b
  have hτb : ((τ bL : ML) : AlgebraicClosure K) =
      ((c : maxUnram A K) : AlgebraicClosure K) ^ l * (bL : AlgebraicClosure K) := by
    rw [hτρ, hx, ← h3, hc', hbL]
    simp only [IntermediateField.coe_mul, IntermediateField.coe_pow]
  obtain ⟨q, hq⟩ : ∃ q : ML, q = τ bL / bL := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := by
    rw [hq]
    exact div_ne_zero hτ0 hbL0
  have hα : ((c : maxUnram A K) : AlgebraicClosure K) ^ l = (q : AlgebraicClosure K) := by
    rw [hq, IntermediateField.coe_div, hτb, mul_div_cancel_right₀ _ hβ0]
  have hdiv := dvd_log_valuation_of_mem_maxUnram A hML hperf (c : maxUnram A K).2 hα w
  have hτq : τ bL = q * bL := by rw [hq, div_mul_cancel₀ _ hbL0]
  rw [hτq, log_val_mul w hq0 hbL0, add_sub_cancel_right]
  exact hdiv

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_KumDesc =====
section

/-!
# S4-PD (3)(iii)(K), part D: valuations of a Kummer element are constant mod `n` on `Hgrp`-orbits

`ME ≤ ML` finite levels of `K_U` with `ME = ML ∩ E`; `Hgrp` acts on `B_ML` with invariants `B_ME`
(`Algebra.IsInvariant`, from `mem_of_Hgrp_fix`), so `dvd_sub_of_under_eq` applies:
* `orbit_dvd`: if `τ b / b` has `n`-divisible valuations for every `τ ∈ Hgrp`, then `v_w(b) ≡ v_{w'}(b) mod n`
  whenever `w, w'` lie over the same prime of `B_ME`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField IsDedekindDomain RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
  (E₀ : IntermediateField K (maxUnram A K)) (E : IntermediateField E₀ (maxUnram A K))
  {ML ME : IntermediateField K (AlgebraicClosure K)} (hLU : ML ≤ maxUnram A K) [Normal K ML] [FiniteDimensional K ML]

set_option synthInstance.maxHeartbeats 400000 in
theorem orbit_dvd [IsGalois E₀ (maxUnram A K)] (hle : ME ≤ ML)
    (hME : ∀ x : ML, (x : AlgebraicClosure K) ∈ ME ↔ ∃ e : E, ((e : maxUnram A K) : AlgebraicClosure K) = x)
    [IsDedekindDomain (integralClosure A ME)] [IsFractionRing (integralClosure A ME) ME]
    [IsDedekindDomain (integralClosure A ML)] [IsFractionRing (integralClosure A ML) ML]
    (n : ℤ) (b : ML)
    (hb : ∀ τ ∈ Hgrp A E₀ E hLU, ∀ w : HeightOneSpectrum (integralClosure A ML),
      n ∣ WithZero.log (w.valuation ML (τ b)) - WithZero.log (w.valuation ML b))
    (w w' : HeightOneSpectrum (integralClosure A ML)) (h : underI A hle w = underI A hle w') :
    n ∣ WithZero.log (w.valuation ML b) - WithZero.log (w'.valuation ML b) := by
  let H := Hgrp A E₀ E hLU
  letI : MulSemiringAction H ML := MulSemiringAction.compHom ML H.subtype
  haveI : SMulCommClass H A ML := ⟨fun g a x => map_smul ((g : ML ≃ₐ[K] ML).restrictScalars A) a x⟩
  letI : MulSemiringAction H (integralClosure A ML) := inferInstance
  letI : Algebra (integralClosure A ME) (integralClosure A ML) := (incl A K hle).toRingHom.toAlgebra
  letI : SMul (integralClosure A ME) (integralClosure A ML) := Algebra.toSMul
  haveI : SMulCommClass H (integralClosure A ME) (integralClosure A ML) := ⟨fun g e x => by
    apply Subtype.ext
    change (g : ML ≃ₐ[K] ML) (((incl A K hle e : integralClosure A ML) : ML) * (x : ML)) =
      ((incl A K hle e : integralClosure A ML) : ML) * (g : ML ≃ₐ[K] ML) (x : ML)
    rw [map_mul, Hgrp_fix A E₀ E hLU g.2 ((hME _).1 ((e : ME)).2)]⟩
  haveI : Algebra.IsInvariant (integralClosure A ME) (integralClosure A ML) H := ⟨fun x hx => by
    have hfix : ∀ τ ∈ H, τ (x : ML) = (x : ML) := fun τ hτ => congrArg Subtype.val (hx ⟨τ, hτ⟩)
    have hmem : ((x : ML) : AlgebraicClosure K) ∈ ME := (hME _).2 (mem_of_Hgrp_fix A E₀ E hLU hfix)
    have hint : IsIntegral A (⟨(x : ML), hmem⟩ : ME) := by
      have h1 : IsIntegral A (x : ML) := x.2
      exact (isIntegral_algHom_iff ((IntermediateField.inclusion hle).restrictScalars A)
        (IntermediateField.inclusion hle).injective).1 h1
    exact ⟨⟨⟨(x : ML), hmem⟩, hint⟩, Subtype.ext rfl⟩⟩
  exact dvd_sub_of_under_eq (R := integralClosure A ME) (G := H) (fun _ _ => rfl) n b
    (fun g w => hb g.1 g.2 w) w w' (congrArg HeightOneSpectrum.asIdeal h)

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_Cone_KumAll =====
section

/-!
# S4-PD (4)/(5), E1 part K: the Kummer-closure property over every `E₀' ⊇ constFieldU`

* `constLevel_le_map_of_le`: the constant levels `K(𝔽_{p^m})` lie in every `E` over `E₀' ⊇ constFieldU`;
* `kumClosure_of_picDiv_of_le`: `PicDivU A K p l` gives `KumClosure l E₀' K_U` for every intermediate field
  `E₀' ⊇ constFieldU` of `K_U / K` (e.g. the fixed field of a closed subgroup of `π₁^geo`, such as a boundary inertia
  group). The proof of `kumClosure_of_picDiv` never used finiteness of `E` over the base, only `E ⊇ constFieldU`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField IsDedekindDomain RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
  {p : ℕ} [Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **The Kummer-closure property of `K_U / E₀'` for EVERY `E₀' ⊇ E₀ = constFieldU`** (no finiteness of `E₀'`
over `E₀`), from `Pic(V̄)/l = 0`. Same proof as `kumClosure_of_picDiv`. -/
theorem kumClosure_of_picDiv_of_le (hperf : ∀ (P : Ideal A) [P.IsMaximal], PerfectField P.ResidueField)
    (e : ℕ) (l : ℕ) [NeZero l] (hN : IsUnit (l : A)) (hPic : PicDivU A K p l)
    {E₀ : IntermediateField K (maxUnram A K)} (hE₀ : constFieldU A K (p ^ e) ≤ E₀) :
    KumClosure l E₀ (maxUnram A K) := by
  intro E L _ _ hGal b hb
  haveI := hGal
  have hb' : ∀ σ : L ≃ₐ[E] L, ∃ c : L, σ (b : L) = c ^ l * (b : L) := by
    intro σ
    obtain ⟨c, hc⟩ := hb σ
    refine ⟨(c : L), ?_⟩
    have h1 := congrArg Units.val hc
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] at h1
    change σ (b : L) / (b : L) = (c : L) ^ l at h1
    rw [← h1, div_mul_cancel₀ _ b.ne_zero]
  -- the finite level `ML ∋ b`
  obtain ⟨ML, hML, hβML⟩ := exists_unramSet_of_finite A K {(((b : L) : maxUnram A K) : AlgebraicClosure K)}
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ((b : L) : maxUnram A K).2)
  haveI : FiniteDimensional K ML := hML.1
  haveI : IsGalois K ML := hML.2.1
  have hLU : ML ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hML
  obtain ⟨bL, hbL⟩ : ∃ bL : ML, (bL : AlgebraicClosure K) = (((b : L) : maxUnram A K) : AlgebraicClosure K) :=
    ⟨⟨(((b : L) : maxUnram A K) : AlgebraicClosure K), hβML (IntermediateField.subset_adjoin K _ (by simp))⟩, rfl⟩
  -- `ME = ML ∩ E`
  obtain ⟨E', hE'⟩ : ∃ E' : IntermediateField K (AlgebraicClosure K),
      E' = (E.restrictScalars K).map (maxUnram A K).val := ⟨_, rfl⟩
  obtain ⟨ME, hMEd⟩ : ∃ ME : IntermediateField K (AlgebraicClosure K), ME = ML ⊓ E' := ⟨_, rfl⟩
  have hle : ME ≤ ML := by rw [hMEd]; exact inf_le_left
  have hMEE : ME ≤ E' := by rw [hMEd]; exact inf_le_right
  have hME : ∀ x : ML, (x : AlgebraicClosure K) ∈ ME ↔
      ∃ e : E, ((e : maxUnram A K) : AlgebraicClosure K) = x := by
    intro x
    rw [hMEd, IntermediateField.mem_inf]
    constructor
    · rintro ⟨-, h⟩
      rw [hE', ← SetLike.mem_coe, IntermediateField.coe_map] at h
      obtain ⟨y, hy, hyx⟩ := h
      exact ⟨⟨y, hy⟩, hyx⟩
    · rintro ⟨e, he⟩
      refine ⟨x.2, ?_⟩
      rw [hE', ← SetLike.mem_coe, IntermediateField.coe_map]
      exact ⟨(e : maxUnram A K), e.2, he⟩
  haveI : FiniteDimensional K ME := FiniteDimensional.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective
  haveI : Algebra.IsSeparable K ME := Algebra.IsSeparable.of_algHom (F := K) (E' := ML) (IntermediateField.inclusion hle)
  haveI : IsFractionRing (integralClosure A ML) ML := integralClosure.isFractionRing_of_finite_extension (A := A) K ML
  haveI : IsDedekindDomain (integralClosure A ML) := integralClosure.isDedekindDomain (A := A) (K := K) (L := ML)
  haveI : IsFractionRing (integralClosure A ME) ME := integralClosure.isFractionRing_of_finite_extension (A := A) K ME
  haveI : IsDedekindDomain (integralClosure A ME) := integralClosure.isDedekindDomain (A := A) (K := K) (L := ME)
  have hb0 : (b : L) ≠ 0 := b.ne_zero
  -- valuations of `bL` on a fibre over `B_ME` agree mod `l`
  have horb : ∀ w w' : HeightOneSpectrum (integralClosure A ML), underI A hle w = underI A hle w' →
      (l : ℤ) ∣ WithZero.log (w.valuation ML bL) - WithZero.log (w'.valuation ML bL) := fun w w' h =>
    orbit_dvd A E₀ E hLU hle hME (l : ℤ) bL
      (fun τ hτ w => hgrp_dvd A hperf _ E L l hLU hML (b : L) hb0 hb' bL hbL hτ w) w w' h
  -- the divisor `D = v(b)` on `B_ME`
  let w₀ : HeightOneSpectrum (integralClosure A ME) → HeightOneSpectrum (integralClosure A ML) :=
    fun P => Classical.choose (exists_underI_eq A hle P)
  have hw₀ : ∀ P, underI A hle (w₀ P) = P := fun P => Classical.choose_spec (exists_underI_eq A hle P)
  let D : HeightOneSpectrum (integralClosure A ME) → ℤ := fun P => WithZero.log ((w₀ P).valuation ML bL)
  have hfin : (Function.support D).Finite := by
    refine ((finite_log_val_ne_zero (B := integralClosure A ML) bL).image (underI A hle)).subset ?_
    intro P hP
    exact ⟨w₀ P, hP, hw₀ P⟩
  obtain ⟨m, hm, a, ha0, hdivD⟩ := hPic ME inferInstance (hle.trans hLU) D hfin
  -- the level `M = ML ⊔ C_m`
  have hM : ML ⊔ constLevel K p m ∈ unramSet A K := sup_mem_unramSet A K hML (constLevel_mem_unramSet A hm)
  haveI : FiniteDimensional K ↥(ML ⊔ constLevel K p m) := hM.1
  haveI : IsGalois K ↥(ML ⊔ constLevel K p m) := hM.2.1
  have hMC : ME ⊔ constLevel K p m ≤ ML ⊔ constLevel K p m := sup_le_sup_right hle _
  have hLM : ML ≤ ML ⊔ constLevel K p m := le_sup_left
  haveI : FiniteDimensional K ↥(ME ⊔ constLevel K p m) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hMC).toLinearMap (IntermediateField.inclusion hMC).injective
  haveI : Algebra.IsSeparable K ↥(ME ⊔ constLevel K p m) :=
    Algebra.IsSeparable.of_algHom (F := K) (E' := ↥(ML ⊔ constLevel K p m)) (IntermediateField.inclusion hMC)
  haveI : IsFractionRing (integralClosure A ↥(ML ⊔ constLevel K p m)) ↥(ML ⊔ constLevel K p m) :=
    integralClosure.isFractionRing_of_finite_extension (A := A) K _
  haveI : IsDedekindDomain (integralClosure A ↥(ML ⊔ constLevel K p m)) :=
    integralClosure.isDedekindDomain (A := A) (K := K) (L := ↥(ML ⊔ constLevel K p m))
  haveI : IsFractionRing (integralClosure A ↥(ME ⊔ constLevel K p m)) ↥(ME ⊔ constLevel K p m) :=
    integralClosure.isFractionRing_of_finite_extension (A := A) K _
  haveI : IsDedekindDomain (integralClosure A ↥(ME ⊔ constLevel K p m)) :=
    integralClosure.isDedekindDomain (A := A) (K := K) (L := ↥(ME ⊔ constLevel K p m))
  have hbL0 : bL ≠ 0 := by
    intro h
    apply hb0
    have h2 : (((b : L) : maxUnram A K) : AlgebraicClosure K) = 0 := by rw [← hbL, h, ZeroMemClass.coe_zero]
    simpa using h2
  have hbM0 : IntermediateField.inclusion hLM bL ≠ 0 := (map_ne_zero _).2 hbL0
  have ha'0 : IntermediateField.inclusion hMC a ≠ 0 := (map_ne_zero _).2 ha0
  have hdiv : ∀ W : HeightOneSpectrum (integralClosure A ↥(ML ⊔ constLevel K p m)), (l : ℤ) ∣
      WithZero.log (W.valuation (↥(ML ⊔ constLevel K p m))
        (IntermediateField.inclusion hMC a * IntermediateField.inclusion hLM bL)) := by
    intro W
    rw [log_val_mul W ha'0 hbM0, ← val_underI A hMC hM hperf W a, ← val_underI A hLM hM hperf W bL]
    have hP : underI A hle (underI A hLM W) =
        underI A (le_sup_left : ME ≤ ME ⊔ constLevel K p m) (underI A hMC W) := by
      rw [underI_trans, underI_trans]
    have h1 : (l : ℤ) ∣ WithZero.log ((w₀ (underI A (le_sup_left : ME ≤ ME ⊔ constLevel K p m)
        (underI A hMC W))).valuation ML bL) +
        WithZero.log ((underI A hMC W).valuation (↥(ME ⊔ constLevel K p m)) a) := hdivD (underI A hMC W)
    have h2 := horb (underI A hLM W) _ (hP.trans (hw₀ _).symm)
    have h3 := dvd_add h1 h2
    rwa [show ∀ x y z : ℤ, x + y + (z - x) = y + z from fun x y z => by ring] at h3
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq
    (((IntermediateField.inclusion hMC a * IntermediateField.inclusion hLM bL : ↥(ML ⊔ constLevel K p m)) :
      AlgebraicClosure K)) (Nat.pos_of_ne_zero (NeZero.ne l))
  have hγU : γ ∈ maxUnram A K := root_mem_maxUnram_of_dvd A hM hN (mul_ne_zero ha'0 hbM0) hdiv hγ
  -- `a ∈ E`
  have haE' : (a : AlgebraicClosure K) ∈ E' := sup_le hMEE (by rw [hE']; exact constLevel_le_map_of_le A hm hE₀ E) a.2
  rw [← SetLike.mem_coe, hE', IntermediateField.coe_map] at haE'
  obtain ⟨y, hyE, hya⟩ := haE'
  refine ⟨⟨y, hyE⟩, ?_, ⟨γ, hγU⟩, Subtype.ext ?_⟩
  · intro h0
    apply ha0
    apply Subtype.ext
    have hy0 : y = 0 := congrArg Subtype.val h0
    rw [ZeroMemClass.coe_zero, ← hya, hy0, map_zero]
  · simp only [IntermediateField.coe_pow, IntermediateField.coe_mul, IntermediateField.algebraMap_apply]
    rw [hγ, IntermediateField.coe_mul]
    exact congrArg₂ (· * ·) hya.symm hbL

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_PerfectCx_Top =====
section

/-!
# S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact

* `cokRep f`, `cokMk f`: the representation on `coker f` for an intertwining map `f`, and `W → coker f`.
* `coinvCokEquiv`: `((W ⊗ M)_G) / im (V ⊗ M)_G ≃ (coker f ⊗ M)_G` (right exactness of `(· ⊗ M)_G`).
* `topEquiv`: for the perfect complex, `H²(K(M)) = coker d¹_K ≃ (C ⊗ M)_{Gf}` with `C := coker d¹` on `P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section RExact

variable {k G : Type} [CommRing k] [Group G] {V W M : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup M] [Module k M] {σ : Representation k G V} {ρ : Representation k G W}
  (f : IntertwiningMap σ ρ) (τ : Representation k G M)

/-- `(coker f ⊗ M)_G → (W ⊗ M)_G / im`. -/
def cokBwd : Coinvariants ((cokRep f).tprod τ) →ₗ[k]
    (Coinvariants (ρ.tprod τ) ⧸ LinearMap.range (Coinvariants.map _ _ (f.rTensor τ))) :=
  Coinvariants.lift _ (cokT f τ) (cokT_inv f τ)

/-- **Right exactness of `(· ⊗ M)_G`**: `(W ⊗ M)_G / im (V ⊗ M)_G ≃ (coker f ⊗ M)_G`. -/
def coinvCokEquiv : (Coinvariants (ρ.tprod τ) ⧸ LinearMap.range (Coinvariants.map _ _ (f.rTensor τ))) ≃ₗ[k]
    Coinvariants ((cokRep f).tprod τ) :=
  LinearEquiv.ofLinearMap (cokFwd f τ) (cokBwd f τ)
    (Coinvariants.hom_ext (TensorProduct.ext' fun x m => by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl))
    (Submodule.linearMap_qext _ (Coinvariants.hom_ext (TensorProduct.ext' fun w m => rfl)))

theorem coinvCokEquiv_mk (w : W) (m : M) :
    coinvCokEquiv f τ (Submodule.Quotient.mk (Coinvariants.mk _ (w ⊗ₜ m))) =
      Coinvariants.mk _ (Submodule.Quotient.mk w ⊗ₜ m) := rfl

end RExact

section Top

end Top

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SEq =====
section

/-!
# S4-PD E4S, part 3: the top term of the cone is `A_Γ`

From `ResHyp` (E4SRes): `R̄ : C = coker d¹ → A` is injective, `Ψ : A_Γ → C`, `[w] ↦ [ε_{s0} · w]` at `s0`, satisfies
`R̄ (Ψ [w]) = N_P · w`, and is a `Gf`-equivariant bijection.
* `cokResEquiv H hπ : C ≃ₗ[Λ] A_Γ`, `cokResEquiv_equiv`: it intertwines `cokRep (d1I ..)` and `rRepΓ π Γ`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G))

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

omit [Fintype Gf] in
theorem psiL_apply (w : MonoidAlgebra Λ Gf) :
    H.psiL hπ w = Submodule.Quotient.mk (Pi.single (M := fun s => Z1 (regRep Λ π) (Γ ⊓ I s)) H.s0 (H.epsL w)) :=
  rfl

theorem resQ_psiL (w : MonoidAlgebra Λ Gf) : H.resQ hπ (H.psiL hπ w) = nrmS Λ (Γ.map π) * w := by
  rw [psiL_apply, resQ_mk, resL_apply, Finset.sum_eq_single H.s0]
  · rw [Pi.single_eq_same, epsL_apply, (H.Lex' H.s0).choose_spec, ← mul_assoc, H.hNs]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, Submodule.coe_zero, Pi.zero_apply, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ResHyp

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwBdry =====
section

/-!
# S4-PD (4), arithmetic twist part 1: the boundary hypotheses `hD`, `ht` of `h2Equiv_frob`

* `map_inf_conj_iff` (pure group theory): conjugate inertia groups have conjugate images `(Γ ⊓ I)`.
* `inert_conj_iff` (chart-generic): `P' = g⁻¹ • P` gives `x ∈ I(P') ↔ g x g⁻¹ ∈ I(P)`.
* `tt_injective`, `tt_bijective`: a boundary permutation `t` with `ψ⁻¹ • P s = h_s • P (t s)` (`h_s ∈ Γ`, `Γ` normal,
  points disjoint modulo `Γ`) is bijective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

open CurveCoh
open scoped Pointwise

section Gen

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

theorem tt_bijective {S : Type} [Finite S] (P : S → Ideal (proChart A K R0)) (Γ : Subgroup (Pi1 A K))
    [Γ.Normal] (hdis : ∀ s s', ∀ g ∈ Γ, P s' = g • P s → s = s') (ψ : Pi1 A K) (t : S → S) (h : S → Γ)
    (hspec : ∀ s, ψ⁻¹ • P s = ((h s : Γ) : Pi1 A K) • P (t s)) : Function.Bijective t :=
  Finite.injective_iff_bijective.1 (tt_injective P Γ hdis ψ t h hspec)

end Gen

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelVa =====
section

/-!
# S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit

* `h0Eval_mk₀`, `h0Eval_Hmap_mk₀`, `vS_isUnit`, `h0Push_mk₀`, `bdδ_toQ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

theorem h0Eval_mk₀ {F : EtSh Λ X} (ψ : unitSh Λ X ⟶ F) (x : X) :
    h0Eval Λ F x (Ext.mk₀ ψ) = (((geomPtAt x).stalkF Λ).map ψ).hom (oneStalk Λ x) := by
  rw [h0Eval_apply, ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]

theorem h0Eval_Hmap_mk₀ {F F' : EtSh Λ X} (ψ : unitSh Λ X ⟶ F) (φ : F ⟶ F') (x : X) :
    h0Eval Λ F' x (Hmap Λ φ 0 (Ext.mk₀ ψ)) =
      (((geomPtAt x).stalkF Λ).map φ).hom ((((geomPtAt x).stalkF Λ).map ψ).hom (oneStalk Λ x)) := by
  rw [Hmap_apply, Ext.mk₀_comp_mk₀, h0Eval_mk₀, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

omit [IsAlgClosed k] in
/-- `v` is a unit. -/
theorem vS_isUnit : IsUnit (vS Λ j) := by
  obtain ⟨r, hr⟩ := FixLift.unitSh_stalk_span (genPt A)
    ((((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).hom).hom
      ((resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A)))))
  have h := psi_inv_one (Λ := Λ) j
  rw [vS_spec, LinearMap.map_smul, hr, smul_smul] at h
  have h2 := congrArg (unitCoord Λ (genPt A)) h
  rw [LinearMap.map_smul, unitCoord_oneStalk, smul_eq_mul, mul_one] at h2
  exact IsUnit.of_mul_eq_one _ h2

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtPi1Geo_ChA =====
section

/-!
# S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap

`Lx K = K[X][1/X]`. The chart `chartA1'` (coordinate `X = X₀/X₁`, the chart at `∞`) restricted to the overlap is
`Spec` of `algebraMap K[X] → K[X][1/X]`; the chart `chartA1` (coordinate `T = X₁/X₀`) restricted to the overlap is
`Spec` of **`betaA1 : T ↦ 1/X`**. **`chart_square`**: these two maps `Spec K[X][1/X] ⟶ P¹` agree (both are
`Spec (gammaA1) ≫ awayι (X₀X₁)`, Mathlib's `Proj.SpecMap_awayMap_awayι`).
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtCompact

attribute [local instance] MvPolynomial.gradedAlgebra

section ChA

variable (K : Type) [Field K]

/-- **The chart transition on the overlap**: `Spec(K[X] → K[X][1/X]) ≫ chartA1' = Spec(betaA1) ≫ chartA1`. -/
theorem chart_square :
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) ≫ chartA1' K =
      Spec.map (CommRingCat.ofHom (betaA1 K)) ≫ chartA1 K := by
  have h1 : CommRingCat.ofHom (awayDehom' (K := K)) ≫ CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K)) =
      CommRingCat.ofHom (awayMap _ (P1.X_mem K 0) (mul_comm (X 0) (X 1) : x01 K = X 1 * X 0)) ≫
        CommRingCat.ofHom (gammaA1 K) :=
    CommRingCat.hom_ext (RingHom.ext fun z => alpha_awayDehom' K z)
  have h2 : CommRingCat.ofHom (awayDehom (K := K)) ≫ CommRingCat.ofHom (betaA1 K) =
      CommRingCat.ofHom (awayMap _ (P1.X_mem K 1) (rfl : x01 K = X 0 * X 1)) ≫
        CommRingCat.ofHom (gammaA1 K) :=
    CommRingCat.hom_ext (RingHom.ext fun z => beta_awayDehom K z)
  rw [chartA1', chartA1, P1.chart0, ← Category.assoc, ← Spec.map_comp, h1, ← Category.assoc, ← Spec.map_comp,
    h2, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι,
    Proj.SpecMap_awayMap_awayι]

end ChA

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_ChB =====
section

/-!
# S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point

* `p1Chart_infPt`: the chart at `∞` is `chartA1'`; **`X_mem_p1Pt_infPt`**: `X ∈ p1Pt ∞` (else `p1Pt ∞` lies in
  `D(X) = range Spec(K[X] → K[X][1/X])`, and `chart_square` puts `∞` in the range of `chartA1`).
* `resA R x a`: the residue of `a : R` at a point `x` of `Spec R`; `resA_congr` (moving the point).
* **`trSep_resA`**: if `ψ : W ⟶ U'` hits `η` at `w`, a relation `a · b = b'` between residues read in `κ(w)` through
  `ψ ≫ j'` and `ψ ≫ i` holds for `trSep` (`subst`, `residueFieldMap_comp`, `sepO_algebraMap`).
* `sepE_symm_algebraMap`: `sepE⁻¹ (algebraMap A Ω a) = algebraMap (resA A η a)` at the generic point.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GenPt

section ChB

variable (K : Type) [Field K]

/-- **`X` vanishes at the point of the chart at `∞` over `∞`.** -/
theorem X_mem_p1Pt_infPt : (Polynomial.X : Polynomial K) ∈ (p1Pt K (P1.infPt K)).asIdeal := by
  by_contra h
  obtain ⟨u, hu⟩ : p1Pt K (P1.infPt K) ∈
      Set.range (PrimeSpectrum.comap (algebraMap (Polynomial K) (Lx K))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Lx K) (Polynomial.X : Polynomial K)]
    exact h
  have h1 := p1Chart_p1Pt K (P1.infPt K)
  rw [p1Chart_infPt] at h1
  have h2 : (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) ≫ chartA1' K) u =
      (Spec.map (CommRingCat.ofHom (betaA1 K)) ≫ chartA1 K) u := by rw [chart_square]
  have h3 : chartA1' K (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) u) =
      chartA1 K (Spec.map (CommRingCat.ofHom (betaA1 K)) u) := h2
  exact P1.infPt_not_mem_range K (Scheme.Hom.mem_opensRange.2
    ⟨Spec.map (CommRingCat.ofHom (betaA1 K)) u, h3.symm.trans ((congrArg (fun x => chartA1' K x) hu).trans h1)⟩)

end ChB

section Res

end Res

section TS

end TS

section SpE

end SpE

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_ChC =====
section

/-!
# S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`

`psiInf K : Spec K[X][1/X] ⟶ pullback (p1Chart ∞) chartA1` (from `chart_square`) hits `genEta` at the generic
point (`psiInf_w`); reading residues there (`psi_res_fst`, `psi_res_snd`) and `trSep_resA` give
**`iotaP1_inf_mul`**: `α(a) β(b) = β(b')` in `K[X][1/X]` ⇒ `ι(a) · b = b'` in `κ(η_{K[T]})`; hence
**`iotaP1_inf_X`** (`ι(X) · T = 1`), **`iotaP1_inf_C`** (`ι(c) = c`) and their `fracIso` forms
**`fracIso_symm_iotaP1_X`** (`ι(X) = 1/T` in `FK`) and **`fracIso_symm_iotaP1_C`**.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr

section ChC

variable (K : Type) [Field K]

theorem chart_w : Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) ≫ p1Chart K (P1.infPt K) =
    Spec.map (CommRingCat.ofHom (betaA1 K)) ≫ chartA1 K := by
  rw [p1Chart_infPt]
  exact chart_square K

/-- The overlap `Spec K[X][1/X]` in the pullback of the chart at `∞` and `chartA1`. -/
def psiInf : Spec (CommRingCat.of (Lx K)) ⟶ pullback (p1Chart K (P1.infPt K)) (chartA1 K) :=
  pullback.lift _ _ (chart_w K)

theorem psiInf_fst : psiInf K ≫ pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K) =
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) :=
  pullback.lift_fst _ _ _

theorem psiInf_snd : psiInf K ≫ pullback.snd (p1Chart K (P1.infPt K)) (chartA1 K) =
    Spec.map (CommRingCat.ofHom (betaA1 K)) :=
  pullback.lift_snd _ _ _

theorem psiInf_w {η : _}
    (hη : pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K) η = GenBr.genPt (Polynomial K)) :
    psiInf K (GenBr.genPt (Lx K)) = η :=
  (pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K)).isOpenEmbedding.injective (by
    rw [hη]
    show (psiInf K ≫ pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K)) (GenBr.genPt (Lx K)) = _
    rw [psiInf_fst]
    exact specMap_genPt K)

theorem psi_res_fst (a : Polynomial K) :
    ((psiInf K ≫ pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K)).residueFieldMap (GenBr.genPt (Lx K))).hom
      (resA (Polynomial K) ((psiInf K ≫ pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K))
        (GenBr.genPt (Lx K))) a) = resA (Lx K) (GenBr.genPt (Lx K)) (algebraMap _ _ a) := by
  rw [Scheme.Hom.residueFieldMap_congr (psiInf_fst K), CommRingCat.hom_comp, RingHom.comp_apply, resA_congr]
  exact resA_specMap _ _ _

theorem psi_res_snd (b : Polynomial K) :
    ((psiInf K ≫ pullback.snd (p1Chart K (P1.infPt K)) (chartA1 K)).residueFieldMap (GenBr.genPt (Lx K))).hom
      (resA (Polynomial K) ((psiInf K ≫ pullback.snd (p1Chart K (P1.infPt K)) (chartA1 K))
        (GenBr.genPt (Lx K))) b) = resA (Lx K) (GenBr.genPt (Lx K)) (betaA1 K b) := by
  rw [Scheme.Hom.residueFieldMap_congr (psiInf_snd K), CommRingCat.hom_comp, RingHom.comp_apply, resA_congr]
  exact resA_specMap _ _ _

end ChC

end RamanujanPetersson.EtPi1Geo

end


end


