-- Prove2me | Definitions.hex_e5.hex_6c.Def_RPLib_FX_EtArithB1_011
-- name    : RPLib_FX_EtArithB1_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:58:18.495052+00:00
-- url     : https://prove2.me/theorems/e56cbd75-cc8c-57a1-ae04-5b13487ccb23
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 011
-- statement:
--   File 011 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtArith_B1_Sig`: S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)
--   * `S4.Def_RP_EtArith_B1_SigInst`: S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)
--   * `S4.Def_RP_EtArith_B1_CurvA`: S4-EtArith-B1 (8) Curve, step C1: the twisted specialization for an explicit `g`
--   * `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_4b.hex_94.Def_RPLib_FX_EtArithB1_010

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 011

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtArith_B1_Sig`: S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)
* `S4.Def_RP_EtArith_B1_SigInst`: S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)
* `S4.Def_RP_EtArith_B1_CurvA`: S4-EtArith-B1 (8) Curve, step C1: the twisted specialization for an explicit `g`
* `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPi1Geo_DescM =====
section

/-!
# S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension

`F = Frac A'` of characteristic `p`, `FK ⊇ F` generated by constants, `FK` acting on `F̄ = AlgebraicClosure F`.
**`mem_maxUnram_of_unrIn_const`**: every finite Galois `L/FK` inside `F̄`, unramified over `A'`, lies in
`maxUnram A' F`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Descent

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra FK (AlgebraicClosure F)] [IsScalarTower F FK (AlgebraicClosure F)]

set_option maxHeartbeats 1000000 in
/-- **Descent**: a finite Galois extension of `FK` unramified over `A'` lies in `maxUnram A' F`. -/
theorem mem_maxUnram_of_unrIn_const (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (L : IntermediateField FK (AlgebraicClosure F)) (hL : UnrIn A' FK (AlgebraicClosure F) L)
    {z : AlgebraicClosure F} (hz : z ∈ L) : z ∈ maxUnram A' F := by
  classical
  have hcF : CharP FK p := charP_of_injective_algebraMap (algebraMap F FK).injective p
  have hcW : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap (algebraMap F _).injective p
  obtain ⟨hfd, hgal, hunr⟩ := hL
  obtain ⟨α, rfl⟩ := exists_eq_adjoin_simple L
  have hαi : IsIntegral FK α :=
    (isIntegral_iff (S := FK⟮α⟯) (x := AdjoinSimple.gen FK α)).1 (Algebra.IsIntegral.isIntegral _)
  -- roots of the minimal polynomial lie in `FK⟮α⟯`
  have hroots : ∀ β, β ∈ (minpoly FK α).aroots (AlgebraicClosure F) → β ∈ FK⟮α⟯ := fun β hβ => by
    let τ0 := (algHomAdjoinIntegralEquiv FK hαi).symm ⟨β, hβ⟩
    have h1 : τ0 (AdjoinSimple.gen FK α) = β := algHomAdjoinIntegralEquiv_symm_apply_gen FK hαi _
    have h2 : τ0.fieldRange = FK⟮α⟯ := AlgHom.fieldRange_of_normal τ0
    have h3 : β ∈ τ0.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, h1⟩
    rwa [h2] at h3
  have hrep : ∀ y, y ∈ FK⟮α⟯ → ∃ h : FK[X], aeval α h = y := fun y hy => exists_aeval_eq hαi hy
  choose! hpol hhpol using hrep
  set R0 := ((minpoly FK α).aroots (AlgebraicClosure F)).toFinset with hR0
  set T : Finset FK := (minpoly FK α).coeffs ∪ (hpol z).coeffs ∪ R0.biUnion (fun β => (hpol β).coeffs) with hT
  obtain ⟨ζ, hζ, hTζ⟩ := exists_const_of_finset p hgen T
  set E : IntermediateField F (AlgebraicClosure F) := F⟮algebraMap FK (AlgebraicClosure F) ζ⟯ with hE
  obtain ⟨n, hn, hpow⟩ := hζ.map (algebraMap FK (AlgebraicClosure F))
  have hEc : ∀ c ∈ T, algebraMap FK (AlgebraicClosure F) c ∈ E := fun c hc => algebraMap_mem_adjoin (hTζ c hc)
  have hEmax : E ≤ maxUnram A' F := adjoin_simple_le_iff.2
    (Kummer.mem_maxUnram_of_isConst A' (K := F) (p := p) one_pos (by rw [pow_one]; exact ⟨n, hn, hpow⟩))
  have hEfd : FiniteDimensional F E := adjoin.finiteDimensional (isIntegral_of_pow_eq_self p hn hpow)
  have hEFK : ∀ e ∈ E, ∃ c : FK, algebraMap FK (AlgebraicClosure F) c = e := fun e he => by
    have hle : E ≤ (⊥ : IntermediateField FK (AlgebraicClosure F)).restrictScalars F :=
      adjoin_simple_le_iff.2 (mem_bot.2 ⟨ζ, rfl⟩)
    exact mem_bot.1 (hle he)
  have hEL : E ≤ (FK⟮α⟯).restrictScalars F := fun e he => by
    obtain ⟨c, rfl⟩ := hEFK e he
    exact (FK⟮α⟯).algebraMap_mem c
  -- the minimal polynomial over `E`
  obtain ⟨μ', hμ'⟩ := exists_map_eq E (minpoly FK α) fun c hc => hEc c (by simp [hT, hc])
  have haev : ∀ (h : FK[X]) (h' : Polynomial E), h'.map (algebraMap E (AlgebraicClosure F)) =
      h.map (algebraMap FK (AlgebraicClosure F)) → ∀ y : AlgebraicClosure F, aeval y h' = aeval y h :=
      fun h h' hh y => by
    rw [aeval_def, eval₂_eq_eval_map, hh, ← eval₂_eq_eval_map, ← aeval_def]
  have hμ'α : aeval α μ' = 0 := by rw [haev _ μ' hμ' α, minpoly.aeval]
  have hμ'0 : μ' ≠ 0 := fun h => by
    have h1 := hμ'
    rw [h, Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero] at h1
    exact minpoly.ne_zero hαi h1
  have hαE : IsIntegral E α := (show IsAlgebraic E α from ⟨μ', hμ'0, hμ'α⟩).isIntegral
  have hmemE : ∀ y, y ∈ FK⟮α⟯ → (∀ c ∈ (hpol y).coeffs, c ∈ T) → y ∈ E⟮α⟯ := fun y hy hc => by
    rw [← hhpol y hy]
    exact aeval_mem_of_coeffs (E⟮α⟯) (mem_adjoin_simple_self E α) _ fun c hc' =>
      (E⟮α⟯).algebraMap_mem ⟨_, hEc c (hc c hc')⟩
  have hzE : z ∈ E⟮α⟯ := hmemE z hz fun c hc => by simp [hT, hc]
  have hrootE : ∀ β ∈ R0, β ∈ E⟮α⟯ := fun β hβ =>
    hmemE β (hroots β (Multiset.mem_toFinset.1 hβ)) fun c hc => by
      simp only [hT, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨β, hβ, hc⟩
  -- `E⟮α⟯ / E` is Galois
  have hsepμ : (minpoly FK α).Separable := by
    rw [← minpoly_gen]; exact IsGalois.separable FK _
  have hsep : μ'.Separable := by
    rw [← separable_map (algebraMap E (AlgebraicClosure F)), hμ', separable_map]; exact hsepμ
  have hroot' : μ'.rootSet (AlgebraicClosure F) ⊆ E⟮α⟯ := fun β hβ => by
    obtain ⟨-, hβ0⟩ := (mem_rootSet.1 hβ)
    rw [haev _ μ' hμ' β] at hβ0
    exact hrootE β (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨minpoly.ne_zero hαi, hβ0⟩))
  have hadj : adjoin E (μ'.rootSet (AlgebraicClosure F)) = E⟮α⟯ :=
    le_antisymm (adjoin_le_iff.2 hroot') (adjoin_simple_le_iff.2 (subset_adjoin _ _ (mem_rootSet.2 ⟨hμ'0, hμ'α⟩)))
  have hspl : (μ'.map (algebraMap E (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have := adjoin_rootSet_isSplittingField hspl
  have hg0 : IsGalois E (adjoin E (μ'.rootSet (AlgebraicClosure F))) := IsGalois.of_separable_splitting_field hsep
  have hg : IsGalois E (E⟮α⟯) := hadj ▸ hg0
  refine le_maxUnram_of_unrIn A' F E hEmax (E⟮α⟯) ⟨adjoin.finiteDimensional hαE, hg, ?_⟩ z hzE
  -- unramified: an inertia element `σ` extends to an inertial `τ ∈ Gal(FK⟮α⟯/FK)`
  have hL'L : ∀ y ∈ E⟮α⟯, y ∈ FK⟮α⟯ := by
    have h1 : E⟮α⟯ ≤ extendScalars hEL :=
      adjoin_simple_le_iff.2 ((mem_extendScalars hEL).2 (mem_adjoin_simple_self FK α))
    exact fun y hy => (mem_extendScalars hEL).1 (h1 hy)
  intro Q' hQ'
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  let B := integralClosure A' (FK⟮α⟯)
  let B' := integralClosure A' (E⟮α⟯)
  let ι' : B' →+* B :=
    { toFun := fun b => ⟨⟨((b : E⟮α⟯) : AlgebraicClosure F), hL'L _ (b : E⟮α⟯).2⟩,
        (isIntegral_coe_iff (FK⟮α⟯) _).2 ((isIntegral_coe_iff (E⟮α⟯) _).1 b.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι'inj : Function.Injective ι' := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun b : B => ((b : FK⟮α⟯) : AlgebraicClosure F)) h))
  letI : Algebra B' B := ι'.toAlgebra
  haveI : Algebra.IsIntegral B' B :=
    ⟨fun x => isIntegral_of_algebraMap_comp (R := A') (S := B') (T := B) (fun _ => rfl) (integralClosure.isIntegral x)⟩
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q' (⊥ : Ideal B) (by
    rw [Ideal.comap_bot_of_injective (algebraMap B' B) hι'inj]; exact bot_le)
  -- `β = σ α` and the extension `τ`
  set g' := AdjoinSimple.gen E α
  set β : AlgebraicClosure F := ((σ g' : E⟮α⟯) : AlgebraicClosure F) with hβdef
  have hβ : aeval β (minpoly FK α) = 0 := by
    have h0 : aeval g' μ' = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      show (E⟮α⟯).val (aeval g' μ') = 0
      rw [← aeval_algHom_apply]
      exact hμ'α
    have h1 : aeval (σ g') μ' = 0 := by
      rw [show σ g' = σ.toAlgHom g' from rfl, aeval_algHom_apply, h0, map_zero]
    have h2 : aeval β μ' = 0 := by
      rw [hβdef, show ((σ g' : E⟮α⟯) : AlgebraicClosure F) = (E⟮α⟯).val (σ g') from rfl, aeval_algHom_apply, h1,
        map_zero]
    rwa [haev _ μ' hμ' β] at h2
  have hβm : β ∈ (minpoly FK α).aroots (AlgebraicClosure F) := mem_aroots.2 ⟨minpoly.ne_zero hαi, hβ⟩
  let τ0 : FK⟮α⟯ →ₐ[FK] AlgebraicClosure F := (algHomAdjoinIntegralEquiv FK hαi).symm ⟨β, hβm⟩
  have hτ0g : τ0 (AdjoinSimple.gen FK α) = β := algHomAdjoinIntegralEquiv_symm_apply_gen FK hαi _
  let τ : FK⟮α⟯ ≃ₐ[FK] FK⟮α⟯ := τ0.restrictNormal' (FK⟮α⟯)
  have hτ : ∀ y, ((τ y : FK⟮α⟯) : AlgebraicClosure F) = τ0 y := fun y =>
    AlgHom.restrictNormal_commutes τ0 (FK⟮α⟯) y
  -- `τ0` and `σ` agree on `E⟮α⟯`
  let incl : E⟮α⟯ →+* FK⟮α⟯ := ((E⟮α⟯).val : E⟮α⟯ →+* AlgebraicClosure F).codRestrict (FK⟮α⟯)
    fun y => hL'L _ y.2
  have hEfix : ∀ e : E, τ0 (incl (algebraMap E (E⟮α⟯) e)) = algebraMap E (AlgebraicClosure F) e := fun e => by
    obtain ⟨c, hc⟩ := hEFK e e.2
    have h1 : incl (algebraMap E (E⟮α⟯) e) = algebraMap FK (FK⟮α⟯) c := Subtype.ext hc.symm
    rw [h1, AlgHom.commutes]
    exact hc
  let φ2 : E⟮α⟯ →ₐ[E] AlgebraicClosure F :=
    { (τ0 : FK⟮α⟯ →+* AlgebraicClosure F).comp incl with commutes' := hEfix }
  have hφ : (E⟮α⟯).val.comp (σ : E⟮α⟯ →ₐ[E] E⟮α⟯) = φ2 := by
    refine (adjoin.powerBasis hαE).algHom_ext ?_
    rw [adjoin.powerBasis_gen]
    show ((σ g' : E⟮α⟯) : AlgebraicClosure F) = τ0 (incl g')
    rw [show incl g' = AdjoinSimple.gen FK α from Subtype.ext rfl, hτ0g]
  have hagree : ∀ y : E⟮α⟯, τ0 (incl y) = ((σ y : E⟮α⟯) : AlgebraicClosure F) := fun y =>
    (DFunLike.congr_fun hφ y).symm
  -- `τ` is inertial at `Q`
  have hτQ : τ ∈ Q.inertia (FK⟮α⟯ ≃ₐ[FK] FK⟮α⟯) := by
    refine AddSubgroup.mem_inertia.2 fun x => ?_
    have hyL : ((x : FK⟮α⟯) : AlgebraicClosure F) ∈ FK⟮α⟯ := (x : FK⟮α⟯).2
    set y := ((x : FK⟮α⟯) : AlgebraicClosure F) with hydef
    have hy := hhpol y hyL
    obtain ⟨ζx, hζx, hTx⟩ := exists_const_of_finset p hgen (hpol y).coeffs
    obtain ⟨m, hm, hpowx⟩ := hζx.map (algebraMap FK (AlgebraicClosure F))
    have hyM : y ∈ adjoin (E⟮α⟯) {algebraMap FK (AlgebraicClosure F) ζx} := by
      set M := adjoin (E⟮α⟯) {algebraMap FK (AlgebraicClosure F) ζx}
      have hFM : ∀ f : F, algebraMap F (AlgebraicClosure F) f ∈ M := fun f =>
        M.algebraMap_mem (⟨algebraMap F (AlgebraicClosure F) f, (E⟮α⟯).algebraMap_mem (algebraMap F E f)⟩ : E⟮α⟯)
      have hζM : algebraMap FK (AlgebraicClosure F) ζx ∈ M := mem_adjoin_simple_self _ _
      have hζi : IsIntegral F ζx := isIntegral_of_pow_eq_self p (R := F) hm
        ((algebraMap FK (AlgebraicClosure F)).injective (by rw [map_pow]; exact hpowx))
      rw [← hy]
      refine aeval_mem_of_coeffs M ((adjoin (E⟮α⟯) _).algebraMap_mem g') _ fun c hc => ?_
      obtain ⟨r, hr⟩ := exists_aeval_eq hζi (hTx c hc)
      rw [← hr, ← IsScalarTower.toAlgHom_apply F FK (AlgebraicClosure F), ← aeval_algHom_apply,
        IsScalarTower.toAlgHom_apply]
      exact aeval_mem_of_coeffs M hζM r fun f _ => hFM f
    haveI : FiniteDimensional E (E⟮α⟯) := adjoin.finiteDimensional hαE
    haveI : FiniteDimensional F (E⟮α⟯) := Module.Finite.trans E (E⟮α⟯)
    haveI : IsScalarTower A' F (E⟮α⟯) := IsScalarTower.of_algebraMap_eq fun a =>
      Subtype.ext (IsScalarTower.algebraMap_apply A' F (AlgebraicClosure F) a)
    haveI : IsIntegrallyClosed B' := integralClosure.isIntegrallyClosedOfFiniteExtension F
    haveI : IsFractionRing B' (E⟮α⟯) := integralClosure.isFractionRing_of_finite_extension F _
    haveI : CharP (E⟮α⟯) p := charP_of_injective_algebraMap (algebraMap F (E⟮α⟯)).injective p
    have hyi : IsIntegral B' y := isIntegral_of_algebraMap_comp (R := A') (S := B') (T := AlgebraicClosure F)
      (fun a => (IsScalarTower.algebraMap_apply A' (E⟮α⟯) (AlgebraicClosure F) a).symm)
      ((isIntegral_coe_iff (FK⟮α⟯) _).1 x.2)
    have hyB' := mem_adjoin_of_pow_eq_self p (L' := E⟮α⟯) (R := B') hm hpowx hyM hyi
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hyB'
    obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 hyB'
    let ζB : B := ⟨⟨algebraMap FK (AlgebraicClosure F) ζx, (FK⟮α⟯).algebraMap_mem ζx⟩,
      (isIntegral_coe_iff (FK⟮α⟯) _).2 (isIntegral_of_pow_eq_self p hm hpowx)⟩
    let cB : B →+* AlgebraicClosure F := ((FK⟮α⟯).val : FK⟮α⟯ →+* AlgebraicClosure F).comp
      (B.val : B →+* FK⟮α⟯)
    have hx : x = (f.map ι').eval ζB := by
      apply Subtype.ext; apply Subtype.ext
      show y = cB ((f.map ι').eval ζB)
      rw [eval_map, hom_eval₂, ← hf, aeval_def]
      rfl
    rw [hx]
    refine sub_mem_of_eval_map ι' (MulSemiringAction.toRingHom _ B τ) (MulSemiringAction.toRingHom _ B' σ)
      (fun b => ?_) Q (fun b => ?_) f ζB ?_
    · apply Subtype.ext; apply Subtype.ext
      show ((τ (incl (b : E⟮α⟯)) : FK⟮α⟯) : AlgebraicClosure F) = ((σ (b : E⟮α⟯) : E⟮α⟯) : AlgebraicClosure F)
      rw [hτ, hagree]
    · have h1 : σ • b - b ∈ Q' := AddSubgroup.mem_inertia.1 hσ b
      rw [← hQc] at h1
      exact h1
    · apply Subtype.ext; apply Subtype.ext
      show ((τ (algebraMap FK (FK⟮α⟯) ζx) : FK⟮α⟯) : AlgebraicClosure F) = algebraMap FK (AlgebraicClosure F) ζx
      rw [hτ, AlgHom.commutes]
  have hτ1 : τ = 1 := by
    rw [hunr Q hQ] at hτQ
    exact Subgroup.mem_bot.1 hτQ
  have hβα : β = α := by
    rw [← hτ0g, ← hτ (AdjoinSimple.gen FK α), hτ1]
    rfl
  have hσg : σ g' = g' := Subtype.ext hβα
  apply AlgEquiv.coe_toAlgHom_injective
  refine (adjoin.powerBasis hαE).algHom_ext ?_
  rw [adjoin.powerBasis_gen]
  exact hσg

end Descent

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

/-- **Descent**: `ι⁻¹` maps `maxUnram AK FK` into `maxUnram A' F`. -/
theorem iotaK_symm_mem (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) {y : AlgebraicClosure FK}
    (hy : y ∈ maxUnram AK FK) : (iotaK F FK).symm y ∈ maxUnram A' F := by
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  rw [maxUnram_eq_tower A' AK FK] at hy
  obtain ⟨L, hL, hyL⟩ := (mem_maxUnram_iff_of_equiv A' FK
    (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).symm y).1 hy
  exact mem_maxUnram_of_unrIn_const p A' F FK hgen L hL hyL

/-- `ι = iotaK` restricted: `maxUnram A' F → maxUnram AK FK` is bijective. -/
theorem jK_surjective (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) :
    Function.Surjective (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom) := fun y =>
  ⟨⟨(iotaK F FK).symm y, iotaK_symm_mem p A' F FK AK hgen y.2⟩, Subtype.ext ((iotaK F FK).apply_symm_apply _)⟩

/-- `jι` as an isomorphism `maxUnram A' F ≃ₐ[F] maxUnram AK FK`. -/
def jEquiv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) : maxUnram A' F ≃ₐ[F] maxUnram AK FK :=
  AlgEquiv.ofBijective (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom)
    ⟨EtPi1.jι_injective _, jK_surjective p A' F FK AK hgen⟩

/-- **The field identification** `ι : maxUnram AK FK ≃ₐ[F] maxUnram A' F`. -/
def iota (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) : maxUnram AK FK ≃ₐ[F] maxUnram A' F :=
  (jEquiv p A' F FK AK hgen).symm

theorem jEquiv_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (x : maxUnram A' F) :
    jEquiv p A' F FK AK hgen x = EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x := rfl

theorem coe_iota_symm (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (x : maxUnram A' F) :
    (((iota p A' F FK AK hgen).symm x : maxUnram AK FK) : AlgebraicClosure FK) = iotaK F FK x := rfl

theorem coe_iota (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (y : maxUnram AK FK) :
    ((iota p A' F FK AK hgen y : maxUnram A' F) : AlgebraicClosure F) = (iotaK F FK).symm y := by
  rw [AlgEquiv.eq_symm_apply, ← coe_iota_symm p A' F FK AK hgen, AlgEquiv.symm_apply_apply]

/-- `ι` is `phiFK` on `FK` (it fixes `F`, sends the constants of `FK` to constants of `F̄`). -/
theorem iota_algebraMap (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (c : FK) :
    ((iota p A' F FK AK hgen (algebraMap FK (maxUnram AK FK) c) : maxUnram A' F) : AlgebraicClosure F) =
      phiFK F FK c := by
  rw [coe_iota p A' F FK AK hgen, AlgEquiv.symm_apply_eq]
  exact (iotaK_phiFK F FK c).symm

variable (q : ℕ)

theorem cmpHom_injective (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Function.Injective (cmpHom p A' F FK AK q hq hcl) := fun σ τ h => by
  have h' := congrArg Subtype.val h
  refine AlgEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := jK_surjective p A' F FK AK hgen y
  rw [← EtPi1.pi1Fun_apply, ← EtPi1.pi1Fun_apply]
  exact congrArg _ (DFunLike.congr_fun h' x)

/-- Conjugation `jι ∘ τ ∘ jι⁻¹` of `τ ∈ π₁(A')`. -/
def conjAlg (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (τ : Pi1 A' F) :
    maxUnram AK FK ≃ₐ[F] maxUnram AK FK :=
  ((jEquiv p A' F FK AK hgen).symm.trans τ).trans (jEquiv p A' F FK AK hgen)

theorem conjAlg_fix (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (τ : pi1geo A' F q)
    (hq : ∃ e, 0 < e ∧ q = p ^ e) (c : FK) :
    conjAlg p A' F FK AK hgen τ (algebraMap FK (maxUnram AK FK) c) = algebraMap FK (maxUnram AK FK) c := by
  obtain ⟨e, he, hqe⟩ := hq
  have key : (conjAlg p A' F FK AK hgen τ).toAlgHom.comp (IsScalarTower.toAlgHom F FK (maxUnram AK FK)) =
      IsScalarTower.toAlgHom F FK (maxUnram AK FK) := by
    refine algHom_ext_const p F FK hgen fun x hx => ?_
    have hc : IsConst p ((jEquiv p A' F FK AK hgen).symm (algebraMap FK (maxUnram AK FK) x)) :=
      ((show IsConst p x from hx).map (algebraMap FK (maxUnram AK FK))).map (jEquiv p A' F FK AK hgen).symm
    have hc' : IsConst q ((jEquiv p A' F FK AK hgen).symm (algebraMap FK (maxUnram AK FK) x)) := by
      rw [hqe]; exact isConst_pow_of e hc
    have hτ := (mem_pi1geo A' F q τ).1 τ.2 _ hc'
    show (jEquiv p A' F FK AK hgen) ((τ : Pi1 A' F) ((jEquiv p A' F FK AK hgen).symm
      (algebraMap FK (maxUnram AK FK) x))) = algebraMap FK (maxUnram AK FK) x
    rw [hτ, AlgEquiv.apply_symm_apply]
  exact DFunLike.congr_fun key c

/-- The preimage of `τ ∈ π₁^geo(A')`: `jι τ jι⁻¹`, `FK`-linear. -/
def conjPi1 (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (τ : pi1geo A' F q) : Pi1 AK FK :=
  AlgEquiv.ofRingEquiv (f := (conjAlg p A' F FK AK hgen τ).toRingEquiv) (conjAlg_fix p A' F FK AK q hgen τ hq)

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_Sig =====
section

/-!
# S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)

In S4-EtPi1Geo's `Cmp` setting (`A' ⊆ F`, `AK ⊆ FK`, `hgen`, `hcl`), for `φ ∈ π₁(A')`:
* **`sigT φ`** `:= ι⁻¹ ∘ φ ∘ ι` (EtPi1Geo's `conjAlg`), an `F`-automorphism of `maxUnram AK FK`; `sigT_apply`,
  `sigT_symm_eq` (`(sigT φ)⁻¹ = sigT φ⁻¹`);
* `sigT_algebraMap_mem`: `σ̃` maps `FK` into `FK` (constants go to constants; `hgen`, `hcl`);
* **`adSig φ : π₁(AK) ≃ₜ* π₁(AK)`**, `g ↦ σ̃ g σ̃⁻¹` (`σ̃` normalizes `π₁(AK)`), `adSig_apply`;
* **`cmp_adSig`**: `cmp (σ̃ g σ̃⁻¹) = φ · cmp g · φ⁻¹`;
* **`sigT_algebraMap_of_frob`** (restriction): if `φ` acts on the constants as `x ↦ x^Q` and `θ : FK →ₐ[F] FK`
  acts so on the constants of `FK`, then `σ̃` extends `θ`.
This covers `k'[T]_g` (curves, the one-variable row PI1-SIGMA-CURVE) and `k'[T1, T2]` alike.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz

noncomputable section

section Sig

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

/-- **`σ̃ := ι⁻¹ ∘ φ ∘ ι`** for `φ ∈ π₁(A')` (EtPi1Geo's `conjAlg`). -/
abbrev sigT (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F) :
    maxUnram AK FK ≃ₐ[F] maxUnram AK FK :=
  conjAlg p A' F FK AK hgen φ

theorem sigT_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F) (y : maxUnram AK FK) :
    sigT p A' F FK AK hgen φ y = (iota p A' F FK AK hgen).symm (φ (iota p A' F FK AK hgen y)) := rfl

theorem sigT_symm_eq (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F) (y : maxUnram AK FK) :
    (sigT p A' F FK AK hgen φ).symm y = sigT p A' F FK AK hgen φ⁻¹ y := rfl

theorem sigT_inv_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F)
    (y : maxUnram AK FK) : sigT p A' F FK AK hgen φ⁻¹ (sigT p A' F FK AK hgen φ y) = y := by
  rw [← sigT_symm_eq, AlgEquiv.symm_apply_apply]

theorem sigT_apply_inv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F)
    (y : maxUnram AK FK) : sigT p A' F FK AK hgen φ (sigT p A' F FK AK hgen φ⁻¹ y) = y := by
  rw [← sigT_symm_eq, AlgEquiv.apply_symm_apply]

/-- **`σ̃` maps `FK` into `FK`.** -/
theorem sigT_algebraMap_mem (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F) (c : FK) :
    ∃ c' : FK, sigT p A' F FK AK hgen φ (algebraMap FK (maxUnram AK FK) c) = algebraMap FK (maxUnram AK FK) c' := by
  let E : IntermediateField F (maxUnram AK FK) := (IsScalarTower.toAlgHom F FK (maxUnram AK FK)).fieldRange
  let P : IntermediateField F FK :=
    (E.comap (sigT p A' F FK AK hgen φ).toAlgHom).comap (IsScalarTower.toAlgHom F FK (maxUnram AK FK))
  have hP : adjoin F {x : FK | IsConst p x} ≤ P := by
    rw [adjoin_le_iff]
    intro x hx
    have hc : IsConst p ((sigT p A' F FK AK hgen φ (algebraMap FK (maxUnram AK FK) x) : maxUnram AK FK) :
        AlgebraicClosure FK) :=
      (((show IsConst p x from hx).map (algebraMap FK (maxUnram AK FK))).map
        (sigT p A' F FK AK hgen φ)).map (maxUnram AK FK).val
    obtain ⟨c', hc'⟩ := hcl _ hc
    exact ⟨c', Subtype.ext hc'⟩
  obtain ⟨c', hc'⟩ := hP (hgen c)
  exact ⟨c', hc'.symm⟩

end Sig

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_SigInst =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)

Generic (S4-EtPi1Geo's `Cmp` setting with `AK ⊆ FK` a fraction field and a coefficient field `k → AK`,
`k` algebraically closed): for `τA : AK ≃+* AK` acting on `k` as `x ↦ x^(p^n)` and fixing `A'`,
* `tauK τA : FK ≃+* FK` (`IsFractionRing.ringEquivOfRingEquiv`), `tauK_algebraMap`;
* `thetaK`: `tauK` is `F`-linear; `thetaK_const`: it is the `p^n`-power on the constants of `FK`;
* **`sigT_hs`**: for a Frobenius lift `φ ∈ π₁(A')` (`IsFrobLift A' F (p^n) φ`), `σ̃ := sigT φ` extends `tauK`:
  `σ̃ (c) = τ_K(c)` on `FK`. This is the semilinearity hypothesis `hs` of `GalConj`/`FibSig` (PI1-SIGMA (ii)).
Instances: `A¹` (`τA1 = mapEquiv (frobK k p r)`, EtArith-A's `sigA1`), `A²` (`τA2 = mapEquiv (mapEquiv ...)`):
`sigTA1/2`, `adSigA1/2`, **`cmpA1_adSigA1`**, **`cmpA2_adSigA2`** (PI1-SIGMA (i)), `sigTA1/2_hs`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial

noncomputable section

section TauK

end TauK

section Gen

end Gen

section Frob

end Frob

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- **`σ̃` on `maxUnram k[X] FK`** for `φ ∈ π₁(Fq[X])`: `ι⁻¹ ∘ φ ∘ ι` (`sigT`). -/
def sigTA1 (φ : Pi1 Fq[X] (RatFunc Fq)) : maxUnram k[X] FK ≃+* maxUnram k[X] FK :=
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  (sigT p Fq[X] (RatFunc Fq) FK k[X] (hgen_A1 Fq k FK p) φ).toRingEquiv

omit [IsAlgClosed k] in
theorem sigTA1_symm (φ : Pi1 Fq[X] (RatFunc Fq)) (y : maxUnram k[X] FK) :
    (sigTA1 p Fq k FK φ).symm y = sigTA1 p Fq k FK φ⁻¹ y := by
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact sigT_symm_eq p Fq[X] (RatFunc Fq) FK k[X] (hgen_A1 Fq k FK p) φ y

end A1

section A2

end A2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_CurvA =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C1: the twisted specialization for an explicit `g`

`fib_tw` / `sp_stkTg` with the Galois element given: any `g ∈ Gal(η)` with `g(𝔓_{t₁}) = τ̃(𝔓_{t₂})`
(`b ∈ 𝔓_{t₁} ↔ g•b ∈ P1`) satisfies `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}` (`fib_tw_of`, `sp_stkTg_of`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtSpecial

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r)) (Λ : Type) [CommRing Λ]

include hθ hτ in
/-- `fib_tw` for a given `g` with `g(𝔓_{t₁}) = τ̃(𝔓_{t₂})`. -/
theorem fib_tw_of (g : Gal (genPt A))
    (hg : ∀ b, b ∈ PP A t₁ ↔ galB (conj A g) b ∈ P1 A K τA s τK hs hτ t₂) :
    ∀ (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t₁).point.fiber.obj W),
    (spEta k A t₂ ht₂).hom.app ((etPull (EtArithA.specAut τA).hom).obj W)
      ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
        ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
          (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a)) =
    (fiberMapIso (EtArithA.specAut τA).hom (geomPtAt (genPt A))).hom.app W
      ((EtPBC.C1.ptMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs) (sigSp_comp A K τA s τK hs hτ)).hom.app W
        ((EtSheaves.galAct (genPt A) g).app W ((spEta k A t₁ ht₁).hom.app W a))) := by
  have := isAlgClosed_Om k A t₁ ht₁
  have := isAlgClosed_Om k A t₂ ht₂
  intro W a
  apply fiber_ext
  apply pullback.hom_ext
  · have hb := EtArithP.liftOf_ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
      (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) W a
    have key := genL_tw τA t₁ t₂ θ hθ (P1 A K τA s τK hs hτ t₂) (PP A t₂) (chi_surjective k A t₁ ht₁)
      (P1_ker A K τA s τK hs hτ t₁ t₂ θ hθ) (chi_surjective k A t₂ ht₂) (PP_ker A t₂) (tauS A K s τK hs)
      (tauS_alg A K τA s τK hs hτ)
      (fun b b' h => mem_twIdeal_iff τA (tauS A K s τK hs) (tauS_alg A K τA s τK hs hτ) (PP A t₂) b b' h) W a _ hb
    have hc := genL_conj t₁ (PP A t₁) (chi_surjective k A t₁ ht₁) (PP_ker A t₁) (P1 A K τA s τK hs hτ t₂)
      (P1_ker A K τA s τK hs hτ t₁ t₂ θ hθ) (conj A g) hg W a
    have key' : genL t₂ (PP A t₂) (chi_surjective k A t₂ ht₂) (PP_ker A t₂)
        ((etPull (EtArithA.specAut τA).hom).obj W)
        ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
          ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
            (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a)) ≫
        pullback.fst W.hom (EtArithA.specAut τA).hom =
        Spec.map (CommRingCat.ofHom ((tauS A K s τK hs).symm : (genS A).Ω →+* (genS A).Ω)) ≫
          genL t₁ (P1 A K τA s τK hs hτ t₂) (chi_surjective k A t₁ ht₁) (P1_ker A K τA s τK hs hτ t₁ t₂ θ hθ) W a :=
      specMap_cancel _ key
    have eL := spEta_left k A t₂ ht₂ ((etPull (EtArithA.specAut τA).hom).obj W)
      ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
        ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
          (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a))
    have eR := (EtArithP.liftOf_fMI_hom_fst (EtArithA.specAut τA).hom (geomPtAt (genPt A)) W _).trans
      ((EtArithP.liftOf_ptMor (geomPtAt (genPt A)) (sigPt A τA) (sigSp A K s τK hs)
        (sigSp_comp A K τA s τK hs hτ) W _).trans
        (congrArg (sigSp A K s τK hs ≫ ·) ((EtSheaves.galAct_left (genPt A) g W _).trans
          (congrArg (galSpec (genPt A) g ≫ ·) (spEta_left k A t₁ ht₁ W a)))))
    refine Eq.trans ?_ eR.symm
    rw [eL]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (key'.trans (congrArg (_ ≫ ·) hc.symm))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (specMap_tauS_symm A K s τK hs)).trans
      ((Category.assoc _ _ _).trans (congrArg (sigSp A K s τK hs ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ genL t₁ (PP A t₁) (chi_surjective k A t₁ ht₁) (PP_ker A t₁) W a)
          (conj_left A g).symm).trans (Category.assoc _ _ _))))))
  · exact (Over.w _).trans (Over.w _).symm

include hθ hτ in
/-- `sp_stkTg` for a given `g` with `g(𝔓_{t₁}) = τ̃(𝔓_{t₂})`. -/
theorem sp_stkTg_of (g : Gal (genPt A))
    (hg : ∀ b, b ∈ PP A t₁ ↔ galB (conj A g) b ∈ P1 A K τA s τK hs hτ t₂) :
    ∀ (G : EtSh Λ (Spec (CommRingCat.of A)))
    (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (x : stalk Λ G t₁),
    (spMap k A t₂ ht₂ G).hom ((stkTg A τA t₁ t₂ θ hθ Λ G φG).hom x) =
      (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (galRep Λ G (genPt A) g ((spMap k A t₁ ht₁ G).hom x)) := by
  have hg := fib_tw_of k A K τA s τK hs hτ t₁ t₂ ht₁ ht₂ θ hθ g hg
  intro G φG x
  obtain ⟨j, z, rfl⟩ := EtPBC.C1.exists_germ (geomPtAt t₁) G.obj x
  refine (congrArg (spMap k A t₂ ht₂ G).hom (stkTg_germ A τA t₁ t₂ θ hθ Λ G φG j.1 j.2 z)).trans
    ((spMap_germ k A t₂ ht₂ G _ _ _).trans (Eq.trans ?_
      (congrArg (fun v => (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (galRep Λ G (genPt A) g v))
        (spMap_germ k A t₁ ht₁ G j.1 j.2 z)).symm))
  refine Eq.trans ?_ (phi_galRep_germ A K τA s τK hs hτ Λ G φG g j.1 _ z).symm
  exact congrArg (fun p => ((geomPtAt (genPt A)).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj j.1)
    p G.obj).hom ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj j.1))).hom
      (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z))) (hg j.1 j.2)

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvB =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements

`FrobW`/`FrobCp` with the Galois elements of each step kept: along the orbit `x_j` of a `k`-point there are
`g_j ∈ Gal(η)` with `g_j(𝔓_{x_j}) = τ̃(𝔓_{x_(j+1)})` (`galB (conj g_j)`, prime condition) such that
`spK x_i ∘ orbT i x = (Φ_η g_(i-1)) ⋯ (Φ_η g_0) ∘ spK x` (`spK_orbT'`), hence at a point over `F_(q^r)` the
arithmetic Frobenius is conjugate by `spKL x` to the word `wordL (Φ_η · ρ(g_j)) r` (`spKL_conj_arithPt'`,
`charpoly_word`). `wordL f n = f (n-1) ⋯ f 0`, `map_wordL`, `wordL_succ'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

include hτ in
/-- **One step, explicit `g`**: `g(𝔓_x) = τ̃(𝔓_{σx})` and `spK (movePt x) ∘ stkT x = Φ_η ∘ g ∘ spK x`. -/
theorem spK_stkT' (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (h₀ : PtSep x)
    (h₁ : PtSep (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x))
    (c₀ : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A))))
    (c₁ : IsClosed ({ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x)} : Set (Spec (CommRingCat.of A)))) :
    ∃ g : Gal (genPt A), (∀ b, b ∈ PP A (ptCtr x) ↔
      galB (conj A g) b ∈ P1 A K τA s τK hs hτ (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x))) ∧
      ∀ y, (spK k A Λ G _ h₁ c₁).hom ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x).hom y) =
      (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (galRep Λ G (genPt A) g ((spK k A Λ G x h₀ c₀).hom y)) := by
  obtain ⟨g, hg⟩ := exists_conj_P1 A K τA s τK hs hτ (ptCtr x) _ (thK k A τk τA x h₀ h₁)
    (thK_chi k A τk τA x h₀ h₁)
  refine ⟨g, hg, fun y => ?_⟩
  have e : ((kPtStalkIso Λ x h₀).hom.app G).hom (((kPtStalkIso Λ x h₀).inv.app G).hom y) = y :=
    congrArg (fun f => f.hom y) ((kPtStalkIso Λ x h₀).inv_hom_id_app G)
  exact (congrArg (fun v => (spK k A Λ G _ h₁ c₁).hom ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x).hom v)) e.symm).trans
    ((congrArg (spMap k A _ c₁ G).hom (kLink k A τk τA x h₀ h₁ Λ G φG _)).trans
      (sp_stkTg_of k A K τA s τK hs hτ (ptCtr x) _ c₀ c₁ (thK k A τk τA x h₀ h₁) (thK_chi k A τk τA x h₀ h₁) Λ g hg
        G φG _))

variable (hG : IsLisse Λ G)

include hτ in
/-- **The orbit, explicit `g_j`**: `spK x_i ∘ orbT i x = (Φ_η ρ(g_(i-1))) ⋯ (Φ_η ρ(g_0)) ∘ spK x`. -/
theorem spK_orbT' (i : ℕ) : ∀ (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of A)))),
    ∃ gs : ℕ → Gal (genPt A), (∀ j < i, StepCond k A K τA s τK hs hτ τk x gs j) ∧
      ∀ y, (spK k A Λ G _ (hS i) (hC i)).hom ((orbT τk (EtArithA.specAut τA) ⟨G, φG⟩ i x).hom y) =
      ((wordL (fun j => PhiU A K τA s τK hs hτ Λ G φG * rhoU A K Λ G hG (genToPi1 A K (gs j))) i :
        (Module.End Λ (stalk Λ G (genPt A)))ˣ) : Module.End Λ (stalk Λ G (genPt A)))
        ((spK k A Λ G x (hS 0) (hC 0)).hom y) := by
  induction i with
  | zero =>
    intro x hS hC
    refine ⟨fun _ => 1, fun j hj => absurd hj (Nat.not_lt_zero j), fun y => ?_⟩
    simp only [wordL_zero, Units.val_one, Module.End.one_apply]
    rfl
  | succ i ih =>
    intro x hS hC
    obtain ⟨gs', hgs', e'⟩ := ih (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x) (fun j => hS (j + 1))
      (fun j => hC (j + 1))
    obtain ⟨g, hg, eg⟩ := spK_stkT' k A K τA s τK hs hτ τk Λ G φG x (hS 0) (hS 1) (hC 0) (hC 1)
    let gs : ℕ → Gal (genPt A) := fun j => Nat.casesOn j g gs'
    refine ⟨gs, fun j hj => ?_, fun y => ?_⟩
    · cases j with
      | zero => exact hg
      | succ j => exact hgs' j (Nat.lt_of_succ_lt_succ hj)
    · rw [wordL_succ']
      refine (e' ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x).hom y)).trans ?_
      rw [eg y]
      simp only [Units.val_mul, Module.End.mul_apply, coe_PhiU, coe_rhoU, EssSurj.fibRep_genToPi1, gs]
      rfl

end RamanujanPetersson.EtArithB1

end


end


