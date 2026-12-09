-- Prove2me | Definitions.hex_b1.hex_55.Def_RPLib_FX_EtArithC2_016
-- name    : RPLib_FX_EtArithC2_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:20:25.08351+00:00
-- url     : https://prove2.me/theorems/b155f123-f09a-52b6-9f6b-02c00268c777
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 016
-- statement:
--   File 016 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C2_FrobU`: S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_PtTrU`: S4-EtArith-C2 T4d (point term): the point term of the trace formula on `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_45.hex_48.Def_RPLib_FX_EtArithC2_013
import Definitions.hex_c2.hex_b1.Def_RPLib_FX_EtArithC2_014

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 016

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C2_FrobU`: S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_PtTrU`: S4-EtArith-C2 T4d (point term): the point term of the trace formula on `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C2_FrobU =====
section

/-!
# S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`

For a lisse Weil sheaf `(G, φ_G)` on `U = Spec K[T]_G` with C1's arithmetic representation `rhoArU` and a `K`-point
`x` of `U` over `F_(q^r)` (orbit points separable with closed centres), with `placeU x : k[T]_g → K` its place:
* **`exists_frobWordU`**: the explicit Frobenius word (B1's chain, through the generic `jBG`) is a Frobenius
  element at `placeU x` in `π₁(k[T]_g)` and `rhoArU` of it is `spKL x ∘ arithPt x ∘ spKL x⁻¹`;
* **`isConj_rhoArU_of_isFrobPt`**: for EVERY Frobenius element `F ∈ π₁(R_fin, Fg k g)` at a point `u` of `R_fin`
  restricting to `placeU x`, `rhoArU F` is conjugate to the transported stalk Frobenius.
This is B1's `CurvE` (`exists_frobWord`, `isConj_rhoArA1_of_isFrobPt`) for `U`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct
  RamanujanPetersson.EtArithC1

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]
  [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]
  (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ)
  (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (maxUnram (AK K g) FK) c) =
    algebraMap FK (maxUnram (AK K g) FK) (τK c))
  (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g))))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G) (τk : K ≃+* K)

include hτ in
set_option maxHeartbeats 1000000 in
/-- **The explicit Frobenius word on `U`** is a Frobenius element at `placeU x` (in `π₁(k[T]_g)`), and `rhoArU`
of it is the stalk Frobenius transported by `spKL x`. -/
theorem exists_frobWordU (r : ℕ) (x : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AK K g)))
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) r x)
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of (AK K g))))) :
    letI := algAF hg
    ∃ E : Pi1 (Localization.Away g) (Fg k g),
      IsFrobPt (Localization.Away g) (Fg k g) ((τk : K →+* K) ^ r) (placeU K x) E ∧
      ((rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG (pi1Congr (hUg hg) E) :
        (Module.End Λ (stalk Λ G (genPt (AK K g))))ˣ) : Module.End Λ (stalk Λ G (genPt (AK K g)))) =
        (spKL K (AK K g) Λ G hG x (hS 0) (hC 0)).conj
          ((arithPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ r x hP : _ ≃ₗ[Λ] _) : Module.End Λ _) := by
  letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
  haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
  haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
  haveI := isIntegral_LA K p (g := g)
  obtain ⟨gs, hgs, e⟩ := spKL_conj_arithPt' K (AK K g) FK τA (sigTU p hg K FK φ) τK hs hτ τk Λ G φG hG r x hP
    hS hC
  let φ' := (pi1Congr (hUg hg)).symm φ
  let cm := cmp p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k) (hgen_G K FK p hg) (hq_A1 k p)
    (hcl_G K FK p (g := g))
  let F : ℕ → Pi1 (Localization.Away g) (Fg k g) := fun j =>
    φ' * (cm (genToPi1 (AK K g) FK (gs j)) : Pi1 (Localization.Away g) (Fg k g))
  let jb := jBG p (Localization.Away g) (Fg k g) FK (AK K g) (hgen_G K FK p hg)
  let tw := twB τA (tauS (AK K g) FK (sigTU p hg K FK φ) τK hs)
    (tauS_alg (AK K g) FK τA (sigTU p hg K FK φ) τK hs hτ)
  let γ : ℕ → integralClosure (AK K g) (genS (AK K g)).Ω →+* integralClosure (AK K g) (genS (AK K g)).Ω :=
    fun j => tw.comp (galB (conj (AK K g) (gs j))).toRingHom
  have hJ : ∀ n b, jb (wordL F n • b) = chainF (fun j => ⇑(γ j)) n (jb b) := by
    intro n
    induction n with
    | zero => intro b; rw [wordL_zero, one_smul]; rfl
    | succ n ih =>
      intro b
      rw [wordL_succ, mul_smul, mul_smul, jBG_phi p (Localization.Away g) (Fg k g) FK (AK K g) (hgen_G K FK p hg) φ'
        (sigTU p hg K FK φ) (sigTU_apply' p hg K FK φ) τK hs τA hτ, jBG_cmp, ih]
      rfl
  have hγA : ∀ j a, γ j (algebraMap (AK K g) _ a) = algebraMap (AK K g) _ (τA a) := fun j a => by
    show tw (galB (conj (AK K g) (gs j)) (algebraMap (AK K g) _ a)) = _
    rw [AlgHom.commutes]
    exact twB_algebraMap _ _ _ a
  have hγP : ∀ j < r, ∀ b ∈ PP (AK K g) (ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)),
      γ j b ∈ PP (AK K g) (ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x (j + 1))) :=
    fun j hj b hb => (hgs j hj b).mp hb
  refine ⟨wordL F r, ⟨(redP K (AK K g) x (hC 0)).comp jb, RingHom.ext fun a => ?_, fun b => ?_⟩, ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, jBG_alg]
    exact redP_alg K (AK K g) x (hC 0) _
  · rw [RingHom.comp_apply, RingHom.comp_apply, hJ]
    exact (RingHom.congr_fun (redP_congr K (AK K g) hP.symm (hC 0) (hC r)) _).trans
      (redP_chain K (AK K g) τk τA x hC γ hγA r hγP r le_rfl (jb b))
  · let ψ : Pi1 (Localization.Away g) (Fg k g) →* (Module.End Λ (stalk Λ G (genPt (AK K g))))ˣ :=
      (rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG).comp (pi1Congr (hUg hg)).toMulEquiv.toMonoidHom
    have hψ : ∀ j, ψ (F j) = PhiU (AK K g) FK τA (sigTU p hg K FK φ) τK hs hτ Λ G φG *
        rhoU (AK K g) FK Λ G hG (genToPi1 (AK K g) FK (gs j)) := fun j => by
      have h1 : pi1Congr (hUg hg) (F j) =
          φ * (cmpG p hg K FK (genToPi1 (AK K g) FK (gs j)) : Pi1 (Rfin k (Fg k g)) (Fg k g)) := by
        rw [map_mul, ContinuousMulEquiv.apply_symm_apply, cmpG_coe]
      show rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG (pi1Congr (hUg hg) (F j)) = _
      rw [h1, map_mul, rhoArU_phi, rhoArU_cmp]
    show ((ψ (wordL F r) : (Module.End Λ (stalk Λ G (genPt (AK K g))))ˣ) :
      Module.End Λ (stalk Λ G (genPt (AK K g)))) = _
    rw [map_wordL, funext hψ]
    exact e.symm

include hτ in
set_option maxHeartbeats 1000000 in
/-- **Every Frobenius element at a point of `R_fin` over `placeU x`** maps under `rhoArU` into the conjugacy class
of the transported stalk Frobenius `spKL x ∘ arithPt x ∘ spKL x⁻¹`. -/
theorem isConj_rhoArU_of_isFrobPt (r : ℕ) (x : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AK K g)))
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) r x)
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of (AK K g)))))
    (hfin : (Set.range (placeU K x)).Finite) (u : Rfin k (Fg k g) →+* K) (hu : u.comp (rhoR hg) = placeU K x)
    (F : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hF : IsFrobPt (Rfin k (Fg k g)) (Fg k g) ((τk : K →+* K) ^ r) u F) :
    ∃ v : (Module.End Λ (stalk Λ G (genPt (AK K g))))ˣ,
      IsConj (rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG F) v ∧
      (v : Module.End Λ (stalk Λ G (genPt (AK K g)))) = (spKL K (AK K g) Λ G hG x (hS 0) (hC 0)).conj
        ((arithPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ r x hP : _ ≃ₗ[Λ] _) : Module.End Λ _) := by
  letI := algAF hg; letI := algAR hg
  haveI := tower_AR hg; haveI := isIntegral_AR hg; haveI := isDomain_away hg; haveI := isFractionRing_AF hg
  haveI : IsIntegrallyClosed (Localization.Away g) :=
    isIntegrallyClosed_of_isLocalization (Localization.Away g) (Submonoid.powers g)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  haveI : IsNoetherianRing (Localization.Away g) :=
    IsLocalization.isNoetherianRing (Submonoid.powers g) (Localization.Away g) inferInstance
  obtain ⟨E, hE, he⟩ := exists_frobWordU p hg K FK φ hφ τA τK hs hτ Λ G φG hG τk r x hP hS hC
  have hF' := isFrobPt_congr (Localization.Away g) (Rfin k (Fg k g)) (Fg k g) (hUg hg) _ u F hF
  have hu' : u.comp (algebraMap (Localization.Away g) (Rfin k (Fg k g))) = placeU K x := hu
  rw [hu'] at hF'
  let ψ : Pi1 (Localization.Away g) (Fg k g) →* (Module.End Λ (stalk Λ G (genPt (AK K g))))ˣ :=
    (rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG).comp (pi1Congr (hUg hg)).toMulEquiv.toMonoidHom
  have hψ : IsOpen (ψ.ker : Set (Pi1 (Localization.Away g) (Fg k g))) :=
    (isOpen_ker_rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG).preimage (map_continuous (pi1Congr (hUg hg)))
  have hc := isConj_of_isFrobPt ψ hψ _ _ hfin hF' hE
  have h1 : ψ ((pi1Congr (hUg hg)).symm F) = rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG F := by
    show rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG (pi1Congr (hUg hg) ((pi1Congr (hUg hg)).symm F)) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
  rw [h1] at hc
  exact ⟨_, hc, he⟩

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_PtTrU =====
section

/-!
# S4-EtArith-C2 T4d (point term): the point term of the trace formula on `U = A¹ ∖ Z(g)`

For `a : K` with `g(a) ≠ 0` and `τ^m a = a` (a point of `U(𝔽_{q^m})`) and any Frobenius element `F ∈ π₁(R_fin)` at
a point `u` of `R_fin` over `placeU (ptU a)`: `Tr(ρ_G(F)⁻¹ | G_η̄) = Tr(Frob_a | G_ā)` (`frobPtL`), from
`isConj_rhoArU_of_isFrobPt` with the side conditions of `PtU`. Also `placeU (ptU a)` is evaluation at `a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct
  RamanujanPetersson.EtArithC1

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]
  [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]
  (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ)
  (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (maxUnram (AK K g) FK) c) =
    algebraMap FK (maxUnram (AK K g) FK) (τK c))
  (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g))))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G) (τk : K ≃+* K)

include hτ in
/-- **T4d (point term).** `Tr(ρ_G(F)⁻¹) = Tr(Frob_a | G_ā)` for every Frobenius `F` at a point over `ptU a`. -/
theorem trace_rhoArU_inv [Module.Free Λ (stalk Λ G (genPt (AK K g)))]
    [Module.Finite Λ (stalk Λ G (genPt (AK K g)))]
    (hτA : ∀ P : K[X], τA (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τk : K →+* K)))
    (hτg : (g.map (algebraMap k K)).map (τk : K →+* K) = g.map (algebraMap k K))
    (m : ℕ) (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0)
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) m (ptU g a ha))
    (hfin : (Set.range (placeU K (ptU g a ha))).Finite) (u : Rfin k (Fg k g) →+* K)
    (hu : u.comp (rhoR hg) = placeU K (ptU g a ha)) (F : Pi1 (Rfin k (Fg k g)) (Fg k g))
    (hF : IsFrobPt (Rfin k (Fg k g)) (Fg k g) ((τk : K →+* K) ^ m) u F) :
    LinearMap.trace Λ _ ((rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG F⁻¹ :
        (Module.End Λ (stalk Λ G (genPt (AK K g))))ˣ) : Module.End Λ (stalk Λ G (genPt (AK K g)))) =
      LinearMap.trace Λ _ ((frobPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ m (ptU g a ha) hP : _ ≃ₗ[Λ] _) :
        Module.End Λ (((EtArithA.kPt (ptU g a ha)).stalkF Λ).obj G)) := by
  have hS := ptSep_orbit_ptU g τk τA hτA hτg a ha
  have hC := isClosed_orbit_ptU g τk τA hτA hτg a ha
  obtain ⟨v, hv, hve⟩ := isConj_rhoArU_of_isFrobPt p hg K FK φ hφ τA τK hs hτ Λ G φG hG τk m (ptU g a ha) hP
    hS hC hfin u hu F hF
  set e := spKL K (AK K g) Λ G hG (ptU g a ha) (hS 0) (hC 0)
  set A := arithPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ m (ptU g a ha) hP
  have : Module.Free Λ (((EtArithA.kPt (ptU g a ha)).stalkF Λ).obj G) := Module.Free.of_equiv e.symm
  have : Module.Finite Λ (((EtArithA.kPt (ptU g a ha)).stalkF Λ).obj G) := Module.Finite.equiv e.symm
  have hinv : ((v⁻¹ : (Module.End Λ (stalk Λ G (genPt (AK K g))))ˣ) :
      Module.End Λ (stalk Λ G (genPt (AK K g)))) = e.conj ((A.symm : _ ≃ₗ[Λ] _) : Module.End Λ _) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hve]
    ext y
    simp [LinearEquiv.conj_apply]
  obtain ⟨c, hc⟩ := isConj_iff.1 hv
  have hF' : rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG F⁻¹ = c⁻¹ * v⁻¹ * c := by
    rw [map_inv, ← hc]
    group
  rw [hF', Units.val_mul, Units.val_mul, LinearMap.trace_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mul, hinv, LinearMap.trace_conj']
  rfl

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_PtSumU =====
section

/-!
# S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`

For C1's arithmetic representation `ρ_G = rhoRU` on `π₁(R_fin, Fg k g)` and every auxiliary degree `rr`,
`Σ_{a ∈ U(F_{q^m})} Tr(Frob_a | G_ā)` (`a ∈ K` with `τ^m a = a`, `g(a) ≠ 0`) is a valid Lefschetz point sum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open CurveCoh EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithP
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct RamanujanPetersson.EtArithC1

section Gen

end Gen

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]
  [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]
  (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ)
  (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (maxUnram (AK K g) FK) c) =
    algebraMap FK (maxUnram (AK K g) FK) (τK c))
  (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g))))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G) (τk : K ≃+* K)

include hτ in
/-- The `R_fin`-point term on `U`: `Tr(ρ_G(F_u)⁻¹) = Tr(Frob_{u(T)})` for a Frobenius element `F_u` at `u`. -/
theorem trace_rhoRU_inv [Module.Free Λ (stalk Λ G (genPt (AK K g)))]
    [Module.Finite Λ (stalk Λ G (genPt (AK K g)))]
    (hτA : ∀ P : K[X], τA (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τk : K →+* K)))
    (hτk : ∀ z, τk z = z ^ Fintype.card k) {m : ℕ} (hm : 0 < m) (u : Rfin k (Fg k g) →+* K)
    (hc : u.comp (algebraMap k (Rfin k (Fg k g))) = algebraMap k K) (hfix : ((τk : K →+* K) ^ m).comp u = u)
    (F : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hF : IsFrobPt (Rfin k (Fg k g)) (Fg k g) ((τk : K →+* K) ^ m) u F) :
    LinearMap.trace Λ _ (rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG F⁻¹) =
      ptTrU K τA Λ G φG τk m (u (tR hg X)) := by
  set a := u (tR hg X)
  have ha := evalG_ne_zero hg u hc
  have hτg := map_tau_g K τk hτk (g := g)
  have hu : u = uU hg a ha := eq_uU hg u hc
  have hfa : (τk : K → K)^[m] a = a := by
    have h := RingHom.congr_fun hfix (tR hg X)
    rwa [RingHom.comp_apply, RingHom.coe_pow, RingEquiv.coe_toRingHom] at h
  have hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) m (ptU g a ha) :=
    (isPtOver_ptU g τk τA hτA hτg m a ha).2 hfa
  have hpl : u.comp (rhoR hg) = placeU K (ptU g a ha) := by
    rw [placeU_ptU]
    ext y
    rw [RingHom.comp_apply, hu, uU_rhoR]
  have hQm : 1 < Fintype.card k ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hfin : (Set.range (placeU K (ptU g a ha))).Finite := by
    refine (finite_setOf_pow_eq (F := K) hQm).subset ?_
    rintro _ ⟨y, rfl⟩
    rw [← hpl]
    show u (rhoR hg y) ^ (Fintype.card k ^ m) = u (rhoR hg y)
    rw [← frPow_apply k K τk hτk m, ← RingHom.comp_apply ((τk : K →+* K) ^ m) u, hfix]
  have h := trace_rhoArU_inv p hg K FK φ hφ τA τK hs hτ Λ G φG hG τk hτA hτg m a ha hP hfin u hpl F hF
  rw [rhoRU_apply, ptTrU, dif_pos ha, dif_pos hP]
  exact h

end RamanujanPetersson.EtArithC2

end

end


