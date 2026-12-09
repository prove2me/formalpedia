-- Prove2me | Definitions.hex_75.hex_1e.Def_RPLib_FX_EtArithC2_008
-- name    : RPLib_FX_EtArithC2_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:18:13.946915+00:00
-- url     : https://prove2.me/theorems/751ed527-8f54-5e06-a3d5-7e6de34ec44a
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 008
-- statement:
--   File 008 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
--   * `S4.Def_RP_EtArith_C2_SpIP`: S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`
--   * `S4.Def_RP_EtArith_C2_PushSt`: S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map
--   * `S4.Def_RP_EtArith_C2_SpNat`: S4-EtArith-C2 I2d: naturality of the inertia injection (levelwise compatibility)
--   * `S4.Def_RP_EtArith_C2_PushH`: S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_d5.hex_7b.Def_RPLib_FX_Lisse2D_082

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 008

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

* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
* `S4.Def_RP_EtArith_C2_SpIP`: S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`
* `S4.Def_RP_EtArith_C2_PushSt`: S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map
* `S4.Def_RP_EtArith_C2_SpNat`: S4-EtArith-C2 I2d: naturality of the inertia injection (levelwise compatibility)
* `S4.Def_RP_EtArith_C2_PushH`: S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B1_SpTwA =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres

For `τA : A ≃+* A` with Frobenius lift `s̃` (FibSig's `sLift`) and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}` (so `σ(t̄₂) = t̄₁ ∘ Spec θ`, `σ = Spec τA`):
* `tauS`: the transport of `s̃⁻¹` to `Ω_genS` (`tauS_alg`: `τA⁻¹`-semilinear);
* `spEta_left`: the lift of a specialized fibre point is `Spec(sepE⁻¹) ≫ genL`;
* **`fib_tw`**: there is `g ∈ Gal(η)` with `sp_{t₂}(σ^*(θ ≫ a)) = σ^*(s̃ ≫ g ≫ sp_{t₁} a)` for every fibre point `a`
  of every étale `W` (the fibre form of `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

section Tau

end Tau

section Conj

end Conj

section Pts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- **The lift of a specialized fibre point**: `Spec(sepE⁻¹) ≫ genL_t(W, a)`. -/
theorem spEta_left (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    [IsAlgClosed (Om t)] (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    ((geomPtAt (genPt A)).liftOf ((spEta k A t ht).hom.app W a)).left =
      Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
        SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) ≫
        genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W a := by
  rw [← eS_inv_left, ← spNat_left t (genS A) (PP A t) (chi_surjective k A t ht) (PP_ker A t) (genS_pt A) W a]
  rfl

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvC =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points

`B = integralClosure A Ω_genS`, `𝔓_t = PP A t` over a closed point `t` (`k` algebraically closed):
* `quot_surj`: `A → B/𝔓_t` is onto, so ring maps killing `𝔓_t` are fixed by their restriction to `A`
  (`ringHom_eq_of_PP`);
* `pre x : A →+* k` the ring map of a `k`-point, `ker_pre` (= `ker χ_{ptCtr x}`), `pre_movePt`
  (`pre (σx) ∘ τA = τk ∘ pre x`);
* **`redP x : B →+* k`**: kills `𝔓_{ptCtr x}` and restricts to `pre x` on `A` (`redP_PP`, `redP_alg`);
* **`redP_chain`**: for ring maps `γ_j` of `B` that are `τA`-semilinear on `A` and carry `𝔓_{x_j}` into
  `𝔓_{x_(j+1)}` along the orbit `x_j`, `redP x_n ∘ γ_(n-1) ∘ ⋯ ∘ γ_0 = τk^n ∘ redP x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Red

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

include k in
/-- **`A → B/𝔓_t` is onto** (`B` integral over `A`, `κ(t)^sep` algebraically closed). -/
theorem quot_surj (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    (b : integralClosure A (genS A).Ω) :
    ∃ a : A, b - algebraMap A (integralClosure A (genS A).Ω) a ∈ PP A t := by
  have := isAlgClosed_Om k A t ht
  have hle : RingHom.ker (chi t).hom ≤ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) :=
    (PP_ker A t).le
  let e := RingHom.quotientKerEquivOfSurjective (chi_surjective k A t ht)
  let f : Om t →+* integralClosure A (genS A).Ω ⧸ PP A t :=
    (Ideal.quotientMap (PP A t) (algebraMap A (integralClosure A (genS A).Ω)) hle).comp
      e.symm.toRingHom
  have hf : ∀ a, f ((chi t).hom a) = Ideal.Quotient.mk (PP A t) (algebraMap A _ a) := by
    intro a
    have h1 : e.symm ((chi t).hom a) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]
      exact (RingHom.quotientKerEquivOfSurjective_apply_mk _ a).symm
    show Ideal.quotientMap _ _ hle (e.symm ((chi t).hom a)) = _
    rw [h1, Ideal.quotientMap_mk]
  have hcomp : f.comp (chi t).hom = (Ideal.Quotient.mk (PP A t)).comp (algebraMap A _) := RingHom.ext hf
  have hint : f.IsIntegral := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp, hpb⟩ := integralClosure.isIntegral b
    refine ⟨p.map (chi t).hom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpb, map_zero]
  obtain ⟨c, hc⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral f hint).2 (Ideal.Quotient.mk (PP A t) b)
  obtain ⟨a, rfl⟩ := chi_surjective k A t ht c
  rw [hf] at hc
  exact ⟨a, Ideal.Quotient.eq.mp hc.symm⟩

include k in
/-- Ring maps on `B` killing `𝔓_t` are determined on `A`. -/
theorem ringHom_eq_of_PP {L : Type*} [CommRing L] (t : Spec (CommRingCat.of A))
    (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A)))) (f₁ f₂ : integralClosure A (genS A).Ω →+* L)
    (h₁ : ∀ b ∈ PP A t, f₁ b = 0) (h₂ : ∀ b ∈ PP A t, f₂ b = 0)
    (hA : ∀ a, f₁ (algebraMap A _ a) = f₂ (algebraMap A _ a)) : f₁ = f₂ := by
  ext b
  obtain ⟨a, ha⟩ := quot_surj k A t ht b
  have e1 := h₁ _ ha
  have e2 := h₂ _ ha
  rw [map_sub, sub_eq_zero] at e1 e2
  rw [e1, e2, hA]

end Red

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C2_SpIP =====
section

/-!
# S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`

* `dirIso j' i Λ H G e η : H_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and
  `e : i^* G ≅ j'^* H` (`resTrIso`, `e`, `resTrIso`), Galois equivariant (`dirIso_galRep`);
  `genDir`: the generic stalks `H_η̄ ≅ G_η̄` over spectra of domains, equivariant for `genGal` (`genDir_galRep`);
* on `P¹`: for `j : U = Spec A ⟶ P¹` an open immersion, `s` a closed point with chart `p1Chart k s : A¹ ⟶ P¹` and
  point `x = p1Pt k s`, a sheaf `H` on the chart `A¹` and `G` lisse on `U` with `e : G|_V ≅ H|_V` on the overlap
  `V = A¹ ×_{P¹} U`:
  **`spP1 : H_x̄ →ₗ (G_η̄)^{I_s}`** (`I_s = inertP1 K j s ≤ π₁(U)`, EtCompact's inertia group at `s`, `G_η̄` the fibre
  representation `EssSurj.fibRep`), the specialization map followed by `genDir`, and
  **`spP1_injective`** (I2): it is injective when `H^0_c(A¹, H) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert

section Dir

variable {X Y U' : Scheme.{0}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type) [CommRing Λ] (H : EtSh Λ X) (G : EtSh Λ Y) (e : (res i Λ).obj G ≅ (res j' Λ).obj H) (η : U')

/-- **`H_{j' η} ≅ G_{i η}`** through `(j'^* H)_η ≅ (i^* G)_η`. -/
def dirIso : stalk Λ H (j' η) ≅ stalk Λ G (i η) :=
  (resTrIso j' η Λ H).symm ≪≫ ((geomPtAt η).stalkF Λ).mapIso e.symm ≪≫ resTrIso i η Λ G

theorem dirIso_hom : (dirIso j' i Λ H G e η).hom =
    (resTrIso j' η Λ H).inv ≫ ((geomPtAt η).stalkF Λ).map e.inv ≫ (resTrIso i η Λ G).hom := rfl

/-- **Galois equivariance of `dirIso`** for `σ`, `σ'` with the same transport to `Gal η`. -/
theorem dirIso_stalkAut (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ') :
    ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app H ≫
        (dirIso j' i Λ H G e η).hom =
      (dirIso j' i Λ H G e η).hom ≫
        ((geomPtAt (i η)).stalkAut Λ (galSpec (i η) σ') (galSpec_comp (i η) σ')).app G := by
  have e1 := stalkAut_resTr j' η Λ H σ
  have e2 := stalkAut_resTr i η Λ G σ'
  rw [h] at e1
  have e1' : ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app H ≫
      (resTrIso j' η Λ H).inv =
      (resTrIso j' η Λ H).inv ≫
        ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).app ((res j' Λ).obj H) := by
    erw [Iso.comp_inv_eq, Category.assoc, e1, Iso.inv_hom_id_assoc]
  have hN := ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).naturality e.inv
  rw [dirIso_hom, reassoc_of% e1']
  erw [← reassoc_of% hN, e2]
  rfl

theorem dirIso_galRep (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ')
    (m : stalk Λ H (j' η)) :
    (dirIso j' i Λ H G e η).hom.hom (galRep Λ H (j' η) σ m) =
      galRep Λ G (i η) σ' ((dirIso j' i Λ H G e η).hom.hom m) :=
  congrArg (fun f => ModuleCat.Hom.hom f m) (dirIso_stalkAut j' i Λ H G e η σ σ' h)

end Dir

section GenD

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i] (Λ : Type) [CommRing Λ]
  (H : EtSh Λ (Spec (CommRingCat.of A0))) (G : EtSh Λ (Spec (CommRingCat.of A)))
  (e : (res i Λ).obj G ≅ (res j' Λ).obj H)

/-- `dirIso` moved to arbitrary points `x0 = j' η`, `x1 = i η`. -/
def trDir (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) : stalk Λ H x0 ≅ stalk Λ G x1 := by
  subst h0 h1
  exact dirIso j' i Λ H G e η

theorem trDir_galRep (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (σ : Gal x0) (m : stalk Λ H x0) :
    (trDir A0 A j' i Λ H G e η h0 h1).hom.hom (galRep Λ H x0 σ m) =
      galRep Λ G x1 (trGal A0 A j' i η h0 h1 σ) ((trDir A0 A j' i Λ H G e η h0 h1).hom.hom m) := by
  subst h0 h1
  exact dirIso_galRep j' i Λ H G e η σ _ (galTr_chainGal j' i η σ).symm m

/-- **The generic stalks `H_η̄ ≅ G_η̄`** through a common open `U'`. -/
def genDir [Nonempty U'] : stalk Λ H (GenBr.genPt A0) ≅ stalk Λ G (GenBr.genPt A) :=
  trDir A0 A j' i Λ H G e (genEta A0 A j' i) (genEta_fst A0 A j' i) (genEta_snd A0 A j' i)

/-- **Galois equivariance of `genDir`** (with `genGal`). -/
theorem genDir_galRep [Nonempty U'] (σ : Gal (GenBr.genPt A0)) (m : stalk Λ H (GenBr.genPt A0)) :
    (genDir A0 A j' i Λ H G e).hom.hom (galRep Λ H (GenBr.genPt A0) σ m) =
      galRep Λ G (GenBr.genPt A) (genGal A0 A j' i σ) ((genDir A0 A j' i Λ H G e).hom.hom m) :=
  trDir_galRep A0 A j' i Λ H G e _ _ _ σ m

end GenD

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

/-- **`H_η̄ ≅ G_η̄`** for `H` on the chart `A¹` at `s` and `G` on `U`, glued on the overlap by `e`. -/
def genP1 : stalk Λ H (GenBr.genPt (Polynomial k)) ≅ stalk Λ G (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  genDir (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ H G e

theorem genP1_galRep (σ : Gal (GenBr.genPt (Polynomial k))) (m : stalk Λ H (GenBr.genPt (Polynomial k))) :
    (genP1 j s H G e).hom.hom (galRep Λ H (GenBr.genPt (Polynomial k)) σ m) =
      galRep Λ G (GenBr.genPt A) (thetaP1 j s σ) ((genP1 j s H G e).hom.hom m) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  genDir_galRep (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ H G e σ m

end P1

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_PushSt =====
section

/-!
# S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map

For `j : U = Spec A ⟶ P¹` an open immersion, `s` a closed point, the chart `p1Chart k s : A¹ ⟶ P¹` with
`x = p1Pt k s` over `s`, `V = A¹ ×_{P¹} U` with `fst : V ⟶ A¹`, `snd : V ⟶ U`, and `G` lisse on `U`:
* `pushC j s G = fst_* snd^* G`: `j_* G` on the chart `A¹` (`res (p1Chart k s) (j_* G) ≅ pushC` by `pushResBC`);
* `eC`: the gluing `G|_V ≅ (pushC)|_V` (counit of `res ⊣ push` for `fst`), so that `spP1` of C2 SpIP applies;
* `betaC : (j_* G)_s̄ ≅ (pushC)_x̄` (`resTrIso`, `pushResBC`), and **`spP1_betaC`**: `spP1 ∘ betaC` is EtCompact's
  `stalkEquivInert'`;
* **`pushStEquiv : (pushC)_x̄ ≃ₗ (G_η̄)^{I_s}`** with **`pushStEquiv_apply`**: its underlying map is `spP1`
  (specialization `x ⇝ η` followed by `genP1`), and `spP1_pushC_bijective`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtCompact.SpPr

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)

/-- **`j_* G` on the chart `A¹` at `s`**: `fst_* snd^* G` for `V = A¹ ×_{P¹} U`. -/
abbrev pushC : EtSh Λ (A1 k) :=
  (push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)

/-- The gluing `G|_V ≅ (pushC)|_V`: the counit of `res ⊣ push` for the open immersion `fst`, inverted. -/
def eC : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj (pushC j s G) :=
  ((asIso (resAdj (pullback.fst (p1Chart k s) j) Λ).counit).app
    ((res (pullback.snd (p1Chart k s) j) Λ).obj G)).symm

/-- **`(j_* G)_s̄ ≅ (pushC)_x̄`**, `x = p1Pt k s`. -/
def betaC : stalk Λ ((push j Λ).obj G) s ≅ stalk Λ (pushC j s G) (p1Pt k s) :=
  eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s).symm) ≪≫
    (resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj G)).symm ≪≫
    ((geomPtAt (p1Pt k s)).stalkF Λ).mapIso ((pushResBC (p1Chart k s) j Λ).app G)

/-- `dirIso` for `pushC` glued by `eC` is EtCompact's `chainIso`. -/
theorem dirIso_eC (η : ↥(pullback (p1Chart k s) j)) :
    dirIso (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ (pushC j s G) G (eC j s G) η =
      chainIso (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G η := by
  apply Iso.ext
  rw [dirIso_hom, chainIso_hom, eC, Iso.symm_inv, Iso.app_hom, asIso_hom]

theorem trDir_eC (η : ↥(pullback (p1Chart k s) j)) {x0 : A1 k} {x1 : Spec (CommRingCat.of A)}
    (h0 : pullback.fst (p1Chart k s) j η = x0) (h1 : pullback.snd (p1Chart k s) j η = x1) :
    trDir (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ (pushC j s G) G
        (eC j s G) η h0 h1 =
      trIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G η h0 h1 := by
  subst h0 h1
  exact dirIso_eC j s G η

/-- **`genP1` for `pushC` and `eC` is EtCompact's `genIso`.** -/
theorem genP1_pushC : genP1 j s (pushC j s G) G (eC j s G) =
    haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
    genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G := by
  have : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  exact trDir_eC j s G _ _ _

/-- **I1a: `(j_* G)_x̄ ≃ₗ (G_η̄)^{I_s}`** on the chart (`I_s = inertP1 K j s ≤ π₁(U)`). -/
def pushStEquiv : stalk Λ (pushC j s G) (p1Pt k s) ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (inertP1 K j s) :=
  (betaC j s G).toLinearEquiv.symm.trans (stalkEquivInert' j s hs K G hG)

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_SpNat =====
section

/-!
# S4-EtArith-C2 I2d: naturality of the inertia injection (levelwise compatibility)

* **`dirIso_natural`, `genDir_natural`, `genP1_natural`**: the generic comparisons commute with sheaf maps
  `φ_H : H ⟶ H'`, `φ_G : G ⟶ G'` compatible with the gluing isomorphisms `e`, `e'`;
* **`spP1_natural`**: `spP1` (I2 at a puncture) commutes with such maps;
* **`spMap_resSc`**: the specialization map commutes with EtArith-B2's change of coefficients `resSc φ`
  (`φ : Λ' →+* Λ`, e.g. `Λ_(n+1) ⟶ Λ_n`) through `resScStalk`; with `spMap_natural` this makes the levelwise
  injections of a compatible system `H_(n+1) ⟶ resSc H_n` compatible.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert

section Dir

variable {X Y U' : Scheme.{0}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type) [CommRing Λ] {H H' : EtSh Λ X} {G G' : EtSh Λ Y} (e : (res i Λ).obj G ≅ (res j' Λ).obj H)
  (e' : (res i Λ).obj G' ≅ (res j' Λ).obj H') (φH : H ⟶ H') (φG : G ⟶ G')
  (he : e.hom ≫ (res j' Λ).map φH = (res i Λ).map φG ≫ e'.hom)

include he in
theorem dirIso_natural (η : U') :
    ((geomPtAt (j' η)).stalkF Λ).map φH ≫ (dirIso j' i Λ H' G' e' η).hom =
      (dirIso j' i Λ H G e η).hom ≫ ((geomPtAt (i η)).stalkF Λ).map φG := by
  have hinv : e.inv ≫ (res i Λ).map φG = (res j' Λ).map φH ≫ e'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have n1 := SpNat.resTrIso_natural Λ j' η φH
  have n2 := SpNat.resTrIso_natural Λ i η φG
  have n1' : ((geomPtAt (j' η)).stalkF Λ).map φH ≫ (resTrIso j' η Λ H').inv =
      (resTrIso j' η Λ H).inv ≫ ((geomPtAt η).stalkF Λ).map ((res j' Λ).map φH) := by
    rw [Iso.comp_inv_eq, Category.assoc, n1, Iso.inv_hom_id_assoc]
  rw [dirIso_hom, dirIso_hom, reassoc_of% n1', ← Functor.map_comp_assoc, ← hinv, Functor.map_comp_assoc, n2]
  simp only [Category.assoc]

end Dir

section GenD

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i] (Λ : Type) [CommRing Λ]
  {H H' : EtSh Λ (Spec (CommRingCat.of A0))} {G G' : EtSh Λ (Spec (CommRingCat.of A))}
  (e : (res i Λ).obj G ≅ (res j' Λ).obj H) (e' : (res i Λ).obj G' ≅ (res j' Λ).obj H') (φH : H ⟶ H') (φG : G ⟶ G')
  (he : e.hom ≫ (res j' Λ).map φH = (res i Λ).map φG ≫ e'.hom)

include he in
theorem trDir_natural (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) :
    ((geomPtAt x0).stalkF Λ).map φH ≫ (trDir A0 A j' i Λ H' G' e' η h0 h1).hom =
      (trDir A0 A j' i Λ H G e η h0 h1).hom ≫ ((geomPtAt x1).stalkF Λ).map φG := by
  subst h0 h1
  exact dirIso_natural j' i Λ e e' φH φG he η

include he in
theorem genDir_natural [Nonempty U'] :
    ((geomPtAt (GenBr.genPt A0)).stalkF Λ).map φH ≫ (genDir A0 A j' i Λ H' G' e').hom =
      (genDir A0 A j' i Λ H G e).hom ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φG :=
  trDir_natural A0 A j' i Λ e e' φH φG he _ _ _

end GenD

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  {H H' : EtSh Λ (A1 k)} {G G' : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (hG' : IsLisse Λ G')
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)
  (e' : (res (pullback.snd (p1Chart k s) j) Λ).obj G' ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H')
  (φH : H ⟶ H') (φG : G ⟶ G')
  (he : e.hom ≫ (res (pullback.fst (p1Chart k s) j) Λ).map φH = (res (pullback.snd (p1Chart k s) j) Λ).map φG ≫ e'.hom)

include he in
theorem genP1_natural :
    ((geomPtAt (GenBr.genPt (Polynomial k))).stalkF Λ).map φH ≫ (genP1 j s H' G' e').hom =
      (genP1 j s H G e).hom ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φG :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  genDir_natural (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ e e' φH φG he

end P1

section Sc

end Sc

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_PushH =====
section

/-!
# S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`

Setting of C2 SpIP (`H` on the chart `A¹` at `s`, `G` lisse on `U`, `e : G|_V ≅ H|_V`):
* `uC : H ⟶ pushC j s G` (= `j_* G` on the chart), the adjunct of `e⁻¹` (the unit `H ⟶ j_* j^* H` up to `e`), with
  `he_uC` (it matches `e` and `eC`) and **`spP1_uC`**: `spP1` of `j_* G` after `uC_x̄` is `spP1` of `H`;
* **`spP1_bijective_of_uC`**: if `uC` is bijective on the stalk at `x = p1Pt k s` (`H` is the middle extension at
  `x`), then `spP1 : H_x̄ ⟶ (G_η̄)^{I_s}` is bijective; `spP1EquivOf` the resulting `≃ₗ`;
* with a Weil structure `φH` on `H` and a `k`-point `x` over `F_(q^r)` centred at `p1Pt k s`: `kEquivH :
  H_{kPt x} ≃ₗ (G_η̄)^{I_s}` and **`kEquivH_arithPt`**: it carries `Frob_x` to the Frobenius word of C2 PushFr.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

/-- **`H ⟶ j_* G` on the chart**: the adjunct of `e⁻¹` under `res fst ⊣ push fst`. -/
def uC : H ⟶ pushC j s G :=
  ((resAdj (pullback.fst (p1Chart k s) j) Λ).homEquiv H ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) e.inv

theorem he_uC : e.hom ≫ (res (pullback.fst (p1Chart k s) j) Λ).map (uC j s H G e) =
    (res (pullback.snd (p1Chart k s) j) Λ).map (𝟙 G) ≫ (eC j s G).hom := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp, eC, Iso.symm_hom, ← Iso.comp_hom_eq_id, Iso.app_hom, asIso_hom,
    Category.assoc, ← Adjunction.homEquiv_counit, uC, Equiv.symm_apply_apply, Iso.hom_inv_id]

end RamanujanPetersson.EtArithC2

end


end


