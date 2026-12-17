-- Prove2me | Definitions.hex_57.hex_d4.Def_RPLib_FX_EC1b_021
-- name    : RPLib_FX_EC1b_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:01:00.739559+00:00
-- url     : https://prove2.me/theorems/57d4b755-cef2-5f42-958b-b19b1cc2d602
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 021
-- statement:
--   File 021 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
--   * `S4.Def_RP_EtArith_C1b_FibS`: S4-Degeneration, C1G 11/15: **the σ-twisted specialization for an ARBITRARY lift `S` of `τA`** (v3; the
--   * `S4.Def_RP_EtArith_C1b_S5b`: S4-EtArith-C1b, (S5) step (b): a twisted stabiliser on the chart gives a stabiliser of `P_s`
--   * `S4.Def_RP_EtArith_C1b_TwOf`: S4-EtArith-C1b, (O1) sub-target S5 prep: twisted specialization for a GIVEN twisted stabiliser `g`
--   * `S4.Def_RP_EtArith_C1b_Red5`: S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)
--   * `S4.Def_RP_EtArith_C1b_WBd`: S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005
import Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_ca.hex_82.Def_RPLib_FX_EC1b_003
import Definitions.hex_b7.hex_54.Def_RPLib_FX_EC1b_007
import Definitions.hex_6c.hex_8f.Def_RPLib_FX_EC1b_008
import Definitions.hex_56.hex_21.Def_RPLib_FX_EC1b_011

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 021

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
* `S4.Def_RP_EtArith_C1b_FibS`: S4-Degeneration, C1G 11/15: **the σ-twisted specialization for an ARBITRARY lift `S` of `τA`** (v3; the
* `S4.Def_RP_EtArith_C1b_S5b`: S4-EtArith-C1b, (S5) step (b): a twisted stabiliser on the chart gives a stabiliser of `P_s`
* `S4.Def_RP_EtArith_C1b_TwOf`: S4-EtArith-C1b, (O1) sub-target S5 prep: twisted specialization for a GIVEN twisted stabiliser `g`
* `S4.Def_RP_EtArith_C1b_Red5`: S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)
* `S4.Def_RP_EtArith_C1b_WBd`: S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B1_GenTw =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist

`σ := Spec τ` for a ring automorphism `τ` of `R`. For a chart `g : specE P ⟶ W` of `(W, a)` at `t₁`:
* `twChart τ P g : specE (twP τ P) ⟶ σ^* W` (the coefficient-twisted chart);
* `twPt`: the matching fibre point of `specE (twP τ P)` at `t₂` (through `θ : Ω_{t₁} →+* Ω_{t₂}`);
* **`genL_tw`**: `Spec τ̃ ≫ genL_{t₂,𝔓₂}(σ^* W, b) ≫ pr₁ = genL_{t₁,𝔓₁}(W, a)` for the fibre point `b` of `σ^* W`
  over `θ ≫ a`, when `τ̃ : Ω₂ ≃+* Ω₁` is `τ`-semilinear and `𝔓₂ = τ̃⁻¹ 𝔓₁`.
So the `σ`-transport of a specialization morphism at `t₂` is a specialization morphism at `t₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtPBC

universe u

variable {R : Type u} [CommRing R] (τ : R ≃+* R)

variable (t₁ t₂ : Spec (CommRingCat.of R)) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τ r))

section Main

variable {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂] [Algebra R Ω₁] [Algebra R Ω₂]
  (𝔓₁ : Ideal (integralClosure R Ω₁)) [𝔓₁.IsPrime] (𝔓₂ : Ideal (integralClosure R Ω₂)) [𝔓₂.IsPrime]
  [IsAlgClosed (Om t₁)] [IsAlgClosed (Om t₂)]
  (hκ₁ : Function.Surjective (chi t₁).hom)
  (hker₁ : RingHom.ker (chi t₁).hom = 𝔓₁.comap (algebraMap R (integralClosure R Ω₁)))
  (hκ₂ : Function.Surjective (chi t₂).hom)
  (hker₂ : RingHom.ker (chi t₂).hom = 𝔓₂.comap (algebraMap R (integralClosure R Ω₂)))
  (τt : Ω₂ ≃+* Ω₁) (hτt : ∀ r, τt (algebraMap R Ω₂ (τ r)) = algebraMap R Ω₁ r)
  (h𝔓 : ∀ (b : integralClosure R Ω₂) (b' : integralClosure R Ω₁), (b' : Ω₁) = τt b → (b ∈ 𝔓₂ ↔ b' ∈ 𝔓₁))

include hθ hτt h𝔓 in
/-- **The generic lift under the base twist `σ = Spec τ`**: `Spec τ̃ ≫ genL_{t₂}(σ^* W, b) ≫ pr₁ = genL_{t₁}(W, a)`
for the fibre point `b` of `σ^* W` lying over `θ ≫ a`. -/
theorem genL_tw (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t₁).point.fiber.obj W)
    (b : ((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).point.fiber.obj W)
    (hb : (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf b).left =
      Spec.map (CommRingCat.ofHom θ) ≫ ((geomPtAt t₁).liftOf a).left) :
    Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫
        genL t₂ 𝔓₂ hκ₂ hker₂ ((etPull (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).obj W)
          ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b) ≫
        pullback.fst W.hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) =
      genL t₁ 𝔓₁ hκ₁ hker₁ W a := by
  obtain ⟨P, g, a', h⟩ := exists_std t₁ W a
  have hag : ((geomPtAt t₁).liftOf a).left = ((geomPtAt t₁).liftOf a').left ≫ g.left := by
    rw [← h]
    rfl
  have h'' : (geomPtAt t₂).point.fiber.map (twChart τ P g) (twPt τ t₁ t₂ θ hθ P a') =
      (fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b := by
    apply fiber_ext
    apply pullback.hom_ext
    · have e1 := left_fiberMapIso_inv (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂) W
        ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b)
      have e3 : (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf b).left =
          ((geomPtAt t₂).liftOf ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app
            W b)).left ≫ pullback.fst W.hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) :=
        (congrArg (fun z => (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf z).left)
          (fiberMapIso_inv_hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂) W b)).symm.trans e1
      refine Eq.trans ?_ e3
      refine Eq.trans ?_ hb.symm
      change (((geomPtAt t₂).liftOf (twPt τ t₁ t₂ θ hθ P a')).left ≫ (twChart τ P g).left) ≫
        pullback.fst W.hom _ = _
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (twChart_fst τ P g)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left) (twPt_left τ t₁ t₂ θ hθ P a')).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hag.symm)))))
    · exact (Over.w _).trans (Over.w _).symm
  rw [genL_eq t₂ 𝔓₂ hκ₂ hker₂ _ _ (twP τ P) (twChart τ P g) (twPt τ t₁ t₂ θ hθ P a') h'',
    genL_eq t₁ 𝔓₁ hκ₁ hker₁ W a P g a' h]
  have key : Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫
      Spec.map (CommRingCat.ofHom (gl t₂ 𝔓₂ hκ₂ hker₂ (twP τ P) (twPt τ t₁ t₂ θ hθ P a')).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (twE τ P : P.Ring →+* (twP τ P).Ring)) =
      Spec.map (CommRingCat.ofHom (gl t₁ 𝔓₁ hκ₁ hker₁ P a').toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => gl_tw τ t₁ t₂ θ hθ 𝔓₁ 𝔓₂ hκ₁ hker₁ hκ₂ hker₂ τt hτt h𝔓 P a' c)
  refine (congrArg (Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (twChart_fst τ P g)))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ g.left) key)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Main

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_C1b_FibS =====
section

/-!
# S4-Degeneration, C1G 11/15: **the σ-twisted specialization for an ARBITRARY lift `S` of `τA`** (v3; the
`sLift`-free core of the missing library item `sLift_chart`, trap R13)

`EtArithB1.fib_tw` is stated with `sigSp A K s τK hs = Spec (sLift A K s τK hs)`, where `sLift` is a *chosen*
extension of `s : K_U ≃+* K_U` to `Ω_η`. On the chart at `∞` the lift has to be the transport of the lift used by
`Θ` on `A¹` (R13), which is not of the form `sLift _ _ s' _ _` for any `s'` on `maxUnram k[Y] _`. Its proof only
uses the two properties `S ∘ ι = ι ∘ τA` (`sLift_iotaG`) and `Spec S ≫ η̄ = σ ∘ η̄`. So we redo it for any
`S : Ω_η ≃+* Ω_η` with `hS : ∀ a, S (ι a) = ι (τA a)`:
* `c1gTauS`, `c1g_tauS_alg`, `c1g_specMap_tauS_symm` (the `tauS` of `SpTwA` for `S`);
* `c1gSigSp S = Spec S`, **`c1g_sigSp_comp`** (`Spec S : η̄ ⟶ σ ∘ η̄` over `Spec A`);
* `c1gP1`, `c1g_P1_ker`, `c1g_exists_conj_P1` (the twisted prime and the conjugating `g`);
* **`c1g_fib_twS`**: `fib_tw` with `Spec S` in place of `sigSp`. The proof is the library proof of `fib_tw`, line
  for line, with `sLift A K s τK hs` replaced by `S`.
No field `K`, no `maxUnram` and no `s` occur.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtArithB1

section TauS

-- real mathematics assumed here: none

-- real mathematics assumed here: none

-- real mathematics assumed here: none

end TauS

section Pts

-- the variables of section `Pts` of `Def_RP_EtArith_B1_SpTwA.lean`, with `S, hS` in place of `K, s, τK, hs, hτ`
variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] (τA : A ≃+* A)
  (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))
  (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r))

/-- The `S`-twisted prime `τ̃_S(𝔓_{t₂})` over `t₁`. -/
abbrev c1gP1 : Ideal (integralClosure A (genS A).Ω) :=
  -- from Def_RP_EtArith_B1_PrTw.lean (`twIdeal`), Def_RP_EtCompact_SpGerm.lean (`PP`)
  twIdeal τA (c1gTauS A S) (c1g_tauS_alg A τA S hS) (PP A t₂)

include hθ in
theorem c1g_P1_ker :
    RingHom.ker (chi t₁).hom = (c1gP1 A τA S hS t₂).comap (algebraMap A (integralClosure A (genS A).Ω)) :=
  -- from Def_RP_EtArith_B1_PrTw.lean (`ker_tw`), Def_RP_EtCompact_SpGerm.lean (`PP_ker`)
  ker_tw τA (c1gTauS A S) (c1g_tauS_alg A τA S hS) (PP A t₂) (chi t₁).hom (chi t₂).hom θ hθ (PP_ker A t₂)
-- real mathematics assumed here: none

include hθ in
/-- An `A`-automorphism of `Ω_genS` carrying `𝔓_{t₁}` to `τ̃_S(𝔓_{t₂})` is a `conj g`. -/
theorem c1g_exists_conj_P1 :
    ∃ g : Gal (genPt A), ∀ b, b ∈ PP A t₁ ↔ galB (conj A g) b ∈ c1gP1 A τA S hS t₂ :=
  -- from Def_RP_EtArith_B1_SpTwA.lean (`exists_conj_of_primes`), Def_RP_EtArith_B1_PrTw.lean (`twIdeal_isPrime`)
  @exists_conj_of_primes A _ _ _ (PP A t₁) (c1gP1 A τA S hS t₂) (PP_isPrime A t₁)
    (twIdeal_isPrime τA (c1gTauS A S) (c1g_tauS_alg A τA S hS) (PP A t₂))
    ((PP_ker A t₁).symm.trans (c1g_P1_ker A τA S hS t₁ t₂ θ hθ))
-- real mathematics assumed here: none

-- real mathematics assumed here: none

end Pts

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_S5b =====
section

/-!
# S4-EtArith-C1b, (S5) step (b): a twisted stabiliser on the chart gives a stabiliser of `P_s`

`c1g_PPq_tw`: if `g` is an `S`-twisted stabiliser of `𝔓 = PP k[X] (p1Pt s)` and `sU ∘ sepP1 = sepP1 ∘ S`, then
`sU ∘ θ_s(g)` preserves `𝔓' = PPq j s`. `c1g_chartPrime_tw`: the same for `P_s = chartPrime K j s` and any ring
automorphism `ρ` of `K_U` with `emb ∘ ρ = sU ∘ θ_s(g) ∘ emb`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift
  RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtArithB1 RamanujanPetersson.EtCompact.PushBC

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section S5b

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)
  (τ' : Polynomial k ≃+* Polynomial k)
  (S : SeparableClosure (GenBr.genField (Polynomial k)) ≃+* SeparableClosure (GenBr.genField (Polynomial k)))
  (hS : ∀ a : Polynomial k, S (iotaG (Polynomial k) a) = iotaG (Polynomial k) (τ' a))
  (g : Gal (GenBr.genPt (Polynomial k)))
  (hg : ∀ b, b ∈ PP (Polynomial k) (p1Pt k s) ↔
    galB (conj (Polynomial k) g) b ∈ c1gP1 (Polynomial k) τ' S hS (p1Pt k s))
  (sU : SeparableClosure (GenBr.genField A) ≃+* SeparableClosure (GenBr.genField A))
  (hsU : ∀ z, sU (sepP1 j s z) = sepP1 j s (S z))

include hg hsU in
/-- **`sU ∘ θ_s(g)` preserves `𝔓' = PPq j s`.** -/
theorem c1g_PPq_tw (z z' : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A)))
    (hz : (z' : SeparableClosure (GenBr.genField A)) = sU (thetaP1 j s g z)) :
    z ∈ PPq j s hΦ ↔ z' ∈ PPq j s hΦ := by
  rw [mem_PPq, mem_PPq, hg]
  have e : twB τ' (c1gTauS (Polynomial k) S) (c1g_tauS_alg (Polynomial k) τ' S hS)
      (galB (conj (Polynomial k) g) ((phiB j s hΦ).symm z)) = (phiB j s hΦ).symm z' := by
    apply Subtype.ext
    have hc : ∀ w : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A)),
        (((phiB j s hΦ).symm w : integralClosure (Polynomial k) (genS (Polynomial k)).Ω) :
          (genS (Polynomial k)).Ω) = (phiP1 j s).symm w := fun w => rfl
    rw [twB_coe, galB_coe, hc, hc, hz, thetaP1_apply, hsU]
    change sepE (Polynomial k) (S ((sepE (Polynomial k)).symm (sepE (Polynomial k) (g ((sepE (Polynomial k)).symm
      (sepE (Polynomial k) ((sepP1 j s).symm (z : SeparableClosure (GenBr.genField A))))))))) =
        sepE (Polynomial k) ((sepP1 j s).symm (sepP1 j s (S (g ((sepP1 j s).symm
          (z : SeparableClosure (GenBr.genField A)))))))
    simp only [RingEquiv.symm_apply_apply]
  change twB τ' (c1gTauS (Polynomial k) S) (c1g_tauS_alg (Polynomial k) τ' S hS)
      (galB (conj (Polynomial k) g) ((phiB j s hΦ).symm z)) ∈ PP (Polynomial k) (p1Pt k s) ↔ _
  rw [e]

include hg hsU in
/-- **`ρ` preserves `P_s = chartPrime K j s`** when `emb ∘ ρ = sU ∘ θ_s(g) ∘ emb`. -/
theorem c1g_chartPrime_tw (ρ : maxUnram A K ≃+* maxUnram A K)
    (hρ : ∀ x, GenBr.emb A K (SeparableClosure (GenBr.genField A)) (ρ x) =
      sU (thetaP1 j s g (GenBr.emb A K (SeparableClosure (GenBr.genField A)) x)))
    (x x' : CurveCoh.proChart A K (Polynomial k)) (hx : (x' : maxUnram A K) = ρ x) :
    x ∈ chartPrime K j s hΦ ↔ x' ∈ chartPrime K j s hΦ :=
  c1g_PPq_tw j s hΦ τ' S hS g hg sU hsU _ _ (by
    show GenBr.emb A K (SeparableClosure (GenBr.genField A)) (x' : maxUnram A K) = _
    rw [hx, hρ]
    rfl)

end S5b

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_TwOf =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S5 prep: twisted specialization for a GIVEN twisted stabiliser `g`

`c1g_fib_twS`, `c1g_sp_pull_twS`, `c1g_sp_tr` only give `∃ g`; S5 needs the property of `g`
(`conj g 𝔓_{t₁} = τ̃_S 𝔓_{t₂}`, as produced by `c1g_exists_conj_P1`). The `_of` variants take `g` and that property.
The proofs are those of the originals with the `obtain` removed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtArithB1 RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

section TwOf

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] (τA : A ≃+* A)
  (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))
  (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r)) (Λ : Type) [CommRing Λ]

include hθ hS in
/-- `c1g_fib_twS` for a GIVEN twisted stabiliser `g` (`hg`): any `g ∈ Gal(η)` with `conj g 𝔓_{t₁} = τ̃_S 𝔓_{t₂}` with
`sp_{t₂}(σ^*(θ ≫ a)) = σ^*(Spec S ≫ g ≫ sp_{t₁} a)` for all fibre points `a` of all étale `W`. -/
theorem c1g_fib_twS_of (g : Gal (genPt A))
    (hg : ∀ b, b ∈ PP A t₁ ↔ galB (conj A g) b ∈ c1gP1 A τA S hS t₂) : ∀ (W : (Spec (CommRingCat.of A)).Etale)
    (a : (geomPtAt t₁).point.fiber.obj W),
    (spEta k A t₂ ht₂).hom.app ((etPull (EtArithA.specAut τA).hom).obj W)
      ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
        ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
          (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a)) =
    (fiberMapIso (EtArithA.specAut τA).hom (geomPtAt (genPt A))).hom.app W
      ((EtPBC.C1.ptMor (geomPtAt (genPt A)) (sigPt A τA) (c1gSigSp A S) (c1g_sigSp_comp A τA S hS)).hom.app W
        ((EtSheaves.galAct (genPt A) g).app W ((spEta k A t₁ ht₁).hom.app W a))) := by
  -- the proof of `EtArithB1.fib_tw` (Def_RP_EtArith_B1_SpTwA.lean) with `sLift A K s τK hs` replaced by `S`
  -- from Def_RP_EtCompact_SpGerm.lean area (`isAlgClosed_Om`), as in `fib_tw`
  have := isAlgClosed_Om k A t₁ ht₁
  have := isAlgClosed_Om k A t₂ ht₂
  intro W a
  apply fiber_ext
  apply pullback.hom_ext
  · -- from Def_RP_EtArith_P_StkIso.lean area (`EtArithP.liftOf_ptMor`), as in `fib_tw`
    have hb := EtArithP.liftOf_ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
      (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) W a
    -- from Def_RP_EtArith_B1_GenTw.lean (`genL_tw`), Def_RP_EtArith_B1_PrTw.lean (`mem_twIdeal_iff`)
    have key := genL_tw τA t₁ t₂ θ hθ (c1gP1 A τA S hS t₂) (PP A t₂) (chi_surjective k A t₁ ht₁)
      (c1g_P1_ker A τA S hS t₁ t₂ θ hθ) (chi_surjective k A t₂ ht₂) (PP_ker A t₂) (c1gTauS A S)
      (c1g_tauS_alg A τA S hS)
      (fun b b' h => mem_twIdeal_iff τA (c1gTauS A S) (c1g_tauS_alg A τA S hS) (PP A t₂) b b' h) W a _ hb
    -- from Def_RP_EtArith_B1_SpConj.lean (`genL_conj`)
    have hc := genL_conj t₁ (PP A t₁) (chi_surjective k A t₁ ht₁) (PP_ker A t₁) (c1gP1 A τA S hS t₂)
      (c1g_P1_ker A τA S hS t₁ t₂ θ hθ) (conj A g) hg W a
    -- from Def_RP_EtArith_B1_SpTwA.lean (`specMap_cancel`)
    have key' : genL t₂ (PP A t₂) (chi_surjective k A t₂ ht₂) (PP_ker A t₂)
        ((etPull (EtArithA.specAut τA).hom).obj W)
        ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
          ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
            (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a)) ≫
        pullback.fst W.hom (EtArithA.specAut τA).hom =
        Spec.map (CommRingCat.ofHom ((c1gTauS A S).symm : (genS A).Ω →+* (genS A).Ω)) ≫
          genL t₁ (c1gP1 A τA S hS t₂) (chi_surjective k A t₁ ht₁) (c1g_P1_ker A τA S hS t₁ t₂ θ hθ) W a :=
      specMap_cancel _ key
    -- from Def_RP_EtArith_B1_SpTwA.lean (`spEta_left`)
    have eL := spEta_left k A t₂ ht₂ ((etPull (EtArithA.specAut τA).hom).obj W)
      ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
        ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
          (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a))
    -- from Def_RP_EtArith_P_StkIso.lean area (`liftOf_fMI_hom_fst`), Def_RP_EtSheaves_GalAct area (`galAct_left`)
    have eR := (EtArithP.liftOf_fMI_hom_fst (EtArithA.specAut τA).hom (geomPtAt (genPt A)) W _).trans
      ((EtArithP.liftOf_ptMor (geomPtAt (genPt A)) (sigPt A τA) (c1gSigSp A S)
        (c1g_sigSp_comp A τA S hS) W _).trans
        (congrArg (c1gSigSp A S ≫ ·) ((EtSheaves.galAct_left (genPt A) g W _).trans
          (congrArg (galSpec (genPt A) g ≫ ·) (spEta_left k A t₁ ht₁ W a)))))
    refine Eq.trans ?_ eR.symm
    rw [eL]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (key'.trans (congrArg (_ ≫ ·) hc.symm))).trans ?_)
    -- from Def_RP_EtArith_B1_GalConj.lean area (`conj_left`), as in `fib_tw`
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (c1g_specMap_tauS_symm A S)).trans
      ((Category.assoc _ _ _).trans (congrArg (c1gSigSp A S ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ genL t₁ (PP A t₁) (chi_surjective k A t₁ ht₁) (PP_ker A t₁) W a)
          (conj_left A g).symm).trans (Category.assoc _ _ _))))))
  · exact (Over.w _).trans (Over.w _).symm

/-- A twisted stabiliser exists for every lift `ℓ` at `t` (`c1g_exists_conj_P1` at `θ = Spec.preimage ℓ`). -/
theorem c1g_exists_twStab (t : Spec (CommRingCat.of A))
    (ℓ : Spec (CommRingCat.of (geomPtAt t).Ω) ⟶ Spec (CommRingCat.of (geomPtAt t).Ω))
    (wX : (geomPtAt t).pt ≫ (EtArithA.specAut τA).hom = ℓ ≫ (geomPtAt t).pt) :
    ∃ g : Gal (genPt A), ∀ b, b ∈ PP A t ↔ galB (conj A g) b ∈ c1gP1 A τA S hS t :=
  c1g_exists_conj_P1 A τA S hS t t (Spec.preimage ℓ).hom (c1g_theta_of_lift A τA t ℓ wX)

end TwOf

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Red5 =====
section

/-!
# S4-EtArith-C1b, (O1) at `∞` reduced to the arithmetic step (S5)

`C1gS5`: the stabiliser statement (S5) for a twisted stabiliser `g` at `p1Pt ∞`.
`c1g_spTwG_of_S5`: `C1gS5 → C1gSpTwG` at `chartA1 k`, `bInf k` (S2, S3, S4 and the formal assembly are proved).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

open RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial

section Red5

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]

/-- **(S5) the arithmetic input** (generic chart `c`, `Spec`-typed): a twisted stabiliser `g` of the prime at `y`
(for `S`, where `S` and the Frobenius lift `sLift (sigTA1 φ)` are the two chart readings of one lift `ℓη` at the
generic point of the chart overlap) gives `h₀ = genToPi1 (genGal g)` with `(pi1Congr hU φ · phiG h₀) • primeA1 =
primeA1`. Used at `c = p1Chart k ∞`, `j = chartA1 k`, `y = p1Pt k ∞`. -/
def C1gS5G (c : Spec (CommRingCat.of k[X]) ⟶ P1 k) [IsOpenImmersion c] (j : Spec (CommRingCat.of k[X]) ⟶ P1 k)
    [IsOpenImmersion j] [Nonempty (pullback c j : Scheme.{0})] (y : Spec (CommRingCat.of k[X])) : Prop :=
  ∀ (S : SeparableClosure (genField k[X]) ≃+* SeparableClosure (genField k[X]))
    (hS : ∀ a : k[X], S (iotaG k[X] a) = iotaG k[X] (Polynomial.mapEquiv τ a))
    (eB : pullback c j ⟶ pullback c j)
    (ℓη : Spec (CommRingCat.of (geomPtAt (EtCompact.GenTr.genEta k[X] k[X] (pullback.fst c j) (pullback.snd c j))).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (EtCompact.GenTr.genEta k[X] k[X] (pullback.fst c j) (pullback.snd c j))).Ω))
    (_ : (geomPtAt (EtCompact.GenTr.genEta k[X] k[X] (pullback.fst c j) (pullback.snd c j))).pt ≫ eB = ℓη ≫ (geomPtAt (EtCompact.GenTr.genEta k[X] k[X] (pullback.fst c j) (pullback.snd c j))).pt)
    (_ : HEq (c1gSigSp k[X] (sLift k[X] FK (sigTA1 p Fq k FK φ) τK hs)) (c1gSigO (pullback.snd c j) (EtCompact.GenTr.genEta k[X] k[X] (pullback.fst c j) (pullback.snd c j)) ℓη))
    (_ : HEq (c1gSigSp k[X] S) (c1gSigO (pullback.fst c j) (EtCompact.GenTr.genEta k[X] k[X] (pullback.fst c j) (pullback.snd c j)) ℓη))
    (g : Gal (GenBr.genPt k[X]))
    (_ : ∀ b, b ∈ EtCompact.GenPt.PP k[X] y ↔
      EtCompact.SpecLift.galB (EtCompact.GenPt.conj k[X] g) b ∈ c1gP1 k[X] (Polynomial.mapEquiv τ) S hS y),
    (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ * EtPi1Geo.phiG p Fq k FK
        (GenBr.genToPi1 k[X] FK (EtCompact.GenTr.genGal k[X] k[X] (pullback.fst c j) (pullback.snd c j) g))) •
        EtPi1Geo.primeA1 p Fq k FK =
      EtPi1Geo.primeA1 p Fq k FK

end Red5

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_WBd =====
section

/-!
# S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))

`BdryS` of `A¹_{𝔽_q} ⊆ P¹` is the single point `∞` (`bdryS_subsingleton_A1`), so the true boundary permutation
`trueTau` is `tauA1 τB` for every `τB`. We take `τB := id` and solve `hA1 Ψ id hB = trueH` for `hB`:
* `hBofH Ψ τB h0`: the `hB` with `hA1 Ψ τB (hBofH Ψ τB h0) = h0` (`hA1_hBofH`);
* `tauA1_eq_trueTau`; **`frobSpec_A1`**: `FrobSpec bdryInf Ψ (tauA1 id) (hA1 Ψ id (hBA1 Ψ))`;
* **`hBc_A1`**: any `FrobSpec` datum satisfies the source compatibility `hBc` (C1's `compat_conj ∘ compat_tr`
  read backwards, `frobSpec_compat`);
* **`exists_bdryDatum_A1`**: one `(τB, hB)` with `hBc` (for `α = (adPi ..).symm`) and `FrobSpec`.
Nothing here depends on the sheaf: the same `(τB, hB)` serves every Weil sheaf (task trap 1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

-- the `Gen` variables of `Def_RP_Degeneration_K8E.lean`
variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G)

-- real mathematics assumed here: none

-- real mathematics assumed here: none

/-- `BdryS` of `A¹` is one point, so `tauA1 τB` is the true boundary permutation. -/
theorem tauA1_eq_trueTau (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (τB : Bd (chartA1 k) → Bd (chartA1 k)) :
    EtArithC1.tauA1 p Fq k FK τB = CP4a.trueTau (CP4a.bdryInf Fq (RatFunc Fq)) Ψ :=
  -- from Def_RP_EtPi1Geo_Asm2.lean (`bdryS_subsingleton_A1`), Def_RP_CP4a_Bdry.lean (`trueTau`)
  funext fun _ => (EtPi1Geo.bdryS_subsingleton_A1 p Fq).elim _ _
-- real mathematics assumed here: none (`bdryS_subsingleton_A1`, Asm2)

-- real mathematics assumed here: none (`frobSpec_true`, FrobSpec)

-- real mathematics assumed here: none; `hS : FrobSpec ..` and `hα` are inputs (`hS` is the boundary Frobenius condition, `hBc` its
--   consequence through `frobSpec_compat`; not equivalent)

-- real mathematics assumed here: none (`frobSpec_true`, `frobSpec_compat`, `bdryS_subsingleton_A1`, `hα_A1`: finished library
--   theorems)

end Gen

end RamanujanPetersson.Degeneration

end


end


