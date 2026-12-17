-- Prove2me | Definitions.hex_cb.hex_d1.Def_RPLib_FX_MoB_007
-- name    : RPLib_FX_MoB_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:35:46.974541+00:00
-- url     : https://prove2.me/theorems/cbd1742c-23d2-530e-88f3-9d85a82611d5
-- title:
--   Katz's fourth-moment reduction, library file 007
-- statement:
--   File 007 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupB_Rpf`: S4-EtCup-B, file 40: the relative degree-1 duality at a closed point
--   * `S4.Def_RP_EtCupB_Rpg`: S4-EtCup-B, file 41: the relative degree-1 duality at a closed point
--   * `S4.Def_RP_EtCupB_Fov`: S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line
--   * `S4.Def_RP_EtCupB_Fwi`: S4-EtCup-B, file 46a: the data of the relative line `pr : A¹_S ⟶ S`
--   * `S4.Def_RP_EtCupB_A4n`: S4-EtCup-B, file 42: the relative duality A4
--   * `S4.Def_RP_EtCupB_A4g`: S4-EtCup-B, file 46b: the relative duality A4 as an isomorphism, general tower compactification
--   * `S4.Def_RP_EtCupB_A4o`: S4-EtCup-B, file 46: A4 for the relative line `pr : A¹_S ⟶ S`
--   * `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
--   * `S4.Def_RP_MomentB_Ecj`: S4-MomentB, item 5 link (part 2): Galois acts on the stalk of `Hom(F, G)` by conjugation
--   * `S4.Def_RP_MomentB_Fcj`: S4-MomentB, item 5 link (part 3): `π₁` acts on the generic stalk of `Hom(F, G)` by conjugation
--   * `S4.Def_RP_MomentB_Ten`: S4-MomentB, item 6a (part a): the fibre representation of a tensor product
--   * `S4.Def_RP_MomentB_Dul`: S4-MomentB, item 6a (part b): the generic stalk of `G^∨` is the dual representation
--   * `S4.Def_RP_MomentB_Mo1`: S4-MomentB, item 6a (part c1): `|(End (End G_η̄))_{π₁}| ≤ |(((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)_η̄)_{π₁}|`
--   * `S4.Def_RP_MomentB_Pz0`: S4-MomentB, item 6b (B6, characteristic 2): `H^k_c` of the plane `Z₀ = {(a,a,b,b)}`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_0c.hex_b9.Def_RPLib_FX_EtCupA_063
import Definitions.hex_74.hex_1d.Def_RPLib_FX_EtCupB_026
import Definitions.hex_7d.hex_2e.Def_RPLib_FX_MoA_001

/-!
# Katz's fourth-moment bound, library file 007

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupB_Rpf`: S4-EtCup-B, file 40: the relative degree-1 duality at a closed point
* `S4.Def_RP_EtCupB_Rpg`: S4-EtCup-B, file 41: the relative degree-1 duality at a closed point
* `S4.Def_RP_EtCupB_Fov`: S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line
* `S4.Def_RP_EtCupB_Fwi`: S4-EtCup-B, file 46a: the data of the relative line `pr : A¹_S ⟶ S`
* `S4.Def_RP_EtCupB_A4n`: S4-EtCup-B, file 42: the relative duality A4
* `S4.Def_RP_EtCupB_A4g`: S4-EtCup-B, file 46b: the relative duality A4 as an isomorphism, general tower compactification
* `S4.Def_RP_EtCupB_A4o`: S4-EtCup-B, file 46: A4 for the relative line `pr : A¹_S ⟶ S`
* `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
* `S4.Def_RP_MomentB_Ecj`: S4-MomentB, item 5 link (part 2): Galois acts on the stalk of `Hom(F, G)` by conjugation
* `S4.Def_RP_MomentB_Fcj`: S4-MomentB, item 5 link (part 3): `π₁` acts on the generic stalk of `Hom(F, G)` by conjugation
* `S4.Def_RP_MomentB_Ten`: S4-MomentB, item 6a (part a): the fibre representation of a tensor product
* `S4.Def_RP_MomentB_Dul`: S4-MomentB, item 6a (part b): the generic stalk of `G^∨` is the dual representation
* `S4.Def_RP_MomentB_Mo1`: S4-MomentB, item 6a (part c1): `|(End (End G_η̄))_{π₁}| ≤ |(((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)_η̄)_{π₁}|`
* `S4.Def_RP_MomentB_Pz0`: S4-MomentB, item 6b (B6, characteristic 2): `H^k_c` of the plane `Z₀ = {(a,a,b,b)}`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupB_Rpf =====
section

/-!
# S4-EtCup-B, file 40: the relative degree-1 duality at a closed point

* `FibAt K Λ c gS F G x`: a rational point `σ` of `S` over `x`, a cartesian square from `A1.cpt K` to `c` over `σ`, and `W∞` for
  the two fibres of `F`, `G`;
* `cPair_sq_bijective`: the generic transport (base change of a pairing through isomorphisms);
* **`bijective_cPair_cupGen`**: the stalk pairing of the relative cup product at `x` is perfect.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.EtMV

/-- Perfectness of `(b₁ ⊗ b₂) ≫ ν` from that of `ν`, for isomorphisms `b₁`, `b₂`. -/
theorem cPair_tensorHom_bijective {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (s : GeomPt Y) {A A' B B' T : EtSh Λ Y}
    (b₁ : A ⟶ A') (b₂ : B ⟶ B') [IsIso b₁] [IsIso b₂] (ν : A' ⊗ B' ⟶ T) (h : Function.Bijective (cPair s ν)) :
    Function.Bijective (cPair s ((b₁ ⊗ₘ b₂) ≫ ν)) := by
  let e1 : stkM s A ≃ₗ[Λ] stkM s A' := ((s.stalkF Λ).mapIso (asIso b₁)).toLinearEquiv
  let e2 : stkM s B ≃ₗ[Λ] stkM s B' := ((s.stalkF Λ).mapIso (asIso b₂)).toLinearEquiv
  have h3 : (cPair s ((b₁ ⊗ₘ b₂) ≫ ν) : _ → _) = (LinearEquiv.arrowCongr e2.symm (LinearEquiv.refl Λ _)) ∘ cPair s ν ∘ e1 := by
    funext a
    refine LinearMap.ext fun b => (cPair_tensorHom s b₁ b₂ ν a b).trans ?_
    simp only [Function.comp_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, LinearEquiv.refl_apply]
    rfl
  rw [h3]
  exact (LinearEquiv.bijective _).comp (h.comp e1.bijective)

/-- **Transport of perfectness along a base change square** of pairings. -/
theorem cPair_sq_bijective {Λ : Type} [CommRing Λ] {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}}
    (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (k : X ⟶ S) [LocallyOfFiniteType (k ≫ gS)] (y : X)
    (hy : IsClosed ({y} : Set X)) {A B T : EtSh Λ S} (φ : A ⊗ B ⟶ T) {A' B' T' : EtSh Λ X} (b₁ : (pull k Λ).obj A ⟶ A')
    (b₂ : (pull k Λ).obj B ⟶ B') [IsIso b₁] [IsIso b₂] (θ : (pull k Λ).obj T ⟶ T') [IsIso θ] (ν : A' ⊗ B' ⟶ T')
    (h : (pullTensMap Λ k A B ≫ (b₁ ⊗ₘ b₂)) ≫ ν = (pull k Λ).map φ ≫ θ) (hν : Function.Bijective (cPair (geomPtAt y) ν)) :
    Function.Bijective (cPair (geomPtAt (k y)) φ) := by
  have h1 : (b₁ ⊗ₘ b₂) ≫ ν = (inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) ≫ θ := by
    rw [Category.assoc, ← h, Category.assoc, IsIso.inv_hom_id_assoc]
  have h2 := cPair_tensorHom_bijective (geomPtAt y) b₁ b₂ ν hν
  rw [h1] at h2
  let eA : stkM (geomPtAt y) ((pull k Λ).obj A) ≃ₗ[Λ] stkM (geomPtAt (k y)) A :=
    (stalkPullClosedIso Λ gS k y hy A).toLinearEquiv
  let eB : stkM (geomPtAt y) ((pull k Λ).obj B) ≃ₗ[Λ] stkM (geomPtAt (k y)) B :=
    (stalkPullClosedIso Λ gS k y hy B).toLinearEquiv
  let eT : stkM (geomPtAt y) ((pull k Λ).obj T) ≃ₗ[Λ] stkM (geomPtAt (k y)) T :=
    (stalkPullClosedIso Λ gS k y hy T).toLinearEquiv
  let et : stkM (geomPtAt y) ((pull k Λ).obj T) ≃ₗ[Λ] stkM (geomPtAt y) T' :=
    (((geomPtAt y).stalkF Λ).mapIso (asIso θ)).toLinearEquiv
  have key : ∀ a b, cPair (geomPtAt (k y)) φ a b =
      eT (et.symm (cPair (geomPtAt y) ((inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) ≫ θ) (eA.symm a) (eB.symm b))) :=
    fun a b => by
    have e1 : cPair (geomPtAt y) ((inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) ≫ θ) (eA.symm a) (eB.symm b) =
        et (cPair (geomPtAt y) (inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) (eA.symm a) (eB.symm b)) :=
      cPair_comp (geomPtAt y) _ θ _ _
    rw [e1, LinearEquiv.symm_apply_apply]
    refine Eq.trans ?_ (cPair_pull_closed gS k y hy φ (eA.symm a) (eB.symm b)).symm
    exact congrArg₂ (fun u v => cPair (geomPtAt (k y)) φ u v) (eA.apply_symm_apply a).symm (eB.apply_symm_apply b).symm
  have h3 : (cPair (geomPtAt (k y)) φ : _ → _) = (LinearEquiv.arrowCongr eB (et.symm.trans eT)) ∘
      cPair (geomPtAt y) ((inv (pullTensMap Λ k A B) ≫ (pull k Λ).map φ) ≫ θ) ∘ eA.symm := by
    funext a
    refine LinearMap.ext fun b => (key a b).trans ?_
    simp [LinearEquiv.arrowCongr_apply]
  rw [h3]
  exact (LinearEquiv.bijective _).comp (h2.comp eA.symm.bijective)

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Rpg =====
section

/-!
# S4-EtCup-B, file 41: the relative degree-1 duality at a closed point

* `FibAt K Λ gS c F G x`: a rational point `σ` of `S` over `x`, a cartesian square from `A1.cpt K` to `c` over `σ`, and `W∞`
  for the two fibres of `F`, `G`;
* `a1Hyp_fib`: the fibre of a sheaf satisfies `A1Hyp`;
* **`bijective_cPair_cupGen`**: the stalk pairing of the relative cup product at `x` is perfect.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.EtMV

/-- A rational fibre of `c` that is the line `A¹`, with `W∞` for the fibres of `F` and `G`. -/
structure FibAt (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] {S : Scheme.{0}}
    (gS : S ⟶ Spec (CommRingCat.of K)) {X : Scheme.{0}} {f : X ⟶ S} (c : Cpt f) (F G : EtSh Λ X) (x : S) where
  σ : Spec (CommRingCat.of K) ⟶ S
  hσ : σ ≫ gS = 𝟙 _
  pt : ∀ y, σ y = x
  q : CptSq (A1.cpt K) c σ
  hP : IsPullback q.gP (A1.cpt K).fbar c.fbar σ
  wF : EtH2W.WInf K ((pull q.gX Λ).obj F)
  wG : EtH2W.WInf K ((pull q.gX Λ).obj G)

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X]
  [LocallyOfFiniteType (f ≫ gS)] (c : Cpt f) (hc : C2.IsTower K gS c.fbar)

theorem gX_comp {σ : Spec (CommRingCat.of K) ⟶ S} (hσ : σ ≫ gS = 𝟙 _) (q : CptSq (A1.cpt K) c σ) :
    q.gX ≫ f ≫ gS = A1.toSpecK K := by
  have h : q.gX ≫ f = A1.toSpecK K ≫ σ := by
    have h1 : q.gX ≫ c.j ≫ c.i ≫ c.fbar = (A1.cpt K).j ≫ (A1.cpt K).i ≫ (A1.cpt K).fbar ≫ σ := by
      rw [q.hf, reassoc_of% q.pbj.w, reassoc_of% q.pbi.w]
    rw [c.comm] at h1
    have h2 := congrArg (fun t => t ≫ σ) (A1.cpt K).comm
    simp only [Category.assoc] at h2
    exact h1.trans h2
  rw [← Category.assoc, h, Category.assoc, hσ, Category.comp_id]

include p hl hΛ hc in
/-- The fibre of `F` satisfies the hypotheses of ABS-PERF. -/
theorem a1Hyp_fib {σ : Spec (CommRingCat.of K) ⟶ S} (hσ : σ ≫ gS = 𝟙 _) (q : CptSq (A1.cpt K) c σ)
    (hP : IsPullback q.gP (A1.cpt K).fbar c.fbar σ) {F : EtSh Λ X} (hF : IsLisseProj Λ F) (hf : FreeClosedStalks Λ F)
    (hv : ∀ n : ℕ, n ≠ 1 → IsZero ((c.Rshriek Λ n).obj F)) (hR : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F))
    (hW : EtH2W.WInf K ((pull q.gX Λ).obj F)) : A1Hyp K Λ ((pull q.gX Λ).obj F) := by
  have h1 : LocallyOfFiniteType (σ ≫ gS) := by rw [hσ]; infer_instance
  have h2 : LocallyOfFiniteType (q.gX ≫ f ≫ gS) := by rw [gX_comp K gS c hσ q]; infer_instance
  exact ⟨hF.pull q.gX, freeClosedStalks_pull (f ≫ gS) q.gX hf, hW,
    fun n hn => isZero_bc K Λ p l hl m hΛ gS q hc hP n F (hv n hn), free_bc K Λ p l hl m hΛ gS q hc hP 1 F hR⟩

include Fq hlp hm in
/-- **The relative cup product is perfect on the stalk at a closed point with fibre `A¹`.** -/
theorem bijective_cPair_cupGen {F G : EtSh Λ X} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G) (H : KunHyp Λ c F G)
    (H' : KunHyp Λ c G F) {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) [Mono tr] (eT : T ≅ unitSh Λ S)
    (e : F ⊗ G ⟶ unitSh Λ X) (he : IsIso (curry e)) (x : S) (d : FibAt K Λ gS c F G x) :
    Function.Bijective (cPair (geomPtAt x) (cupGen K Λ p l hl m hΛ gS c hc tr F G H.van H.free H.freeR e)) := by
  obtain ⟨σ, hσ, pt, q, hP, wF, wG⟩ := d
  have h1 : LocallyOfFiniteType (σ ≫ gS) := by rw [hσ]; infer_instance
  have h2 : LocallyOfFiniteType (q.gX ≫ f ≫ gS) := by rw [gX_comp K gS c hσ q]; infer_instance
  have hM := a1Hyp_fib p K Λ l hl m hΛ gS c hc hσ q hP hF H'.freeR H.van H.free wF
  have hN := a1Hyp_fib p K Λ l hl m hΛ gS c hc hσ q hP hG H.freeR H'.van H'.free wG
  have i0 := isIso_bcS_of_pb K Λ p l hl m hΛ gS σ hc q hP 2 (unitSh Λ X)
  have i1 := isIso_bcS_of_pb K Λ p l hl m hΛ gS σ hc q hP 1 F
  have i2 := isIso_bcS_of_pb K Λ p l hl m hΛ gS σ hc q hP 1 G
  let u := (q.bcS Λ 2).app (unitSh Λ X) ≫ ((A1.cpt K).Rshriek Λ 2).map (pullUnit Λ q.gX).inv
  have i3 : IsIso u := inferInstance
  have i4 : Mono ((pull σ Λ).map tr) := inferInstance
  let tr' : ((A1.cpt K).Rshriek Λ 2).obj (unitSh Λ (A1 K)) ⟶ (pull σ Λ).obj T := inv u ≫ (pull σ Λ).map tr
  have i5 : Mono tr' := mono_comp _ _
  have htr : (pull σ Λ).map tr ≫ 𝟙 _ =
      (q.bcS Λ 2).app (unitSh Λ X) ≫ ((A1.cpt K).Rshriek Λ 2).map (pullUnit Λ q.gX).inv ≫ tr' := by
    rw [Category.comp_id, ← Category.assoc]
    exact (IsIso.hom_inv_id_assoc u _).symm
  have h := cupGen_bc K Λ p l hl m hΛ gS (𝟙 _) q hc (C2.isTower_A1 K) tr tr' (𝟙 _) htr F G H ⟨hM.van, hM.freeR, hN.free⟩
    (freeClosedStalks_pull gS σ H.free) e
  have hy : IsClosed ({specPt K} : Set ↥(Spec (CommRingCat.of K))) :=
    (Set.subsingleton_of_subsingleton (s := {specPt K})).isClosed
  have hν := bijective_cPair_cupGen_A1 p Fq K Λ l hl hlp m hm hΛ hM hN tr'
    ((pull σ Λ).mapIso eT ≪≫ (pullUnit Λ σ).symm) (pullPair Λ q.gX e) (isIso_curry_pullPair (f ≫ gS) q.gX hG e he)
    (specPt K)
  rw [← pt (specPt K)]
  exact cPair_sq_bijective gS σ (specPt K) hy _ _ _ _ _ h hν

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Fov =====
section

/-!
# S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line

* `secPt`: the section `Spec K ⟶ S` of a `K`-rational geometric point; `fibSec_eq_secL`: `EtOrth.fibSec` is its section square;
* `wInf_pair`: `W∞` through a perfect pairing of locally free sheaves;
* **`fibAt_over`**: `FibAt` for `A1.cptOver K gS` from `W∞` of the fibres of one sheaf and a perfect pairing;
* **`fibAt_cU`**: the same for S4-EtCup-A's `cU K gS ι` (`ι` an isomorphism, the case in which every fibre is `A¹`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth Polynomial

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

section Sec

variable (s : GeomPt S) [IsIso (s.pt ≫ gS)]

/-- The section of `gS` at a `K`-rational geometric point. -/
def secPt : Spec (CommRingCat.of K) ⟶ S := inv (s.pt ≫ gS) ≫ s.pt

omit [IsAlgClosed K] in
theorem secPt_comp : secPt K gS s ≫ gS = 𝟙 _ := by
  rw [secPt, Category.assoc, IsIso.inv_hom_id]

omit [IsAlgClosed K] in
/-- The section has the center of `s` as its value. -/
theorem secPt_apply (y : Spec (CommRingCat.of K)) : secPt K gS s y = s.center := by
  rw [secPt, Scheme.Hom.comp_apply]
  exact congrArg (fun b => s.pt b) (Subsingleton.elim _ _)

omit [IsAlgClosed K] in
/-- `EtOrth.fibSec` is the section `A¹_K ⟶ A¹_S` over `secPt`. -/
theorem fibSec_eq_secL : fibSec K gS s = EtCupA.secL gS (secPt K gS s) (secPt_comp K gS s) (A1.toSpecK K) := by
  have h1 := fibSec_fst K gS s
  have h2 := fibSec_snd K gS s
  apply pullback.hom_ext
  · rw [h1, EtCupA.secL_fst]
  · rw [EtCupA.secL_snd, h2, secPt, ← Category.assoc (A1.toSpecK K)]
    congr 1
    rw [IsIso.eq_comp_inv, ← Category.assoc, ← h2, Category.assoc, ← pullback.condition, ← Category.assoc, h1,
      Category.id_comp]

end Sec

theorem wInf_congr {X : Scheme.{0}} {F : EtSh Λ X} {k k' : A1 K ⟶ X} (h : k = k')
    (hW : EtH2W.WInf K ((pull k Λ).obj F)) : EtH2W.WInf K ((pull k' Λ).obj F) := by
  subst h; exact hW

variable [Finite Λ] [LocallyOfFiniteType gS]

/-- **`FibAt` for the relative line** at a closed point. -/
theorem fibAt_over {F G : EtSh Λ (pullback (A1.toSpecK K) gS)} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G)
    (e : F ⊗ G ⟶ unitSh Λ (pullback (A1.toSpecK K) gS)) (he : IsIso (curry e))
    (hfib : ∀ (s : GeomPt S) [IsIso (s.pt ≫ gS)], EtH2W.WInf K ((pull (fibSec K gS s) Λ).obj F))
    (x : S) (hx : IsClosed ({x} : Set S)) : Nonempty (FibAt K Λ gS (A1.cptOver K gS) F G x) := by
  have h1 : IsIso ((geomPtAt x).pt ≫ gS) := isIso_geomPtAt gS x hx
  let σ := secPt K gS (geomPtAt x)
  have hσ : σ ≫ gS = 𝟙 _ := secPt_comp K gS (geomPtAt x)
  let k := EtCupA.secL gS σ hσ (A1.toSpecK K)
  have hW : EtH2W.WInf K ((pull k Λ).obj F) :=
    wInf_congr K Λ (fibSec_eq_secL K gS (geomPtAt x)) (hfib (geomPtAt x))
  have h2 : LocallyOfFiniteType (k ≫ pullback.snd (A1.toSpecK K) gS ≫ gS) := by
    rw [← Category.assoc, EtCupA.secL_snd, Category.assoc, hσ, Category.comp_id]; infer_instance
  exact ⟨⟨σ, hσ, fun y => (secPt_apply K gS (geomPtAt x) y).trans (center_geomPtAt x), secSq gS σ hσ (A1.cpt K),
    isPb_secL_base gS σ hσ (A1.cpt K).fbar, hW,
    wInf_pair K Λ (hF.pull k) (hG.pull k) (pullPair Λ k e)
      (isIso_curry_pullPair (pullback.snd (A1.toSpecK K) gS ≫ gS) k hG e he) hW⟩⟩

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Fwi =====
section

/-!
# S4-EtCup-B, file 46a: the data of the relative line `pr : A¹_S ⟶ S`

* `FibWInf`: `W∞` on every `K`-rational fibre; `fibWInf_pair`: it passes through a perfect pairing;
* `trOver`: the trace `R² pr_! Λ ≅ Λ(-1)` (an isomorphism);
* `kunHyp_over`: `KunHyp` from `W∞` of the fibres and freeness of `R¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Tr

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

/-- **The trace `R² pr_! Λ ⟶ Λ(-1)`** of the relative line. -/
def trOver : ((A1.cptOver K gS).Rshriek Λ 2).obj (unitSh Λ (pullback (A1.toSpecK K) gS)) ⟶ tw K Λ (l ^ m) S (-1) :=
  ((A1.cptOver K gS).Rshriek Λ 2).map (twTrivL K Λ l hl m hΛ (pullback (A1.toSpecK K) gS) 1).inv ≫
    (A1.rTr K Λ p l hl m hΛ gS).hom ≫ (twTrivL K Λ l hl m hΛ S (-1)).inv

instance isIso_trOver : IsIso (trOver K Λ p l hl m hΛ gS) := by
  unfold trOver
  infer_instance

end Tr

section Main

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ)
  [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}}
  [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

omit [CharP Fq p] [DecidableEq (RatFunc Fq)] [Module.Injective Λ Λ] [Fact p.Prime] in
include Fq p l hl m hΛ in
/-- `KunHyp` for the relative line. -/
theorem kunHyp_over {F G : EtSh Λ (pullback (A1.toSpecK K) gS)} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G)
    (hW : FibWInf K gS F) (hR : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj F)) :
    KunHyp Λ (A1.cptOver K gS) F G :=
  ⟨fun q hq => van_over_of_wInf Fq K Λ l hl m hΛ p gS hF.isLisse hW q hq, hR, freeClosed_of_proj hG⟩

end Main

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_A4n =====
section

/-!
# S4-EtCup-B, file 42: the relative duality A4

* **`isIso_curry_cupGen`**: for `F`, `G` lisse with a perfect pairing `e : F ⊗ G ⟶ Λ`, `R¹f_!` in degree 1 with free stalks,
  `R¹f_!F` lisse and every closed fibre `A¹` with `W∞`, the adjoint `R¹f_!G ⟶ Hom(R¹f_!F, T)` of the cup product is an
  isomorphism (any mono trace `R²f_!Λ ⟶ T ≅ Λ`);
* **`isIso_a4G`**: the case `G = F^∨`, i.e. `EtCupA.a4G` is an isomorphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.EtMV

/-- Generic A4: `curry (swap ≫ φ)` is an isomorphism for a pairing `φ` perfect on closed stalks. -/
theorem isIso_curry_swap_of_bij {Λ : Type} [CommRing Λ] [Finite Λ] {K : Type} [Field K] {S : Scheme.{0}}
    (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] {A B T : EtSh Λ S} (hA : IsLisse Λ A)
    (hB : FreeClosedStalks Λ B) (eT : T ≅ unitSh Λ S) (φ : A ⊗ B ⟶ T)
    (h : ∀ x : S, IsClosed ({x} : Set S) → Function.Bijective (cPair (geomPtAt x) φ)) :
    IsIso (curry ((tensSwap B A).hom ≫ φ)) := by
  refine isIso_curry_lisse gS hA _ fun x hx => ?_
  have b1 : Module.Free Λ (stkM (geomPtAt x) B) := (hB x hx).1
  have b2 : Module.Finite Λ (stkM (geomPtAt x) B) := (hB x hx).2
  let eD : stkM (geomPtAt x) T ≃ₗ[Λ] Λ := (((geomPtAt x).stalkF Λ).mapIso eT).toLinearEquiv.trans (unitStk (geomPtAt x))
  rw [cPair_swap]
  exact flip_bijective (A := stkM (geomPtAt x) A) (B := stkM (geomPtAt x) B) (cPair (geomPtAt x) φ) eD (h x hx)

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X]
  [LocallyOfFiniteType (f ≫ gS)] (c : Cpt f) (hc : C2.IsTower K gS c.fbar)

include Fq hlp hm in
/-- **A4, general pairing.** -/
theorem isIso_curry_cupGen {F G : EtSh Λ X} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G) (H : KunHyp Λ c F G)
    (H' : KunHyp Λ c G F) (hL : IsLisse Λ ((c.Rshriek Λ 1).obj F)) {T : EtSh Λ S}
    (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) [Mono tr] (eT : T ≅ unitSh Λ S) (e : F ⊗ G ⟶ unitSh Λ X)
    (he : IsIso (curry e)) (d : ∀ x : S, IsClosed ({x} : Set S) → Nonempty (FibAt K Λ gS c F G x)) :
    IsIso (curry ((tensSwap ((c.Rshriek Λ 1).obj G) ((c.Rshriek Λ 1).obj F)).hom ≫
      cupGen K Λ p l hl m hΛ gS c hc tr F G H.van H.free H.freeR e)) :=
  isIso_curry_swap_of_bij gS hL H'.free eT _ fun x hx =>
    bijective_cPair_cupGen p Fq K Λ l hl hlp m hm hΛ gS c hc hF hG H H' tr eT e he x (d x hx).some

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_A4g =====
section

/-!
# S4-EtCup-B, file 46b: the relative duality A4 as an isomorphism, general tower compactification

* `a4Gen`: the adjoint map `R¹f_!G ⟶ Hom(R¹f_!F, T)` of a pairing `e : F ⊗ G ⟶ Λ`; `isIso_a4Gen`;
* **`dualGen`**: the isomorphism `R¹f_!G ≅ Hom(R¹f_!F, T)`;
* `homTwIso`: `Hom(A, Λ(-1)) ≅ A^∨` through the trivialisation `twTrivL` (the geometric form).

Stated over variables `f`, `c`: definitions over the concrete `pullback (A1.toSpecK K) gS` make the kernel compare two spellings of its
`HasPullback` proof at every use.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi

section Tw

end Tw

section Def

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)] (c : Cpt f)
  (hc : C2.IsTower K gS c.fbar) {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T)

/-- **The adjoint (A4) map** `R¹f_!G ⟶ Hom(R¹f_!F, T)` of a pairing `e : F ⊗ G ⟶ Λ`. -/
def a4Gen {F G : EtSh Λ X} (H : KunHyp Λ c F G) (e : F ⊗ G ⟶ unitSh Λ X) :
    (c.Rshriek Λ 1).obj G ⟶ homSh ((c.Rshriek Λ 1).obj F) T :=
  curry ((tensSwap ((c.Rshriek Λ 1).obj G) ((c.Rshriek Λ 1).obj F)).hom ≫
    cupGen K Λ p l hl m hΛ gS c hc tr F G H.van H.free H.freeR e)

end Def

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X]
  [LocallyOfFiniteType (f ≫ gS)] (c : Cpt f) (hc : C2.IsTower K gS c.fbar)

include Fq hlp hm in
/-- **A4, general pairing** (`isIso_curry_cupGen` for `a4Gen`). -/
theorem isIso_a4Gen {F G : EtSh Λ X} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G) (H : KunHyp Λ c F G)
    (H' : KunHyp Λ c G F) (hL : IsLisse Λ ((c.Rshriek Λ 1).obj F)) {T : EtSh Λ S}
    (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (htr : Mono tr) (eT : T ≅ unitSh Λ S) (e : F ⊗ G ⟶ unitSh Λ X)
    (he : IsIso (curry e)) (d : ∀ x : S, IsClosed ({x} : Set S) → Nonempty (FibAt K Λ gS c F G x)) :
    IsIso (a4Gen K Λ p l hl m hΛ gS c hc tr H e) :=
  isIso_curry_cupGen p Fq K Λ l hl hlp m hm hΛ gS c hc hF hG H H' hL tr eT e he d

/-- **The duality isomorphism** `R¹f_!G ≅ Hom(R¹f_!F, T)`. -/
def dualGen {F G : EtSh Λ X} (H : KunHyp Λ c F G) {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T)
    (e : F ⊗ G ⟶ unitSh Λ X) (h : IsIso (a4Gen K Λ p l hl m hΛ gS c hc tr H e)) :
    (c.Rshriek Λ 1).obj G ≅ homSh ((c.Rshriek Λ 1).obj F) T :=
  @asIso _ _ _ _ (a4Gen K Λ p l hl m hΛ gS c hc tr H e) h

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_A4o =====
section

/-!
# S4-EtCup-B, file 46: A4 for the relative line `pr : A¹_S ⟶ S`

* **`isIso_a4Over`**: `a4Gen : R¹ pr_! G ⟶ Hom(R¹ pr_! F, Λ(-1))` is an isomorphism for a perfect pairing `e : F ⊗ G ⟶ Λ`;
* **`relDual`**: the isomorphism `R¹ pr_! G ≅ Hom(R¹ pr_! F, Λ(-1))` (the consumers' form).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Main

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ)
  [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}}
  [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include Fq hlp hm in
/-- **A4 for the relative line, general pairing**: `a4Gen : R¹ pr_! G ⟶ Hom(R¹ pr_! F, Λ(-1))` is an isomorphism. -/
theorem isIso_a4Over {F G : EtSh Λ (pullback (A1.toSpecK K) gS)} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G)
    (e : F ⊗ G ⟶ unitSh Λ (pullback (A1.toSpecK K) gS)) (he : IsIso (curry e)) (hW : FibWInf K gS F)
    (hRF : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj F))
    (hRG : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj G))
    (hL : IsLisse Λ (((A1.cptOver K gS).Rshriek Λ 1).obj F)) :
    IsIso (a4Gen K Λ p l hl m hΛ gS (A1.cptOver K gS) (C2.isTower_A1Over K gS) (trOver K Λ p l hl m hΛ gS)
      (kunHyp_over p Fq K Λ l hl m hΛ gS hF hG hW hRF) e) :=
  isIso_a4Gen p Fq K Λ l hl hlp m hm hΛ gS (A1.cptOver K gS) (C2.isTower_A1Over K gS) hF hG
    (kunHyp_over p Fq K Λ l hl m hΛ gS hF hG hW hRF)
    (kunHyp_over p Fq K Λ l hl m hΛ gS hG hF (fibWInf_pair K Λ gS hF hG e he hW) hRG) hL (trOver K Λ p l hl m hΛ gS)
    inferInstance (twTrivL K Λ l hl m hΛ S (-1)) e he fun x hx => fibAt_over K Λ gS hF hG e he hW x hx

/-! `isIso_a4Over` takes atomic arguments only: a nested proof with compound arguments would be abstracted from the definition below
and checked a second time (10 s). -/

end Main

end RamanujanPetersson.EtCupB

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

variable {X₁ X₂ B T T' : Scheme.{u}} {f₁ : X₁ ⟶ B} {f₂ : X₂ ⟶ B} (c₁ : Cpt f₁) (c₂ : Cpt f₂)

/-- Squares of maps into a product and into the closure of its product compactification. -/
theorem prod_square (u : T ⟶ T') (a : T ⟶ X₁) (b : T ⟶ X₂) (w : a ≫ f₁ = b ≫ f₂) (a' : T' ⟶ c₁.Z)
    (b' : T' ⟶ c₂.Z) (w' : a' ≫ c₁.i ≫ c₁.fbar = b' ≫ c₂.i ≫ c₂.fbar) (ha : a ≫ c₁.j = u ≫ a')
    (hb : b ≫ c₂.j = u ≫ b') :
    (pullback.lift a b w : T ⟶ pullback f₁ f₂) ≫ (c₁.prod c₂).j =
      u ≫ (pullback.lift a' b' w' : T' ⟶ (c₁.prod c₂).Z) := by
  dsimp only [Cpt.prod]
  apply pullback.hom_ext
  · simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ha]
  · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hb]

end Prod

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_MomentB_Ecj =====
section

/-!
# S4-MomentB, item 5 link (part 2): Galois acts on the stalk of `Hom(F, G)` by conjugation

* `cPair_evSh`: the stalk pairing of the sheaf evaluation `evSh` is the stalk evaluation `cEv`;
* **`cEv_galRep`**: `cEv (σ y) (σ c) = σ (cEv y c)`;
* **`cEv_galRep_conj`**: `cEv (σ y) = σ ∘ cEv y ∘ σ⁻¹` on `Hom(F, G)`, in particular for `End F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtLpsi RamanujanPetersson.EtCupB
open RamanujanPetersson.EtArithB2T

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

/-- The stalk pairing of the evaluation `Hom(F, G) ⊗ F ⟶ G` is the stalk evaluation. -/
theorem cPair_evSh (s : GeomPt X) (F G : EtSh Λ X) : cPair s (evSh F G) = cEv s F G := by
  have h : tensPre Λ (homSh F G) F ≫ (evSh F G).hom = evPre F G := tensPre_evSh F G
  have h2 : stkPair s (evSh F G) = stkEv s F G := by
    rw [stkPair, stkEv]
    exact congrArg (fun t => inv (Functor.OplaxMonoidal.δ s.point.presheafFiber (homSh F G).obj F.obj) ≫ t)
      ((s.point.presheafFiber.map_comp _ _).symm.trans (congrArg s.point.presheafFiber.map h))
  rw [cPair, cEv, h2]

/-- **The stalk evaluation is Galois-equivariant.** -/
theorem cEv_galRep (x : X) (σ : Gal x) (F G : EtSh Λ X) (y : stalk Λ (homSh F G) x) (c : stalk Λ F x) :
    cEv (geomPtAt x) F G (galRep Λ (homSh F G) x σ y) (galRep Λ F x σ c) =
      galRep Λ G x σ (cEv (geomPtAt x) F G y c) := by
  rw [← cPair_evSh]
  exact cPair_galRep x σ (evSh F G) y c

/-- **Galois acts on `Hom(F, G)_x` by conjugation** through the stalk evaluation. -/
theorem cEv_galRep_conj (x : X) (σ : Gal x) (F G : EtSh Λ X) (y : stalk Λ (homSh F G) x) :
    cEv (geomPtAt x) F G (galRep Λ (homSh F G) x σ y) =
      galRep Λ G x σ ∘ₗ cEv (geomPtAt x) F G y ∘ₗ galRep Λ F x σ⁻¹ := by
  apply LinearMap.ext
  intro c
  have h := cEv_galRep x σ F G y (galRep Λ F x σ⁻¹ c)
  have hc : ∀ c' : stalk Λ F x, galRep Λ F x σ (galRep Λ F x σ⁻¹ c') = c' := fun c' => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  exact (congrArg (cEv (geomPtAt x) F G (galRep Λ (homSh F G) x σ y)) (hc c)).symm.trans h

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Fcj =====
section

/-!
# S4-MomentB, item 5 link (part 3): `π₁` acts on the generic stalk of `Hom(F, G)` by conjugation

**`cEv_fibRep_conj`**: for lisse `F`, `G`, `Hom(F, G)` on `Spec A`, the fibre representation of `Hom(F, G)`
is conjugation through the stalk evaluation `cEv`: `cEv (τ y) = τ ∘ cEv y ∘ τ⁻¹`
(`cEv_galRep_conj` and `fibRep_genToPi1`, `genToPi1` surjective).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCupB

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- **`π₁` acts on `Hom(F, G)_η̄` by conjugation** through `cEv`. -/
theorem cEv_fibRep_conj {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (hH : IsLisse Λ (homSh F G)) (τ : Pi1 A K) (y : stalk Λ (homSh F G) (genPt A)) :
    cEv (geomPtAt (genPt A)) F G (EssSurj.fibRep A K (homSh F G) hH τ y) =
      EssSurj.fibRep A K G hG τ ∘ₗ cEv (geomPtAt (genPt A)) F G y ∘ₗ EssSurj.fibRep A K F hF τ⁻¹ := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
  rw [← map_inv, EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1]
  exact cEv_galRep_conj (genPt A) σ F G y

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Ten =====
section

/-!
# S4-MomentB, item 6a (part a): the fibre representation of a tensor product

For lisse `P`, `Q`, `P ⊗ Q` on `Spec A`, the stalk identification `tensStalk` at the geometric
generic point intertwines `fibRep (P ⊗ Q)` with `fibRep P ⊗ fibRep Q`:
`tensGen` and `tensGen_fibRep`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- `(P ⊗ Q)_η̄ ≃ P_η̄ ⊗ Q_η̄` at the geometric generic point. -/
def tensGen (P Q : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ (P ⊗ Q) (genPt A) ≃ₗ[Λ] TensorProduct Λ (stalk Λ P (genPt A)) (stalk Λ Q (genPt A)) :=
  (EtLpsi.tensStalk (geomPtAt (genPt A)) P Q).toLinearEquiv

theorem tensGen_fibRep (P Q : EtSh Λ (Spec (CommRingCat.of A))) (hP : IsLisse Λ P)
    (hQ : IsLisse Λ Q) (hPQ : IsLisse Λ (P ⊗ Q)) (γ : Pi1 A K) (x : stalk Λ (P ⊗ Q) (genPt A)) :
    tensGen A P Q (EssSurj.fibRep A K (P ⊗ Q) hPQ γ x) =
      TensorProduct.map (EssSurj.fibRep A K P hP γ) (EssSurj.fibRep A K Q hQ γ) (tensGen A P Q x) := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A K γ
  rw [EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1, galRep_apply,
    galRep_apply, galRep_apply]
  exact EtLpsi.stalkAut_tensStalk_apply (geomPtAt (genPt A)) (galSpec_comp (genPt A) σ) P Q x

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Dul =====
section

/-!
# S4-MomentB, item 6a (part b): the generic stalk of `G^∨` is the dual representation

For `G` lisse-projective on `Spec A`, `cEv` (bijective, `cEv_dual_bijective`) and `unitStk`
identify `(G^∨)_η̄ ≃ Dual (G_η̄)`, and this carries `fibRep G^∨` to the dual representation of
`fibRep G` (`dualGen_fibRep`; `π₁` acts trivially on the unit stalk, `galRep_unitSh`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCupB
  RamanujanPetersson.EtCompact

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] [Finite Λ]

theorem fibRep_unit_gen (γ : Pi1 A K) :
    EssSurj.fibRep A K (unitSh Λ (Spec (CommRingCat.of A))) isLisse_unitSh γ = LinearMap.id := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A K γ
  rw [EssSurj.fibRep_genToPi1, galRep_unitSh]

/-- `(G^∨)_η̄ ≃ Dual (G_η̄)`. -/
def dualGen {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisseProj Λ G) :
    stalk Λ (dualSh G) (genPt A) ≃ₗ[Λ] Module.Dual Λ (stalk Λ G (genPt A)) :=
  (LinearEquiv.ofBijective (cEv (geomPtAt (genPt A)) G (unitSh Λ _))
    (cEv_dual_bijective hG _)).trans (LinearEquiv.congrRight (unitStk (geomPtAt (genPt A))))

theorem dualGen_apply {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisseProj Λ G)
    (y : stalk Λ (dualSh G) (genPt A)) (v : stalk Λ G (genPt A)) :
    dualGen A hG y v = unitStk (geomPtAt (genPt A)) (cEv (geomPtAt (genPt A)) G (unitSh Λ _) y v) :=
  rfl

theorem dualGen_fibRep {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisseProj Λ G)
    (hD : IsLisse Λ (dualSh G)) (γ : Pi1 A K) (y : stalk Λ (dualSh G) (genPt A)) :
    dualGen A hG (EssSurj.fibRep A K (dualSh G) hD γ y) =
      (EssSurj.fibRep A K G hG.isLisse).dual γ (dualGen A hG y) := by
  ext v
  rw [dualGen_apply, Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    dualGen_apply, cEv_fibRep_conj A K hG.isLisse isLisse_unitSh hD γ y, fibRep_unit_gen]
  rfl

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Mo1 =====
section

/-!
# S4-MomentB, item 6a (part c1): `|(End (End G_η̄))_{π₁}| ≤ |(((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)_η̄)_{π₁}|`

For `G`, `Ḡ` lisse-projective on `Spec A` with `Ḡ ≅ G^∨` (in the application `G = auxR`,
`Ḡ = auxRbar`, `EtCupB.auxDualU`), the generic stalk of `E' = ((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ` (the sheaf of
MomentA's `momentIso`) maps onto `End (End G_η̄)` equivariantly (`phiEE` after `tens3`, `piGen`),
so in a basis `b` of `G_η̄` with monodromy matrices `s`:
`|(End_Λ (Matrix d d Λ))_{π₁}| ≤ |(E'_η̄)_{π₁}|` (`card_coinvConj_le_moment`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Representation

theorem congr_map_intertwine {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (e : M ≃ₗ[R] P) (f : M →ₗ[R] M)
    (f' : P →ₗ[R] P) (h : ∀ m, e (f m) = f' (e m)) (g : N →ₗ[R] N) (y : TensorProduct R M N) :
    TensorProduct.congr e (LinearEquiv.refl R N) (TensorProduct.map f g y) =
      TensorProduct.map f' g (TensorProduct.congr e (LinearEquiv.refl R N) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] [Finite Λ]

/-- `Ḡ_η̄ ≃ Dual (G_η̄)` through `Ḡ ≅ G^∨`. -/
def piGen {G Gb : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisseProj Λ G) (eb : Gb ≅ dualSh G) :
    stalk Λ Gb (genPt A) ≃ₗ[Λ] Module.Dual Λ (stalk Λ G (genPt A)) :=
  (((geomPtAt (genPt A)).stalkF Λ).mapIso eb).toLinearEquiv.trans (dualGen A hG)

theorem piGen_fibRep {G Gb : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisseProj Λ G)
    (hGb : IsLisseProj Λ Gb) (eb : Gb ≅ dualSh G) (γ : Pi1 A K) (f : stalk Λ Gb (genPt A)) :
    piGen A hG eb (EssSurj.fibRep A K Gb hGb.isLisse γ f) =
      (EssSurj.fibRep A K G hG.isLisse).dual γ (piGen A hG eb f) := by
  have hn : (((geomPtAt (genPt A)).stalkF Λ).map eb.hom).hom (EssSurj.fibRep A K Gb hGb.isLisse γ f) =
      EssSurj.fibRep A K (dualSh G) hG.dual.isLisse γ
        ((((geomPtAt (genPt A)).stalkF Λ).map eb.hom).hom f) := by
    obtain ⟨σ, rfl⟩ := genToPi1_surjective A K γ
    rw [EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1]
    exact LinearMap.congr_fun (galRep_natural Λ eb.hom (genPt A) σ) f
  change dualGen A hG ((((geomPtAt (genPt A)).stalkF Λ).map eb.hom).hom _) =
    (EssSurj.fibRep A K G hG.isLisse).dual γ
      (dualGen A hG ((((geomPtAt (genPt A)).stalkF Λ).map eb.hom).hom f))
  rw [hn, dualGen_fibRep A K hG hG.dual.isLisse]

/-- `E'_η̄ ≃ ((G_η̄ ⊗ G_η̄) ⊗ Ḡ_η̄) ⊗ Ḡ_η̄`. -/
def tens3 (G Gb : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ (((G ⊗ G) ⊗ Gb) ⊗ Gb) (genPt A) ≃ₗ[Λ]
      TensorProduct Λ (TensorProduct Λ (TensorProduct Λ (stalk Λ G (genPt A)) (stalk Λ G (genPt A)))
        (stalk Λ Gb (genPt A))) (stalk Λ Gb (genPt A)) :=
  (tensGen A ((G ⊗ G) ⊗ Gb) Gb).trans (TensorProduct.congr ((tensGen A (G ⊗ G) Gb).trans
    (TensorProduct.congr (tensGen A G G) (LinearEquiv.refl Λ _))) (LinearEquiv.refl Λ _))

theorem tens3_fibRep {G Gb : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisseProj Λ G)
    (hGb : IsLisseProj Λ Gb) (γ : Pi1 A K) (x : stalk Λ (((G ⊗ G) ⊗ Gb) ⊗ Gb) (genPt A)) :
    tens3 A G Gb (EssSurj.fibRep A K (((G ⊗ G) ⊗ Gb) ⊗ Gb)
        (((hG.tens hG).tens hGb).tens hGb).isLisse γ x) =
      ((((EssSurj.fibRep A K G hG.isLisse).tprod (EssSurj.fibRep A K G hG.isLisse)).tprod
        (EssSurj.fibRep A K Gb hGb.isLisse)).tprod (EssSurj.fibRep A K Gb hGb.isLisse)) γ
        (tens3 A G Gb x) := by
  have h2 : ∀ m, (tensGen A G G) (EssSurj.fibRep A K (G ⊗ G) (hG.tens hG).isLisse γ m) =
      TensorProduct.map (EssSurj.fibRep A K G hG.isLisse γ) (EssSurj.fibRep A K G hG.isLisse γ)
        (tensGen A G G m) := tensGen_fibRep A K G G _ _ _ γ
  have h1 : ∀ m, ((tensGen A (G ⊗ G) Gb).trans
      (TensorProduct.congr (tensGen A G G) (LinearEquiv.refl Λ _)))
        (EssSurj.fibRep A K ((G ⊗ G) ⊗ Gb) ((hG.tens hG).tens hGb).isLisse γ m) =
      TensorProduct.map (TensorProduct.map (EssSurj.fibRep A K G hG.isLisse γ)
          (EssSurj.fibRep A K G hG.isLisse γ)) (EssSurj.fibRep A K Gb hGb.isLisse γ)
        (((tensGen A (G ⊗ G) Gb).trans
          (TensorProduct.congr (tensGen A G G) (LinearEquiv.refl Λ _))) m) := fun m => by
    rw [LinearEquiv.trans_apply, tensGen_fibRep A K (G ⊗ G) Gb (hG.tens hG).isLisse hGb.isLisse,
      congr_map_intertwine _ _ _ h2, LinearEquiv.trans_apply]
  rw [tens3, LinearEquiv.trans_apply, tensGen_fibRep A K ((G ⊗ G) ⊗ Gb) Gb
      ((hG.tens hG).tens hGb).isLisse hGb.isLisse, congr_map_intertwine _ _ _ h1,
    LinearEquiv.trans_apply]
  rfl

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Pz0 =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): `H^k_c` of the plane `Z₀ = {(a,a,b,b)}`

* `pushInvIso : e⁻¹_* H ≅ e^* H` for an isomorphism `e`;
* **`hcPlane0 : H^k_c(range sig0, W) ≃+ H^k_c(A², sig0^* W)`** (via `τ` and `hcSig` for `sig2`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.FourierB RamanujanPetersson.Lisse2D RamanujanPetersson.EtPBC.C1

universe u

/-- `e⁻¹_* H ≅ e^* H` for an isomorphism of schemes `e`. -/
def pushInvIso {Λ : Type u} [CommRing Λ] {W W' : Scheme.{u}} (e : W ≅ W') (H : EtSh Λ W') :
    (push e.inv Λ).obj H ≅ (pull e.hom Λ).obj H :=
  (push e.inv Λ).mapIso (((pullIdIso (Λ := Λ) W').app H).symm ≪≫
      (pullCongr Λ e.inv_hom_id).symm.app H ≪≫ (pullCompIso Λ e.inv e.hom).app H) ≪≫
    pushPullIso e.inv ((pull e.hom Λ).obj H)

end RamanujanPetersson.MomentB

end

end


