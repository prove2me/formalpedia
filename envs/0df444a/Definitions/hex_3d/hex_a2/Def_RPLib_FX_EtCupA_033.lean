-- Prove2me | Definitions.hex_3d.hex_a2.Def_RPLib_FX_EtCupA_033
-- name    : RPLib_FX_EtCupA_033
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:42:45.128236+00:00
-- url     : https://prove2.me/theorems/3da2c165-a3f5-5451-830b-44b3d166f7fe
-- title:
--   The relative cup pairing of an open curve over a base, library file 033
-- statement:
--   File 033 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Gd`: S4-EtCup-A, STALK (G): **`dualCmp : k^*(F^∨) ⟶ (k^*F)^∨` is an isomorphism for `F` lisse**
--   * `S4.Def_RP_EtCupA_Ge`: S4-EtCup-A, STALK: the consumer form
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_ea.hex_33.Def_RPLib_FX_EtCupA_018
import Definitions.hex_38.hex_cd.Def_RPLib_FX_EtCupA_019

/-!
# The relative cup pairing of an open curve over a base, library file 033

Declarations of the formalization of the cup product pairing
R^1 f_! F tensor R^1 f_! (F^dual) -> Lambda(-1) for f : U -> S, U open in A^1 x S (cupRel: Kuenneth
isomorphism, restriction to the diagonal, evaluation, trace), of its adjoint map (a4map), of the absolute
pairing on the affine line (cupAbs) and of the compatibility of all the pieces with base change to a
rational point of S (cupRel_stalk_lisse),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth and Frobenius structure libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_Degen_* and
RPLib_FX_FourB_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupA_Gd`: S4-EtCup-A, STALK (G): **`dualCmp : k^*(F^∨) ⟶ (k^*F)^∨` is an isomorphism for `F` lisse**
* `S4.Def_RP_EtCupA_Ge`: S4-EtCup-A, STALK: the consumer form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Gd =====
section

/-!
# S4-EtCup-A, STALK (G): **`dualCmp : k^*(F^∨) ⟶ (k^*F)^∨` is an isomorphism for `F` lisse**

* `germ_ev_zero`: the evaluation of a section with zero germ has zero germ;
* `injective_dualCmp`: `dualCmp` is injective on stalks for `F` lisse (finite `Λ`);
* **`isIso_dualCmp`**: `dualCmp` is an isomorphism for `F` lisse with projective stalks (equal finite cardinalities).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtArithB2T RamanujanPetersson.EtArithP

variable {Λ : Type} [CommRing Λ]

variable {X' X : Scheme.{0}} (k : X' ⟶ X) {F : EtSh Λ X}

/-- **`dualCmp` is injective on stalks** for `F` lisse. -/
theorem injective_dualCmp [Finite Λ] (hF : IsLisse Λ F) (s : GeomPt X') :
    Function.Injective ((s.stalkF Λ).map (dualCmp Λ k F)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨W, a, x, hx⟩ := (s.map k).point.toPresheafFiber_jointly_surjective (P := (dualSh F).obj)
    (((pullStalkIso k Λ s).hom.app (dualSh F)).hom z)
  have hz1 : ((pullStalkIso k Λ s).inv.app (dualSh F)).hom
      (((s.map k).point.toPresheafFiber W a (dualSh F).obj).hom x) = z :=
    (congrArg (fun w => ((pullStalkIso k Λ s).inv.app (dualSh F)).hom w) hx).trans
      (ConcreteCategory.congr_hom ((pullStalkIso k Λ s).hom_inv_id_app (dualSh F)) z)
  obtain ⟨V, f, b, hb, h0⟩ := homOver_nondeg hF (s.map k) a (homShSec F (unitSh Λ X) W x) (by
    intro V f b hb c
    let y : (dualSh F).obj.obj (op V) := ((dualSh F).obj.map f.op).hom x
    have hy : ((pullStalkIso k Λ s).inv.app (dualSh F)).hom
        (((s.map k).point.toPresheafFiber V b (dualSh F).obj).hom y) = z := by
      rw [← hz1, ← hb]
      exact congrArg (fun w => ((pullStalkIso k Λ s).inv.app (dualSh F)).hom w)
        (EtArithP.germ_map (s.map k) (dualSh F).obj f b x)
    rw [pullStalkIso_inv_germ] at hy
    have h1 := germ_ev_zero ((pull k Λ).obj F) (unitSh Λ X') s ((fiberMapIso k s).hom.app V b)
      (((dualCmp Λ k F).hom.app (op ((etPull k).obj V))).hom
        ((((pullAdj k Λ).unit.app (dualSh F)).hom.app (op V)).hom y))
      ((((pullAdj k Λ).unit.app F).hom.app (op V)).hom c)
      ((stalkF_map_germ s (dualCmp Λ k F) _ _ _).symm.trans
        ((congrArg (fun w => ((s.stalkF Λ).map (dualCmp Λ k F)).hom w) hy).trans hz))
    rw [dualCmp_sec, ← stalkF_map_germ] at h1
    have i1 : Function.Injective ((s.stalkF Λ).map (pullUnit Λ k).inv).hom :=
      ((ConcreteCategory.isIso_iff_bijective ((s.stalkF Λ).map (pullUnit Λ k).inv)).1 inferInstance).1
    have h2 := i1 (h1.trans (map_zero _).symm)
    have h3 : ((pullStalkIso k Λ s).inv.app (unitSh Λ X)).hom (((s.map k).point.toPresheafFiber V b
        (unitSh Λ X).obj).hom (((evPre F (unitSh Λ X)).app (op V)).hom (y ⊗ₜ c))) = 0 := by
      rw [pullStalkIso_inv_germ]
      exact h2
    have i2 : Function.Injective ((pullStalkIso k Λ s).inv.app (unitSh Λ X)).hom :=
      ((ConcreteCategory.isIso_iff_bijective ((pullStalkIso k Λ s).inv.app (unitSh Λ X))).1 inferInstance).1
    have h4 := i2 (h3.trans (map_zero _).symm)
    rw [evPre_tmul, homShSec_map] at h4
    exact h4)
  have hx0 : ((dualSh F).obj.map f.op).hom x = 0 := by
    apply (homShSec F (unitSh Λ X) V).injective
    rw [homShSec_map, h0, map_zero]
  rw [← hz1, ← hb, ← EtArithP.germ_map, hx0, map_zero, map_zero]

/-- **`dualCmp : k^*(F^∨) ⟶ (k^*F)^∨` is an isomorphism** for `F` lisse with finite projective values. -/
theorem isIso_dualCmp [Finite Λ] (hF : IsLisseProj Λ F) : IsIso (dualCmp Λ k F) := by
  rw [isIso_iff_stalk]
  intro x
  let s := geomPtAt x
  obtain ⟨e1⟩ := hF.stalk_dual (s.map k)
  obtain ⟨e2⟩ := (hF.pull k).stalk_dual s
  have := finite_stalk hF.isLisse (s.map k)
  have hfin : Finite (Module.Dual Λ (((s.map k).stalkF Λ).obj F)) := DFunLike.finite _
  let E1 : (s.stalkF Λ).obj ((pull k Λ).obj (dualSh F)) ≃ₗ[Λ] Module.Dual Λ (((s.map k).stalkF Λ).obj F) :=
    ((pullStalkIso k Λ s).app (dualSh F) ≪≫ e1).toLinearEquiv
  let E2 : (s.stalkF Λ).obj (dualSh ((pull k Λ).obj F)) ≃ₗ[Λ] Module.Dual Λ (((s.map k).stalkF Λ).obj F) :=
    e2.toLinearEquiv.trans (LinearEquiv.dualMap ((pullStalkIso k Λ s).app F).symm.toLinearEquiv)
  have f2 : Finite ((s.stalkF Λ).obj (dualSh ((pull k Λ).obj F))) := Finite.of_equiv _ E2.symm.toEquiv
  have hc : Nat.card ((s.stalkF Λ).obj (dualSh ((pull k Λ).obj F))) ≤
      Nat.card ((s.stalkF Λ).obj ((pull k Λ).obj (dualSh F))) :=
    (Nat.card_congr (E2.trans E1.symm).toEquiv).le
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ((injective_dualCmp k hF.isLisse s).bijective_of_nat_card_le hc)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Ge =====
section

/-!
# S4-EtCup-A, STALK: the consumer form

For `F` lisse with finite projective values on `U ⊆ A^1 × S`, a section `σ : Spec K ⟶ S` of `gS` and the fibre
`k : A^1_K ⟶ U` over `σ`, with `q = stSq .. : CptSq (A1.cpt K) (cU K gS ι) σ` (its `gX` is `k`):
* `q.isoS : σ^* R^n f_! F ≅ H^n_c(A^1_K, k^*F)` and `q.dualIsoS : σ^* R^n f_!(F^∨) ≅ H^n_c(A^1_K, (k^*F)^∨)`
  (invertibility: `isIso_bcS_stSq`, `isIso_dualCmp`);
* **`cupRel_stalk_lisse`**: through these isomorphisms `σ^*(cupRel F)` is the absolute cup pairing `cupAbs (k^*F)`.

`isoS`, `dualIsoS` are stated for a general `CptSq`: a `def` at `stSq` would abstract the `HasPullback` proof inside
`cU K gS ι` into a `_proof_1` constant, and the kernel then unfolds the compositions of schemes (10 s per comparison).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A
  RamanujanPetersson.EtArithA

namespace CptSq

end CptSq

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}}
  (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
  (k : A1 K ⟶ U) (hk : secL gS σ hσ (A1.toSpecK K) = k ≫ ι)
variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS] [IsNoetherian U]
  [LocallyOfFiniteType ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS)]

include gS hσ hk in
/-- The dual of the fibre has free closed stalks. -/
theorem free_dual_fibre (F : EtSh Λ U) (hL : IsLisseProj Λ F) (hD : FreeClosedStalks Λ (dualSh F)) :
    FreeClosedStalks Λ (dualSh ((pull k Λ).obj F)) := by
  have h2 : LocallyOfFiniteType (k ≫ (ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS) := by
    rw [k_comp K gS ι σ hσ k hk]; infer_instance
  have := isIso_dualCmp k hL
  exact freeClosedStalks_of_iso (asIso (dualCmp Λ k F))
    (freeClosedStalks_pull ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS) k hD)

end RamanujanPetersson.EtCupA

end

end


