-- Prove2me | Definitions.hex_42.hex_8d.Def_RPLib_FX_EtCupB_018
-- name    : RPLib_FX_EtCupB_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:39:17.922509+00:00
-- url     : https://prove2.me/theorems/428d1e5e-a733-5c01-8580-c3075d1880f4
-- title:
--   Duality for the cup pairing on the affine line, library file 018
-- statement:
--   File 018 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtCupB_Res`: S4-EtCup-B, file 17 (step F, coherence 1): restrictions of maps between extensions by zero
--   * `S4.Def_RP_EtCupB_Key`: S4-EtCup-B, file 25 (step E, geometric 1): the transpose of `ext a ≫ keyIso⁻¹`
--   * `S4.Def_RP_EtCupB_Kmo`: S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism
--   * `S4.Def_RP_EtCupB_Thu`: S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_96.hex_e5.Def_RPLib_FX_EtCupB_001
import Definitions.hex_40.hex_43.Def_RPLib_FX_EtCupB_004
import Definitions.hex_21.hex_f6.Def_RPLib_FX_EtCupB_007
import Definitions.hex_63.hex_69.Def_RPLib_FX_EtCupB_008

/-!
# Duality for the cup pairing on the affine line, library file 018

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtCupB_Res`: S4-EtCup-B, file 17 (step F, coherence 1): restrictions of maps between extensions by zero
* `S4.Def_RP_EtCupB_Key`: S4-EtCup-B, file 25 (step E, geometric 1): the transpose of `ext a ≫ keyIso⁻¹`
* `S4.Def_RP_EtCupB_Kmo`: S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism
* `S4.Def_RP_EtCupB_Thu`: S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_InfC2 =====
section

/-!
# S4-EtH2-C phase T (InfC2): the tame step at `∞`

* `map_II_psiInf`: `ψ∞(II) = I∞` (`map_II_eq_inertP1`); `psiII : II →* I∞`, surjective and continuous;
* **`hT_inf`**: for `n ∈ II` with `ψ∞ n = 1` and every open `V ≤ Gal(η̄)`, some power `n ^ u` (`u` prime to `l`) is
  `v · π` with `v ∈ V`, `π ∈ Pw` (finite level `L`, `a = v_l |D_L|`, tame character `θ` of order `l ^ a` on `I∞`
  pulled back to `II`, `tame_pow_mem` at the level `L ⊔ L''` of `θ ∘ ψ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W Polynomial

section Psi

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

theorem continuous_psiII : Continuous (psiII k FK) :=
  ((continuous_psiInf k FK).comp continuous_subtype_val).subtype_mk _

end Psi

section Tame

end Tame

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin3 =====
section

/-!
# S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite

* `h1KFun : H1K → Π_s H¹(Γ ⊓ I s)` is injective (`h1KFun_injective`), so `H1K` is finite when `S` and the local
  `H¹` are (`finite_H1K_of`);
* `h1Pull`: along a continuous surjective compatible `f : A₁ →* A₂`, `H¹(A₂) ↪ H¹(A₁)` (`finite_H1_of_pull`);
* **`finite_H1K_A1`**: for `ρ` of `π₁(A¹)` with open kernel on a finite `M` (`Λ` killed by `l ^ m`, `l ≠ p`),
  `H1K ρ ⊤ (I∞)` is finite (pull back to `II` along `ψ∞`, `finite_H1II`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx Polynomial

section Gen

end Gen

section Pull

end Pull

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]

theorem continuous_psiIIb (b : {b : P1 k // b ∉ Set.range (chartA1 k)}) : Continuous (psiIIb k FK b) :=
  (continuous_subtype_val.comp (continuous_psiII k FK)).subtype_mk _

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_Res =====
section

/-!
# S4-EtCup-B, file 17 (step F, coherence 1): restrictions of maps between extensions by zero

For `e = j ≫ i : X ⟶ P` (`j` an open immersion):
* `rE j i e he G : e^* (i_* j_! G) ⟶ G` (`tauE` followed by the inverse unit), natural in `G`, an isomorphism when `i` is one;
* **`extW_rE`**, `extT_rE`: the restriction of `extW`, `extT q F v`;
* `extAdj_unit_rE`.
All statements are in unbundled variables (KERNEL RULE s16).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Alg

end Alg

variable {Λ : Type} [CommRing Λ]

section RE

end RE

section ExtW

end ExtW

section ExtT

end ExtT

theorem extAdj_unit_rE {K : Type} [Field K] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (e : X ⟶ c.P)
    (he : e = c.j ≫ c.i) (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP] [IsIso c.i]
    (G : EtSh Λ X) : (extAdj c gP e he).unit.app G ≫ rE c.j c.i e he G = 𝟙 ((𝟭 (EtSh Λ X)).obj G) := by
  have := isIso_lshU (Λ := Λ) c.j G
  exact unit_gen _ _ _ _ (rE_unit c.j c.i e he G) (extAdj_unit_tauE (Λ := Λ) c gP e he G)

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Key =====
section

/-!
# S4-EtCup-B, file 25 (step E, geometric 1): the transpose of `ext a ≫ keyIso⁻¹`

* `isIso_extW`;
* **`key_rE`**: `J^*(keyIso) ≫ rE` is the base change `bcF` along `φ₃ = extT (sqK c0 d) E (idE)`;
* **`unit_key`**: `unit ≫ J^*(ext a ≫ keyIso⁻¹) ≫ bcF 1 φ₃ = a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {Λ : Type} [CommRing Λ]

section Chi

variable {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **The transpose of `ext a ≫ keyIso⁻¹`.** -/
theorem unit_key [IsIso d.i] {K : Type} [Field K] (gP : d.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]
    (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x)) (q : ℕ)
    (E : EtSh Λ (pullback f0 g)) {N : EtSh Λ Y} (a : N ⟶ ((c0.baseChange g).Rshriek Λ q).obj E) :
    (extAdj d gP (d.j ≫ d.i) rfl).unit.app N ≫
      (pull (d.j ≫ d.i) Λ).map ((d.ext Λ).map a ≫ (keyIso c0 d gZ hP q E).inv) ≫
      bcF (push (pullback.snd c0.fbar d.fbar) Λ) (push (c0.baseChange g).fbar Λ) (pull (sqK c0 d).gP Λ)
        (pull (d.j ≫ d.i) Λ) (bcCell Λ (sqK c0 d).gP (d.j ≫ d.i) (pullback.snd c0.fbar d.fbar) (c0.baseChange g).fbar
          (sqK c0 d).hf) q (extT (sqK c0 d) E ((idE Λ (sqK c0 d).gX (sqK_gX c0 d)).hom.app E)) = a :=
  unitKey_alg (pull (d.j ≫ d.i) Λ) ((d.ext Λ).map a) (keyIso c0 d gZ hP q E) _
    (rE d.j d.i (d.j ≫ d.i) rfl N) (extAdj_unit_rE d (d.j ≫ d.i) rfl gP N)
    (rE d.j d.i (d.j ≫ d.i) rfl (((c0.baseChange g).Rshriek Λ q).obj E)) a
    (rE_nat d.j d.i (d.j ≫ d.i) rfl a) _ (key_rE c0 d gZ hP q E)

end Chi

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Kmo =====
section

/-!
# S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism

* `isIso_bcF_key`, **`unit_key_inv`**: `unit ≫ J^*(ext a ≫ keyIso⁻¹) ≫ bcF 1 1 = a ≫ R¹(φ₃⁻¹)`;
* `isIso_bcCell_key`: the cell of the key square is an isomorphism at every object;
* `ptNT`: `pullTensMap` as a natural transformation; `tensorRight_preservesEpi`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Alg

end Alg

variable {Λ : Type} [CommRing Λ]

section Chi

variable {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

variable [IsIso d.i] {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x)) (q : ℕ)
  (E : EtSh Λ (pullback f0 g))

/-- **The transpose of `ext a ≫ keyIso⁻¹`**, against the identity. -/
theorem unit_key_inv (gP : d.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP] {N : EtSh Λ Y}
    (a : N ⟶ ((c0.baseChange g).Rshriek Λ q).obj E) :
    (extAdj d gP (d.j ≫ d.i) rfl).unit.app N ≫
      (pull (d.j ≫ d.i) Λ).map ((d.ext Λ).map a ≫ (keyIso c0 d gZ hP q E).inv) ≫
        bcKey c0 d q (𝟙 ((pull (sqK c0 d).gP Λ).obj (((c0.prod d).ext Λ).obj E))) =
      a ≫ ((push (c0.baseChange g).fbar Λ).rightDerived q).map (inv (phi3 c0 d E)) := by
  have hw : ((push (c0.baseChange g).fbar Λ).rightDerived q).map (phi3 c0 d E) ≫
      ((push (c0.baseChange g).fbar Λ).rightDerived q).map (inv (phi3 c0 d E)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  have h := unitInv_alg ((extAdj d gP (d.j ≫ d.i) rfl).unit.app N ≫
      (pull (d.j ≫ d.i) Λ).map ((d.ext Λ).map a ≫ (keyIso c0 d gZ hP q E).inv)) _ _ _ hw _ (bcKey_phi3 c0 d q E) a
    ((Category.assoc _ _ _).trans (unit_key c0 d gP gZ hP q E a))
  exact (Category.assoc _ _ _).symm.trans h

end Chi

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Thu =====
section

/-!
# S4-EtCup-B, file 30a (steps E + F): the inputs of the map `θ` for a class `v = s ≫ dl`

`phiTot`, `hu_geo`, `mono_bcF_cc`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar) (F G : EtSh Λ X) (hG : FreeClosedStalks Λ G)

/-- The transposed class of `phiV v` through the key square and the two base change morphisms. -/
theorem hu_geo [IsIso c.i] (gZ : c.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : c.Z, IsClosed ({x} : Set c.Z) → x ∉ Set.range c.j → PBCGood Λ (prZ c c) (geomPtAt x))
    [(tensorRight G).PreservesHomology] [(tensorRight ((pull (c.baseChange f).fbar Λ).obj G)).PreservesHomology]
    [(tensorRight ((pull (c.baseChange f).fbar Λ).obj G)).PreservesMonomorphisms]
    [LocallyOfFiniteType (c.fbar ≫ gS)] {L : EtSh Λ S} (v : L ⟶ ((push c.fbar Λ).rightDerived 1).obj ((c.ext Λ).obj F)) :
    (extAdj c (c.fbar ≫ gS) (c.j ≫ c.i) rfl).unit.app (G ⊗ (pull f Λ).obj L) ≫
        (pull (c.j ≫ c.i) Λ).map ((c.ext Λ).map (phiV K Λ p l hl m hΛ gS c hc F G hG v) ≫
          (keyIso c c gZ hP 1 (boxT Λ F G)).inv) ≫
        bcF (push (prodPr c c) Λ) (push (c.baseChange f).fbar Λ) (pull (sqK c c).gP Λ) (pull (c.j ≫ c.i) Λ)
          (bcCell Λ (sqK c c).gP (c.j ≫ c.i) (prodPr c c) (c.baseChange f).fbar (sqK c c).hf) 1
          (𝟙 ((pull (sqK c c).gP Λ).obj (((c.prod c).ext Λ).obj (boxT Λ F G)))) =
      (tensSwap ((pull f Λ).obj L) G).symm.hom ≫ (tensorRight G).map ((pull f Λ).map v ≫
          bcF (push c.fbar Λ) (push (c.baseChange f).fbar Λ) (pull (CptSq.ofBC c f).gP Λ) (pull f Λ)
            (bcCell Λ (CptSq.ofBC c f).gP f c.fbar (c.baseChange f).fbar (CptSq.ofBC c f).hf) 1
            (extT (CptSq.ofBC c f) F (𝟙 ((pull (pullback.fst f f) Λ).obj F)))) ≫
        bcF (push (c.baseChange f).fbar Λ) (push (c.baseChange f).fbar Λ)
          (tensorRight ((pull (c.baseChange f).fbar Λ).obj G)) (tensorRight G) (projCell Λ (c.baseChange f).fbar G) 1
          ((kappaIso (c.baseChange f) ((c.baseChange f).fbar ≫ f ≫ gS) ((pull (pullback.fst f f) Λ).obj F) G).hom ≫
            inv (phi3 c c (boxT Λ F G))) :=
  (unit_key_inv c c gZ hP 1 (boxT Λ F G) (c.fbar ≫ gS) (phiV K Λ p l hl m hΛ gS c hc F G hG v)).trans
    (phiV_bcF K Λ p l hl m hΛ gS c hc F G hG v (inv (phi3 c c (boxT Λ F G))))

section Diag

end Diag

end RamanujanPetersson.EtCupB

end

end


