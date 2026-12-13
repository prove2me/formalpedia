-- Prove2me | Definitions.hex_82.hex_91.Def_RPLib_FX_EtCupA_051
-- name    : RPLib_FX_EtCupA_051
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:53:22.001249+00:00
-- url     : https://prove2.me/theorems/8291bdd3-837a-5fb9-a9b3-cb72472cc5ca
-- title:
--   The relative cup pairing of an open curve over a base, library file 051
-- statement:
--   File 051 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Ta`: S4-EtCup-A, STALK (T): identity squares and sections of base changes
--   * `S4.Def_RP_EtCupA_Te`: S4-EtCup-A, STALK (T): the traces under base change along a section
--   * `S4.Def_RP_EtCupA_Fc`: S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_0b.hex_17.Def_RPLib_FX_EtCupA_046
import Definitions.hex_59.hex_63.Def_RPLib_FX_EtCupA_048

/-!
# The relative cup pairing of an open curve over a base, library file 051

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

* `S4.Def_RP_EtCupA_Ta`: S4-EtCup-A, STALK (T): identity squares and sections of base changes
* `S4.Def_RP_EtCupA_Te`: S4-EtCup-A, STALK (T): the traces under base change along a section
* `S4.Def_RP_EtCupA_Fc`: S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Ta =====
section

/-!
# S4-EtCup-A, STALK (T): identity squares and sections of base changes

* `isIso_bcS_of_isIso`: `bcS` along isomorphisms is an isomorphism;
* **`bcS_one`**: `bcS` of an identity square is the identity constraint;
* `secL`, **`secSq`**: for a section `σ` of `gS : S ⟶ B`, the cartesian morphism `c ⟶ c.baseChange gS` over `σ`;
* **`secPaste`**: pasting a square over a section with a base change square gives the identity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

/-- **`bcS` of an identity square.** -/
theorem bcS_one {X B : Scheme.{0}} {f : X ⟶ B} {c : Cpt f} (q : CptSq c c (𝟙 B)) (hX : q.gX = 𝟙 X)
    (hZ : q.gZ = 𝟙 c.Z) (hP : q.gP = 𝟙 c.P) (n : ℕ) (F : EtSh Λ X) :
    (q.bcS Λ n).app F ≫ (c.Rshriek Λ n).map ((idE Λ q.gX hX).hom.app F) =
      (pullIdIso Λ B).hom.app ((c.Rshriek Λ n).obj F) := by
  have : IsIso q.gP := by rw [hP]; infer_instance
  have := isIso_bcS_of_isIso (Λ := Λ) q n F
  exact one_alg (pullIdIso Λ B) _ ((pullCompIso' Λ (𝟙 B) (𝟙 B) (𝟙 B) (Category.id_comp _).symm).hom.app _)
    (pullIdIso_left (𝟙 B) _)
    (bcS_paste_id q q q (Category.id_comp _).symm (by rw [hX, Category.id_comp]) (by rw [hZ, Category.id_comp])
      (by rw [hP, Category.id_comp]) hX hX hX n F)

/-- **Pasting over a section**: `q₁` over `gS`, `q₂` over a section `σ` of `gS`, with composite an identity square. -/
theorem secPaste {X P B S : Scheme.{0}} {f : X ⟶ B} {f' : P ⟶ S} {c : Cpt f} {c' : Cpt f'} {gS : S ⟶ B} {σ : B ⟶ S}
    (q₁ : CptSq c' c gS) (q₂ : CptSq c c' σ) (q : CptSq c c (𝟙 B)) (hσ : 𝟙 B = σ ≫ gS) (h1 : q.gX = 𝟙 X)
    (h2 : q.gZ = 𝟙 c.Z) (h3 : q.gP = 𝟙 c.P) (hX : q.gX = q₂.gX ≫ q₁.gX) (hZ : q.gZ = q₂.gZ ≫ q₁.gZ)
    (hP : q.gP = q₂.gP ≫ q₁.gP) (n : ℕ) (F : EtSh Λ X) :
    (pull σ Λ).map ((q₁.bcS Λ n).app F) ≫ (q₂.bcS Λ n).app ((pull q₁.gX Λ).obj F) ≫
        (c.Rshriek Λ n).map ((secId Λ q₂.gX q₁.gX (h1.symm.trans hX)).hom.app F) =
      (secId Λ σ gS hσ).hom.app ((c.Rshriek Λ n).obj F) := by
  rw [← secId_idE q₂.gX q₁.gX q.gX h1 hX F]
  exact secBc_alg (c.Rshriek Λ n) ((pullCompIso' Λ σ gS (𝟙 B) hσ).app ((c.Rshriek Λ n).obj F)) _ _
    ((q.bcS Λ n).app F) ((pullCompIso' Λ q₂.gX q₁.gX q.gX hX).app F)
    (CptSq.bcS_comp' q₁ q₂ q hσ hX hZ hP n F) _ _ (bcS_one q h1 h2 h3 n F)

section Sec

end Sec

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Te =====
section

/-!
# S4-EtCup-A, STALK (T): the traces under base change along a section

`σ` a section of `gS`, `q₁` over `gS`, `q₂` over `σ`, `q` an identity square (all variables); `rO` the trace of the big
compactification obtained from `r` by base change along `q₁`:

* `trO_sec`: `σ^* rO` is `r`;
* `trU_sec`: the same for the open compactification `openCpt c' ι`;
* **`trTw_sec`**: the same for the traces into `Λ(-1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPD2A

section Alg

end Alg

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

variable {X P B S U : Scheme.{0}} {f : X ⟶ B} {f' : P ⟶ S} {c : Cpt f} {c' : Cpt f'} {gS : S ⟶ B} {σ : B ⟶ S}
  (q₁ : CptSq c' c gS) (q₂ : CptSq c c' σ) (q : CptSq c c (𝟙 B)) (hσ : 𝟙 B = σ ≫ gS) (h1 : q.gX = 𝟙 X)
  (h2 : q.gZ = 𝟙 c.Z) (h3 : q.gP = 𝟙 c.P) (hX : q.gX = q₂.gX ≫ q₁.gX) (hZ : q.gZ = q₂.gZ ≫ q₁.gZ)
  (hP : q.gP = q₂.gP ≫ q₁.gP)

include hl hΛ hσ h1 h2 h3 hX hZ hP in
/-- **`σ^*` of the base changed trace is the trace.** -/
theorem trO_sec [IsIso ((q₁.bcS Λ 2).app (tw K Λ (l ^ m) X 1))]
    (r : (c.Rshriek Λ 2).obj (tw K Λ (l ^ m) X 1) ⟶ unitSh Λ B)
    (rO : (c'.Rshriek Λ 2).obj (tw K Λ (l ^ m) P 1) ⟶ unitSh Λ S)
    (hO : (q₁.bcS Λ 2).app (tw K Λ (l ^ m) X 1) ≫ (c'.Rshriek Λ 2).map (twPull K Λ (l ^ m) q₁.gX 1).hom ≫ rO =
      (pull gS Λ).map r ≫ (pullUnit Λ gS).inv) :
    (pull σ Λ).map rO ≫ (pullUnit Λ σ).inv =
      (q₂.bcS Λ 2).app (tw K Λ (l ^ m) P 1) ≫ (c.Rshriek Λ 2).map (twPull K Λ (l ^ m) q₂.gX 1).hom ≫ r :=
  trO_alg (pull gS Λ) (pull σ Λ) (c.Rshriek Λ 2) (c'.Rshriek Λ 2) (pull q₁.gX Λ) (pull q₂.gX Λ)
    ((q₁.bcS Λ 2).app (tw K Λ (l ^ m) X 1)) (q₂.bcS Λ 2) (secId Λ σ gS hσ).hom
    (secId Λ q₂.gX q₁.gX (h1.symm.trans hX)).hom
    (secPaste q₁ q₂ q hσ h1 h2 h3 hX hZ hP 2 (tw K Λ (l ^ m) X 1)) (twPull K Λ (l ^ m) q₁.gX 1).hom
    (twPull K Λ (l ^ m) q₂.gX 1).hom (twPull_sec K Λ l hl m hΛ q₂.gX q₁.gX (h1.symm.trans hX) 1) r
    (pullUnit Λ gS).inv (pullUnit Λ σ).inv (pullUnit_sec Λ σ gS hσ) rO hO

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Fc =====
section

/-!
# S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**

* `cupG_bc`: the cup pairing `R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ T` commutes with base change (through `dualCmp`);
* `isPb_stSq`, `isIso_bcS_stSq`: the base change maps of the fibre square `stSq` are isomorphisms;
* **`cupRel_stalk`**: `σ^*(cupRel F)` is `cupAbs (k^*F)`.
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

section Gen

end Gen

section Fib

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}}
  (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
  (k : A1 K ⟶ U) (hk : secL gS σ hσ (A1.toSpecK K) = k ≫ ι)

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS] [IsNoetherian U]
  [LocallyOfFiniteType ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS)]

include p hl hΛ hσ hk in
theorem free_stSq (n : ℕ) (F : EtSh Λ U) (hF : FreeClosedStalks Λ (((cU K gS ι).Rshriek Λ n).obj F)) :
    FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ n).obj ((pull k Λ).obj F)) := by
  have : LocallyOfFiniteType (σ ≫ gS) := by rw [hσ]; infer_instance
  exact free_bc K Λ p l hl m hΛ gS (stSq K gS ι σ hσ k hk) (hcU K gS ι) (isPb_stSq K gS ι σ hσ k hk) n F hF

end Fib

end RamanujanPetersson.EtCupA

end

end


