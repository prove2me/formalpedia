-- Prove2me | Definitions.hex_75.hex_08.Def_RPLib_FX_EtCupA_040
-- name    : RPLib_FX_EtCupA_040
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:45:22.187282+00:00
-- url     : https://prove2.me/theorems/75081c6c-db52-5214-bfe4-fe018a9e52ec
-- title:
--   The relative cup pairing of an open curve over a base, library file 040
-- statement:
--   File 040 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Nc`: S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**
--   * `S4.Def_RP_EtCupA_K6a`: S4-EtCup-A, STALK (D'): naturality of the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_Nd`: S4-EtCup-A, STALK (N): **the cup pairing is natural in the second sheaf**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_ea.hex_33.Def_RPLib_FX_EtCupA_018
import Definitions.hex_9c.hex_ed.Def_RPLib_FX_EtCupA_020
import Definitions.hex_2c.hex_13.Def_RPLib_FX_EtCupA_025
import Definitions.hex_45.hex_7a.Def_RPLib_FX_EtCupA_036

/-!
# The relative cup pairing of an open curve over a base, library file 040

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

* `S4.Def_RP_EtCupA_Nc`: S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**
* `S4.Def_RP_EtCupA_K6a`: S4-EtCup-A, STALK (D'): naturality of the restriction to the diagonal
* `S4.Def_RP_EtCupA_Nd`: S4-EtCup-A, STALK (N): **the cup pairing is natural in the second sheaf**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Nc =====
section

/-!
# S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**

* `boxMapR φ : K1 ⊠ K2 ⟶ K1 ⊠ K2'`;
* `kunRelIso_natR`, `kunIso_natR`, **`kunnethIso_natR`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

variable (Λ : Type) [CommRing Λ]

section Box

end Box

variable (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2]
  [LocallyOfFiniteType (f2 ≫ gS)] (c1 : Cpt f1) (hc1 : C2.IsTower K gS c1.fbar) (c2 : Cpt f2)
  (hc2 : C2.IsTower K gS c2.fbar) (K1 : EtSh Λ X1) {K2 K2' : EtSh Λ X2} (φ : K2 ⟶ K2')

/-- **`kunIso` is natural in the second sheaf.** -/
theorem kunIso_natR (H : KunHyp Λ c1 K1 K2) (H' : KunHyp Λ c1 K1 K2') (n : ℕ) :
    ((c1.prod c2).Rshriek Λ (n + 1 + 1)).map (boxMapR Λ K1 φ) ≫
        (kunIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2' 1 H'.van H'.free H'.freeR (n + 1)).hom =
      (kunIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2 1 H.van H.free H.freeR (n + 1)).hom ≫
        ((c2.Rshriek Λ (n + 1)).map φ ▷ (c1.Rshriek Λ 1).obj K1) := by
  have : IsProper c2.fbar := hc2.isProper
  have := tensorRight_preservesHomology gS (flatClosedStalks_of_free H.free)
  have := tensorRight_preservesHomology (c2.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c2.fbar (flatClosedStalks_of_free H.free))
  have := tensorRight_preservesMono (c2.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c2.fbar (flatClosedStalks_of_free H.free))
  refine kunNat_alg (c2.Rshriek Λ (n + 1)) _ _ _ _ _ _ _ _ _ _ _ _ _
    (relLerayIso_nat c1 c2 (c2.i ≫ c2.fbar ≫ gS) _ (boxMapR Λ K1 φ) _ _ n)
    (kunRelIso_natR Λ K p l hl m hΛ gS c1 hc1 K1 φ H.freeR H'.freeR 1) (swap_whisker Λ _ φ) ?_
  rw [projIso_hom, projIso_hom]
  exact projMor_natural c2 (c2.fbar ≫ gS) ((c1.Rshriek Λ 1).obj K1) (n + 1) φ

/-- **The Künneth isomorphism is natural in the second sheaf** (degrees one and one). -/
theorem kunnethIso_natR (H : KunHyp Λ c1 K1 K2) (H' : KunHyp Λ c1 K1 K2') :
    ((c1.prod c2).Rshriek Λ (1 + 1)).map (boxMapR Λ K1 φ) ≫
        (kunnethIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2' 1 H'.van H'.free H'.freeR 1).hom =
      (kunnethIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2 1 H.van H.free H.freeR 1).hom ≫
        ((c1.Rshriek Λ 1).obj K1 ◁ (c2.Rshriek Λ 1).map φ) := by
  rw [kunnethIso_hom_eq Λ K p l hl m hΛ gS hc1 hc2 K1 K2 H, kunnethIso_hom_eq Λ K p l hl m hΛ gS hc1 hc2 K1 K2' H',
    Category.assoc, ← swap_whiskerR, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ (tensSwap _ _).hom) (kunIso_natR Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 φ H H' 0)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K6a =====
section

/-!
# S4-EtCup-A, STALK (D'): naturality of the restriction to the diagonal

* `diagA_nat`: naturality of `diagP`, followed by the change of ambient;
* **`diagRes_nat`**: `R^q (f ×_B f)_!(φ) ≫ diagRes = diagRes ≫ R^q f_!(Δ^*φ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

-- the atomic instance terms of `Def_RP_EtCupA_Diag`
attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

/-- **`diagRes` is natural.** -/
theorem diagRes_nat (q : ℕ) {E E' : EtSh Λ (pullback f f)} (φ : E ⟶ E') :
    ((c.prod c).Rshriek Λ q).map φ ≫ diagRes Λ c q E' =
      diagRes Λ c q E ≫ (c.Rshriek Λ q).map ((pull (dg f) Λ).map φ) := by
  rw [diagRes_eq, diagRes_eq, rshriek_map', rshriek_map']
  exact diagN_alg ((push (c.prod c).fbar Λ).rightDerived q) _ _ _ _ _ _ (diagA_nat c φ) _ _ _
    (ambCore_natural (dP c) (c.prod c).fbar c.fbar (dP_fbar c) q _)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Nd =====
section

/-!
# S4-EtCup-A, STALK (N): **the cup pairing is natural in the second sheaf**

* `diagTens_natR`: the restriction to the diagonal is natural in the second sheaf;
* **`cupGen_natR`**: `(1 ⊗ R^1 f_! φ) ≫ cupGen e' = cupGen ((1 ⊗ φ) ≫ e')` for `φ : G ⟶ G'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

variable (Λ : Type) [CommRing Λ]

section Diag

end Diag

variable (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar)

/-- **The cup pairing is natural in the second sheaf.** -/
theorem cupGen_natR {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (F : EtSh Λ X) {G G' : EtSh Λ X}
    (φ : G ⟶ G') (H : KunHyp Λ c F G) (H' : KunHyp Λ c F G') (e : F ⊗ G' ⟶ unitSh Λ X) :
    ((c.Rshriek Λ 1).obj F ◁ (c.Rshriek Λ 1).map φ) ≫
        cupGen K Λ p l hl m hΛ gS c hc tr F G' H'.van H'.free H'.freeR e =
      cupGen K Λ p l hl m hΛ gS c hc tr F G H.van H.free H.freeR ((F ◁ φ) ≫ e) :=
  cupNat_alg (c.Rshriek Λ 2) (((c.prod c).Rshriek Λ (1 + 1)).map (boxMapR Λ F φ)) _
    (kunnethIso Λ K p l hl m hΛ gS c hc c hc F G 1 H.van H.free H.freeR 1)
    (kunnethIso Λ K p l hl m hΛ gS c hc c hc F G' 1 H'.van H'.free H'.freeR 1)
    (kunnethIso_natR Λ K p l hl m hΛ gS c hc c hc F φ H H') _ _ _ (diagRes_nat c 2 (boxMapR Λ F φ)) _ _ _
    (diagTens_natR Λ F φ) e tr

end RamanujanPetersson.EtCupA

end

end


