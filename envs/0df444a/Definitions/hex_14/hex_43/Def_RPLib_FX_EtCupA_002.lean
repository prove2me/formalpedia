-- Prove2me | Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002
-- name    : RPLib_FX_EtCupA_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:30:16.299205+00:00
-- url     : https://prove2.me/theorems/1443588b-1814-5c07-87a6-865c15229329
-- title:
--   The relative cup pairing of an open curve over a base, library file 002
-- statement:
--   File 002 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_EtPBC_C4_KunA`: S4-EtPBC-C4, part 15: the relative row of the Künneth formula
--   * `S4.Def_RP_EtPBC_C4_Kun`: S4-EtPBC-C4, part 16: relative Künneth formula, single-degree form (P6')
--   * `S4.Def_RP_EtCupA_Geo`: S4-EtCup-A, part 1: the diagonals of a compactification and of its square
--   * `S4.Def_RP_EtCupA_Diag`: S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)
--   * `S4.Def_RP_EtCupA_Pair`: S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form
--   * `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
--   * `S4.Def_RP_EtCupA_SqProd`: S4-EtCup-A, part 7 (STALK framework): products and base changes of cartesian morphisms
--   * `S4.Def_RP_EtCupA_PairPullA`: S4-EtCup-A, STALK (P3) part A: `pullCongr` absorbed into `pullCompIso'`
--   * `S4.Def_RP_EtCupA_PairPull`: S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change
--   * `S4.Def_RP_EtCupA_SqCompB`: S4-EtCup-A, STALK (K2, L2b): `bcS` of a composite square
--   * `S4.Def_RP_EtCupA_KSt`: S4-EtCup-A, STALK (K2, ★'): two base changes around a commutative square, inverse form
--   * `S4.Def_RP_EtPBC_C4_ProjNatL`: S4-EtPBC-C4, part 14: naturality of the projection morphism in `L`
--   * `S4.Def_RP_EtPBC_C4_KapBCC`: Base change of the extension-by-zero tensor iso (KapBC, part C)
--   * `S4.Def_RP_EtCupA_KKapC`: S4-EtCup-A, STALK (K1b, part C): `kappaIso` commutes with `extS` of a `CptSq`
--   * `S4.Def_RP_EtPBC_C4_ProjMorBCa`: Helpers for the base change of the projection morphism (S4-EtPBC-C4, obligation (10))
--   * `S4.Def_RP_EtCupA_KPIso`: S4-EtCup-A, STALK (K1d): the projection-formula isomorphism commutes with `bcS` of a `CptSq`
--   * `S4.Def_RP_EtCupA_KRel`: S4-EtCup-A, STALK (K2): base change of "projection formula, then base change"
--   * `S4.Def_RP_EtCupA_KCoh`: S4-EtCup-A, STALK (K2): `bcTensIsoS` is the plain pull square iso
--   * `S4.Def_RP_EtCupA_KRelB`: S4-EtCup-A, STALK (K2): `kunRelIso` commutes with base change
--   * `S4.Def_RP_EtCupA_K5a`: S4-EtCup-A, STALK (K5): the Künneth row under base change, algebra and the relative term
--   * `S4.Def_RP_EtCupA_Nb`: S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
--   * `S4.Def_RP_EtCupA_K5b`: S4-EtCup-A, STALK (K5): the relative term of the Künneth row under base change
--   * `S4.Def_RP_EtCupA_K5c`: S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change
--   * `S4.Def_RP_EtCupA_MHa`: S4-EtCup-A, STALK (K3): base change of relative Leray for three commuting squares of schemes
--   * `S4.Def_RP_EtCupA_MEc`: S4-EtCup-A, STALK (K3, sheaf instance): the characterisation of `keyIso`
--   * `S4.Def_RP_EtCupA_MNa`: S4-EtCup-A, STALK (K3, sheaf instance): **`keyIso_nat`**, the naturality of `keyIso` in the sheaf
--   * `S4.Def_RP_EtCupA_MN`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso` with a coefficient map
--   * `S4.Def_RP_EtCupA_MHk0`: S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`
--   * `S4.Def_RP_EtCupA_K5d`: S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**
--   * `S4.Def_RP_EtCupA_K6b`: S4-EtCup-A, STALK (K6): **the Künneth isomorphism commutes with base change** (degrees one, one)
--   * `S4.Def_RP_EtCupA_Nc`: S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**
--   * `S4.Def_RP_EtCupA_DGen`: S4-EtCup-A, STALK (D, generic): pasting and base change for the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_DC`: S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_DResA`: S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`
--   * `S4.Def_RP_EtCupA_K6a`: S4-EtCup-A, STALK (D'): naturality of the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_Nd`: S4-EtCup-A, STALK (N): **the cup pairing is natural in the second sheaf**
--   * `S4.Def_RP_EtCupA_Tb`: S4-EtCup-A, STALK (T): the forget map `(ι ≫ j)_! ι^* ⟶ j_!` under base change
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_e2.hex_06.Def_RPLib_FX_EtArithA_003
import Definitions.hex_e7.hex_6b.Def_RPLib_FX_EtPBCC4_007
import Definitions.hex_21.hex_f0.Def_RPLib_FX_FourB_002

/-!
# The relative cup pairing of an open curve over a base, library file 002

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

* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_EtPBC_C4_KunA`: S4-EtPBC-C4, part 15: the relative row of the Künneth formula
* `S4.Def_RP_EtPBC_C4_Kun`: S4-EtPBC-C4, part 16: relative Künneth formula, single-degree form (P6')
* `S4.Def_RP_EtCupA_Geo`: S4-EtCup-A, part 1: the diagonals of a compactification and of its square
* `S4.Def_RP_EtCupA_Diag`: S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)
* `S4.Def_RP_EtCupA_Pair`: S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form
* `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
* `S4.Def_RP_EtCupA_SqProd`: S4-EtCup-A, part 7 (STALK framework): products and base changes of cartesian morphisms
* `S4.Def_RP_EtCupA_PairPullA`: S4-EtCup-A, STALK (P3) part A: `pullCongr` absorbed into `pullCompIso'`
* `S4.Def_RP_EtCupA_PairPull`: S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change
* `S4.Def_RP_EtCupA_SqCompB`: S4-EtCup-A, STALK (K2, L2b): `bcS` of a composite square
* `S4.Def_RP_EtCupA_KSt`: S4-EtCup-A, STALK (K2, ★'): two base changes around a commutative square, inverse form
* `S4.Def_RP_EtPBC_C4_ProjNatL`: S4-EtPBC-C4, part 14: naturality of the projection morphism in `L`
* `S4.Def_RP_EtPBC_C4_KapBCC`: Base change of the extension-by-zero tensor iso (KapBC, part C)
* `S4.Def_RP_EtCupA_KKapC`: S4-EtCup-A, STALK (K1b, part C): `kappaIso` commutes with `extS` of a `CptSq`
* `S4.Def_RP_EtPBC_C4_ProjMorBCa`: Helpers for the base change of the projection morphism (S4-EtPBC-C4, obligation (10))
* `S4.Def_RP_EtCupA_KPIso`: S4-EtCup-A, STALK (K1d): the projection-formula isomorphism commutes with `bcS` of a `CptSq`
* `S4.Def_RP_EtCupA_KRel`: S4-EtCup-A, STALK (K2): base change of "projection formula, then base change"
* `S4.Def_RP_EtCupA_KCoh`: S4-EtCup-A, STALK (K2): `bcTensIsoS` is the plain pull square iso
* `S4.Def_RP_EtCupA_KRelB`: S4-EtCup-A, STALK (K2): `kunRelIso` commutes with base change
* `S4.Def_RP_EtCupA_K5a`: S4-EtCup-A, STALK (K5): the Künneth row under base change, algebra and the relative term
* `S4.Def_RP_EtCupA_Nb`: S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
* `S4.Def_RP_EtCupA_K5b`: S4-EtCup-A, STALK (K5): the relative term of the Künneth row under base change
* `S4.Def_RP_EtCupA_K5c`: S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change
* `S4.Def_RP_EtCupA_MHa`: S4-EtCup-A, STALK (K3): base change of relative Leray for three commuting squares of schemes
* `S4.Def_RP_EtCupA_MEc`: S4-EtCup-A, STALK (K3, sheaf instance): the characterisation of `keyIso`
* `S4.Def_RP_EtCupA_MNa`: S4-EtCup-A, STALK (K3, sheaf instance): **`keyIso_nat`**, the naturality of `keyIso` in the sheaf
* `S4.Def_RP_EtCupA_MN`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso` with a coefficient map
* `S4.Def_RP_EtCupA_MHk0`: S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`
* `S4.Def_RP_EtCupA_K5d`: S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**
* `S4.Def_RP_EtCupA_K6b`: S4-EtCup-A, STALK (K6): **the Künneth isomorphism commutes with base change** (degrees one, one)
* `S4.Def_RP_EtCupA_Nc`: S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**
* `S4.Def_RP_EtCupA_DGen`: S4-EtCup-A, STALK (D, generic): pasting and base change for the restriction to the diagonal
* `S4.Def_RP_EtCupA_DC`: S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal
* `S4.Def_RP_EtCupA_DResA`: S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`
* `S4.Def_RP_EtCupA_K6a`: S4-EtCup-A, STALK (D'): naturality of the restriction to the diagonal
* `S4.Def_RP_EtCupA_Nd`: S4-EtCup-A, STALK (N): **the cup pairing is natural in the second sheaf**
* `S4.Def_RP_EtCupA_Tb`: S4-EtCup-A, STALK (T): the forget map `(ι ≫ j)_! ι^* ⟶ j_!` under base change
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Cpt =====
section

/-!
# S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)

A compactification `c : Cpt f` of `f : X ⟶ B` is an open immersion `j : X ⟶ Z`, a closed immersion
`i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`. Then
* `c.ext = j_! ⋙ i_*` (exact), `R^n f_! := R^n fbar_* ∘ c.ext` (`Functor.rightDerived`);
* `H^n_c(S, F) := H^n(P, c.ext (cut S F))` for `S ⊆ X` locally closed (`c.Hc`), with the excision
  long exact sequence (`excE_exact₁/₂/₃` for any exact `E`, here `E = c.ext`);
* independence of the compactification along a closed change of ambient `ι : P ⟶ P'`
  (`Cpt.pushAlong`, `Cpt.hcPushAlong`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

section ExcE

end ExcE

namespace Cpt

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- Change of the ambient along a closed immersion `ι : P ⟶ P'` over `B`. -/
abbrev pushAlong {P' : Scheme.{u}} (ι : c.P ⟶ P') [IsClosedImmersion ι] (fbar' : P' ⟶ B)
    [IsProper fbar'] (h : ι ≫ fbar' = c.fbar) : Cpt f where
  P := P'
  Z := c.Z
  j := c.j
  i := c.i ≫ ι
  fbar := fbar'
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [Category.assoc, h]; exact c.comm

variable {P' : Scheme.{u}} (ι : c.P ⟶ P') [IsClosedImmersion ι] (fbar' : P' ⟶ B) [IsProper fbar']
  (h : ι ≫ fbar' = c.fbar)

/-- `(i ≫ ι)_* j_! ≅ ι_* (i_* j_!)`. -/
def extPushAlongIso (G : EtSh Λ X) :
    ((c.pushAlong ι fbar' h).ext Λ).obj G ≅ (push ι Λ).obj ((c.ext Λ).obj G) :=
  ((pushCompIso Λ c.i ι).app ((lsh c.j Λ).obj G)).symm

end Cpt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C4_KunA =====
section

/-!
# S4-EtPBC-C4, part 15: the relative row of the Künneth formula

For `f1 : X1 ⟶ S`, `f2 : X2 ⟶ S` and a tower compactification `c1` of `f1`:
`kunRelIso`: `R^q pr2_!(pr1^*K1 ⊗ pr2^*K2) ≅ f2^*(R^q f1_! K1) ⊗ K2` (projection formula along `pr2`
with coefficient `K2`, then proper base change `C3.bcIsoBC`), and its vanishing `isZero_kunRel`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

variable (Λ : Type) [CommRing Λ]

/-- **The external tensor product** `pr1^*K1 ⊗ pr2^*K2` on `X1 ×_S X2`. -/
abbrev boxT {S X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} (K1 : EtSh Λ X1) (K2 : EtSh Λ X2) :
    EtSh Λ (pullback f1 f2) :=
  (pull (pullback.fst f1 f2) Λ).obj K1 ⊗ (pull (pullback.snd f1 f2) Λ).obj K2

variable (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2] [LocallyOfFiniteType (f2 ≫ gS)]
  (c1 : Cpt f1) (hc1 : C2.IsTower K gS c1.fbar)

include p l hl m hΛ in
/-- **`R^q pr2_!(pr1^*K1 ⊗ pr2^*K2) ≅ f2^*(R^q f1_! K1) ⊗ K2`** for `K2` with free closed stalks. -/
def kunRelIso (K1 : EtSh Λ X1) (K2 : EtSh Λ X2) (hK2 : FreeClosedStalks Λ K2) (q : ℕ) :
    ((c1.baseChange f2).Rshriek Λ q).obj (boxT Λ K1 K2) ≅
      (pull f2 Λ).obj ((c1.Rshriek Λ q).obj K1) ⊗ K2 :=
  haveI : IsProper (c1.baseChange f2).fbar := (C2.isTower_baseChange K c1 hc1 f2).isProper
  haveI := tensorRight_preservesHomology (f2 ≫ gS) (flatClosedStalks_of_free hK2)
  haveI := tensorRight_preservesHomology ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    (flatClosedStalks_pull Λ (f2 ≫ gS) (c1.baseChange f2).fbar (flatClosedStalks_of_free hK2))
  haveI := tensorRight_preservesMono ((c1.baseChange f2).fbar ≫ f2 ≫ gS)
    (flatClosedStalks_pull Λ (f2 ≫ gS) (c1.baseChange f2).fbar (flatClosedStalks_of_free hK2))
  (projIso K Λ p l hl m hΛ (f2 ≫ gS) (c1.baseChange f2) (C2.isTower_baseChange K c1 hc1 f2) K2 hK2 q
      ((pull (pullback.fst f1 f2) Λ).obj K1)).symm ≪≫
    whiskerRightIso (C3.bcIsoBC K Λ p l hl m hΛ gS f2 c1 hc1 q K1).symm K2

include p l hl m hΛ hc1 in
/-- `R^q pr2_!(pr1^*K1 ⊗ pr2^*K2) = 0` when `R^q f1_! K1 = 0`. -/
theorem isZero_kunRel (K1 : EtSh Λ X1) (K2 : EtSh Λ X2) (hK2 : FreeClosedStalks Λ K2) (q : ℕ)
    (h : IsZero ((c1.Rshriek Λ q).obj K1)) :
    IsZero (((c1.baseChange f2).Rshriek Λ q).obj (boxT Λ K1 K2)) :=
  IsZero.of_iso ((tensorRight K2).map_isZero ((pull f2 Λ).map_isZero h))
    (kunRelIso Λ K p l hl m hΛ gS c1 hc1 K1 K2 hK2 q)

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_Kun =====
section

/-!
# S4-EtPBC-C4, part 16: relative Künneth formula, single-degree form (P6')

For tower compactifications `c1` of `f1 : X1 ⟶ S` and `c2` of `f2 : X2 ⟶ S`, `K1` with
`R^q f1_! K1 = 0` for `q ≠ a` and `R^a f1_! K1` with free closed stalks, and `K2` with free closed
stalks and `R^q f2_! K2 = 0` for `q ≠ b`:
`isZero_kunneth`: `R^q (X1 ×_S X2 ⟶ S)_!(pr1^*K1 ⊗ pr2^*K2) = 0` for `q ≠ a + b`, and
`kunnethIso`: `R^(a+b) (X1 ×_S X2 ⟶ S)_!(pr1^*K1 ⊗ pr2^*K2) ≅ R^a f1_! K1 ⊗ R^b f2_! K2`.
Route: `kunRelIso` (projection formula along `pr2` + base change), the relative one-row Leray
`EtLeray.relLerayIso` along `X1 ×_S X2 ⟶ X2 ⟶ S`, and the projection formula along `f2` with
coefficient `R^a f1_! K1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

variable (Λ : Type) [CommRing Λ] (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2] [LocallyOfFiniteType (f2 ≫ gS)]
  (c1 : Cpt f1) (hc1 : C2.IsTower K gS c1.fbar) (c2 : Cpt f2) (hc2 : C2.IsTower K gS c2.fbar)

variable (K1 : EtSh Λ X1) (K2 : EtSh Λ X2) (a : ℕ)
  (hK1 : ∀ q : ℕ, q ≠ a → IsZero ((c1.Rshriek Λ q).obj K1))
  (hM : FreeClosedStalks Λ ((c1.Rshriek Λ a).obj K1)) (hK2 : FreeClosedStalks Λ K2)

include p l hl m hΛ hc1 hc2 hK1 in
/-- **The Künneth row**: `R^(n+a)(X1 ×_S X2 ⟶ S)_!(pr1^*K1 ⊗ pr2^*K2) ≅ R^n f2_! K2 ⊗ R^a f1_! K1`. -/
def kunIso (n : ℕ) :
    ((c1.prod c2).Rshriek Λ (n + a)).obj (boxT Λ K1 K2) ≅
      (c2.Rshriek Λ n).obj K2 ⊗ (c1.Rshriek Λ a).obj K1 :=
  haveI : IsProper c2.fbar := hc2.isProper
  haveI := tensorRight_preservesHomology gS (flatClosedStalks_of_free hM)
  haveI := tensorRight_preservesHomology (c2.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c2.fbar (flatClosedStalks_of_free hM))
  haveI := tensorRight_preservesMono (c2.fbar ≫ gS)
    (flatClosedStalks_pull Λ gS c2.fbar (flatClosedStalks_of_free hM))
  EtLeray.relLerayIso c1 c2 (c2.i ≫ c2.fbar ≫ gS)
      (fun x hx _ => kunGood Λ K p l hl m hΛ gS c1 hc1 c2 hc2 x hx) (boxT Λ K1 K2) a
      (fun q hq => isZero_kunRel Λ K p l hl m hΛ gS c1 hc1 K1 K2 hK2 q (hK1 q hq)) n ≪≫
    (c2.Rshriek Λ n).mapIso (kunRelIso Λ K p l hl m hΛ gS c1 hc1 K1 K2 hK2 a ≪≫ tensSwap _ _) ≪≫
    (projIso K Λ p l hl m hΛ gS c2 hc2 ((c1.Rshriek Λ a).obj K1) hM n K2).symm

variable (b : ℕ) (hK2v : ∀ q : ℕ, q ≠ b → IsZero ((c2.Rshriek Λ q).obj K2))

include p l hl m hΛ hc1 hc2 hK1 in
/-- **Relative Künneth formula (P6')**:
`R^(a+b) (X1 ×_S X2 ⟶ S)_!(pr1^*K1 ⊗ pr2^*K2) ≅ R^a f1_! K1 ⊗ R^b f2_! K2`. -/
def kunnethIso :
    ((c1.prod c2).Rshriek Λ (a + b)).obj (boxT Λ K1 K2) ≅
      (c1.Rshriek Λ a).obj K1 ⊗ (c2.Rshriek Λ b).obj K2 :=
  eqToIso (by rw [Nat.add_comm a b]) ≪≫ kunIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2 a hK1 hM hK2 b ≪≫
    tensSwap _ _

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtCupA_Geo =====
section

/-!
# S4-EtCup-A, part 1: the diagonals of a compactification and of its square

For `c : Cpt f` (`f : X ⟶ B`) and `cc := c.prod c : Cpt (pullback.snd f f ≫ f)`:
* `dg f := pullback.lift (𝟙 X) (𝟙 X) rfl : X ⟶ pullback f f` (the relative diagonal, typed with
  `pullback f f`: Mathlib's `pullback.diagonal f` has codomain `diagonalObj f`, and statements mixing
  `diagonalObj f` with `pullback f f` make kernel checks of instantiated coherence lemmas time out (s3));
  the generic lemmas take `[HasPullback f f]` (not `[HasPullbacks C]`), so that at schemes the instance is
  `Scheme.Pullback.instHasPullback` as in every other `pullback f f` (s4: a `HasPullbacks`-derived
  instance term in `dg f` makes the kernel time out on coherence statements),
  `dZ c := dg (c.i ≫ c.fbar) : c.Z ⟶ cc.Z`, `dP c := dg c.fbar : c.P ⟶ cc.P` (a closed immersion);
* `dX_j`: `Δ ≫ cc.j = c.j ≫ dZ`; `dZ_i`: `dZ ≫ cc.i = c.i ≫ dP`; `dP_fbar`: `dP ≫ cc.fbar = c.fbar`;
* `isPullback_dX`: the square `(Δ, c.j, cc.j, dZ)` is a pullback (`c.j` is a monomorphism);
  generic form `isPullback_diagonal_map`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtCompact

universe u

section Gen

variable {C : Type*} [Category C]

/-- **The diagonal** `X ⟶ X ×_B X`, typed with `pullback f f` (not Mathlib's `diagonalObj f`). -/
def dg {X B : C} (f : X ⟶ B) [HasPullback f f] : X ⟶ pullback f f := pullback.lift (𝟙 X) (𝟙 X) rfl

@[reassoc]
theorem dg_fst {X B : C} (f : X ⟶ B) [HasPullback f f] : dg f ≫ pullback.fst f f = 𝟙 X := pullback.lift_fst _ _ _

@[reassoc]
theorem dg_snd {X B : C} (f : X ⟶ B) [HasPullback f f] : dg f ≫ pullback.snd f f = 𝟙 X := pullback.lift_snd _ _ _

/-- **The diagonal square of a monomorphism**: for `j : X ⟶ Z` mono and `j ≫ h = f`, the square
`X --Δ_f--> X ×_B X`, `Z --Δ_h--> Z ×_B Z` with `j` and `j × j` is a pullback. -/
theorem isPullback_diagonal_map {X Z B : C} (f : X ⟶ B) (h : Z ⟶ B) [HasPullback f f] [HasPullback h h]
    (j : X ⟶ Z) [Mono j] (w : j ≫ h = f) :
    IsPullback (dg f) j
      (pullback.map f f h h j j (𝟙 B) (by rw [Category.comp_id, w]) (by rw [Category.comp_id, w]))
      (dg h) := by
  have hc : CommSq (dg f) j
      (pullback.map f f h h j j (𝟙 B) (by rw [Category.comp_id, w]) (by rw [Category.comp_id, w]))
      (dg h) := ⟨by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst, dg_fst_assoc, dg_fst, Category.comp_id]
        · rw [Category.assoc, Category.assoc, pullback.lift_snd, dg_snd_assoc, dg_snd, Category.comp_id]⟩
  refine IsPullback.of_isLimit' hc ?_
  refine PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ pullback.fst f f) ?_ ?_ ?_
  · intro s
    have h1 := congrArg (· ≫ pullback.fst h h) s.condition
    have h2 := congrArg (· ≫ pullback.snd h h) s.condition
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, dg_fst, dg_snd,
      Category.comp_id] at h1 h2
    have he : s.fst ≫ pullback.fst f f = s.fst ≫ pullback.snd f f := by
      rw [← cancel_mono j]; simp only [Category.assoc]
      erw [h1, h2]
    apply pullback.hom_ext
    · simp [dg_fst]
    · simp [dg_snd, he]
  · intro s
    have h1 := congrArg (· ≫ pullback.fst h h) s.condition
    simp only [Category.assoc, pullback.lift_fst, dg_fst, Category.comp_id] at h1
    simp only [Category.assoc]
    erw [h1]
  · intro s m hm _
    rw [← hm]
    simp [dg_fst]

end Gen

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- The diagonal of the closure, `c.Z ⟶ (c.prod c).Z`. -/
abbrev dZ : c.Z ⟶ (c.prod c).Z := dg (c.i ≫ c.fbar)

/-- The diagonal of the ambient, `c.P ⟶ (c.prod c).P`. -/
abbrev dP : c.P ⟶ (c.prod c).P := dg c.fbar

instance isClosedImmersion_dP : IsClosedImmersion (dP c) :=
  inferInstanceAs (IsClosedImmersion (pullback.diagonal c.fbar))

theorem ccI_fst : (c.prod c).i ≫ pullback.fst c.fbar c.fbar = pullback.fst (c.i ≫ c.fbar) (c.i ≫ c.fbar) ≫ c.i :=
  pullback.lift_fst _ _ _

theorem ccI_snd : (c.prod c).i ≫ pullback.snd c.fbar c.fbar = pullback.snd (c.i ≫ c.fbar) (c.i ≫ c.fbar) ≫ c.i :=
  pullback.lift_snd _ _ _

theorem dP_fbar : dP c ≫ (c.prod c).fbar = c.fbar :=
  dg_snd_assoc c.fbar c.fbar

theorem dZ_i : dZ c ≫ (c.prod c).i = c.i ≫ dP c := by
  have e : ∀ g : pullback (c.i ≫ c.fbar) (c.i ≫ c.fbar) ⟶ pullback c.fbar c.fbar,
      g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ c.i → g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c.i →
      dg (c.i ≫ c.fbar) ≫ g = c.i ≫ dg c.fbar := by
    intro g h1 h2
    apply pullback.hom_ext
    · rw [Category.assoc, h1, dg_fst_assoc, Category.assoc, dg_fst, Category.comp_id]
    · rw [Category.assoc, h2, dg_snd_assoc, Category.assoc, dg_snd, Category.comp_id]
  exact e _ (ccI_fst c) (ccI_snd c)

/-- **The diagonal is cut out of `cc.Z`'s open part by `X`**: `(Δ, c.j, cc.j, dZ)` is a pullback. -/
theorem isPullback_dX : IsPullback (dg f) c.j (c.prod c).j (dZ c) :=
  isPullback_diagonal_map f (c.i ≫ c.fbar) c.j c.comm

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Diag =====
section

/-!
# S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)

For `c : Cpt f` and `cc := c.prod c`, `cD c := c.pushAlong (dP c) cc.fbar (dP_fbar c) : Cpt f` is `c` with its
ambient pushed into `cc.P` along the diagonal `dP`. Then
* `diagP c E : cc.ext E ⟶ (cD c).ext (Δ^* E)` is `cc.i_*` of the unit `cc.j_!E ⟶ dZ_* dZ^* cc.j_!E`, followed by
  the base change `dZ^* cc.j_! E ≅ c.j_! Δ^* E` of the pullback square `isPullback_dX` and `dZ ≫ cc.i = c.i ≫ dP`;
* `ambIso c ι fbar' h q F : R^q (c.pushAlong ι fbar' h)_! F ≅ R^q c_! F` (independence of a closed change of
  ambient, as `Cpt.rshriekPushAlongIso`, but built from the derived closed core `EtArithA.core2` with `i = 𝟙 B`
  and `pushId`, whose base change is `core2_sigma_hom` + `bcCell_id`);
* **`diagRes c q E : R^q (f ×_B f)_! E ⟶ R^q f_! (Δ^* E)`** is `R^q cc.fbar_*` of `diagP`, followed by
  `ambIso c (dP c)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-! Atomic instance terms: an instance argument applied to variables only is never abstracted into an
auxiliary `_proof_` constant by the definition elaborator, so the bodies below and later statements (with these
local instances) contain syntactically equal instance terms. -/

theorem etale_cj : Etale c.j := inferInstance

theorem etale_ccj : Etale (c.prod c).j := inferInstance

theorem isProper_ccfbar : IsProper (c.prod c).fbar := inferInstance

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

variable (Λ) in
/-- The `P`-level restriction to the diagonal, `cc.ext E ⟶ (cD c).ext (Δ^* E)` (all objects explicit, in the
`push`/`lsh` form, the unit composite with the plain source `cc.j_! E` rather than `(𝟭 _).obj _`, so that
lemma instances match its unfolding syntactically). -/
def diagP (E : EtSh Λ (pullback f f)) :
    (push (c.prod c).i Λ).obj ((lsh (c.prod c).j Λ).obj E) ⟶
      (push (c.i ≫ dP c) Λ).obj ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) :=
  (push (c.prod c).i Λ).map (CategoryStruct.comp (X := (lsh (c.prod c).j Λ).obj E)
      ((pullAdj (dZ c) Λ).unit.app ((lsh (c.prod c).j Λ).obj E))
      ((push (dZ c) Λ).map (pullLshSq (isPullback_dX c) E).hom)) ≫
    (pushCompIso Λ (dZ c) (c.prod c).i).hom.app ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) ≫
      (pushCongr (dZ_i c)).hom.app ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E))

section Amb

variable {P' : Scheme.{u}} (ι : c.P ⟶ P') [IsClosedImmersion ι] (fbar' : P' ⟶ B) [IsProper fbar']
  (h : ι ≫ fbar' = c.fbar)

variable (Λ) in
/-- **Independence of `R^q f_!` under a closed change of the ambient**, through `core2` (`i = 𝟙 B`). -/
def ambIso (q : ℕ) (F : EtSh Λ X) : ((c.pushAlong ι fbar' h).Rshriek Λ q).obj F ≅ (c.Rshriek Λ q).obj F :=
  ((push fbar' Λ).rightDerived q).mapIso (c.extPushAlongIso ι fbar' h F) ≪≫
    core2 ι fbar' c.fbar (𝟙 B) (by rw [h, Category.comp_id]) q ((c.ext Λ).obj F) ≪≫ (pushId Λ B).app _

end Amb

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Pair =====
section

/-!
# S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form

* `diagTens F G : Δ^*(pr1^*F ⊗ pr2^*G) ⟶ F ⊗ G` (`pullTensMap` and `Δ ≫ pr_i = 𝟙`);
* `evD F : F^∨ ⊗ F ⟶ Λ` (evaluation, sheafified `EtLpsi.evPre`), `evU F : F ⊗ F^∨ ⟶ Λ` (after the symmetry);
* for a tower compactification `c` of `f : X ⟶ S` (`hc : C2.IsTower K gS c.fbar`):
  `ext11 = (kunnethIso … 1 … 1).inv : R^1 f_! F ⊗ R^1 f_! G ⟶ R^2 (f ×_S f)_!(F ⊠ G)` (`isIso_ext11`);
* **`cupG … tr F … : R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ T`** `:= tr ∘ R^2 f_!(evU ∘ diagTens) ∘ diagRes ∘ ext11` for a
  trace `tr : R^2 f_! Λ ⟶ T`; **`a4G`** its adjoint `R^1 f_!(F^∨) ⟶ Hom(R^1 f_! F, T)` (`EtLpsi.curry`), `a4G_spec`.
Stated for a generic `c` (the kernel check of the `openCpt` instance directly took ~90 s; see part 4).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtLpsi

section Gen

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B}

variable (Λ) in
/-- `Δ^* pr1^* F ⟶ F`. -/
def diagFst (F : EtSh Λ X) : (pull (dg f) Λ).obj ((pull (pullback.fst f f) Λ).obj F) ⟶ F :=
  (pullCompIso Λ (dg f) (pullback.fst f f)).inv.app F ≫
    (pullCongr Λ (dg_fst f)).hom.app F ≫ (pullIdIso Λ X).hom.app F

variable (Λ) in
/-- `Δ^* pr2^* G ⟶ G`. -/
def diagSnd (G : EtSh Λ X) : (pull (dg f) Λ).obj ((pull (pullback.snd f f) Λ).obj G) ⟶ G :=
  (pullCompIso Λ (dg f) (pullback.snd f f)).inv.app G ≫
    (pullCongr Λ (dg_snd f)).hom.app G ≫ (pullIdIso Λ X).hom.app G

variable (Λ) in
/-- **Restriction of an external product to the diagonal**: `Δ^*(pr1^*F ⊗ pr2^*G) ⟶ F ⊗ G`. -/
def diagTens (F G : EtSh Λ X) : (pull (dg f) Λ).obj (boxT Λ F G) ⟶ F ⊗ G :=
  pullTensMap Λ (dg f) _ _ ≫ (diagFst Λ F ⊗ₘ diagSnd Λ G)

end Gen

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar)

/-- **EXT**: `R^1 f_! F ⊗ R^1 f_! G ⟶ R^2 (f ×_S f)_!(pr1^*F ⊗ pr2^*G)` (inverse of Künneth P6'). -/
def ext11 (F G : EtSh Λ X) (hF : ∀ q : ℕ, q ≠ 1 → IsZero ((c.Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F)) (hG : FreeClosedStalks Λ G) :
    (c.Rshriek Λ 1).obj F ⊗ (c.Rshriek Λ 1).obj G ⟶ ((c.prod c).Rshriek Λ 2).obj (boxT Λ F G) :=
  (kunnethIso Λ K p l hl m hΛ gS c hc c hc F G 1 hF hM hG 1).inv

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtArith_B2T_Assoc =====
section

/-!
# S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`

For `g : A ⟶ B`, `f : B ⟶ C`, `e : C ⟶ D` and flexible composites `gf`, `fe`, `gfe`:
* **`etPullCompHom'_assoc`**: the site identity (maps into the triple pullback `g⁻¹ f⁻¹ e⁻¹ V`);
* **`pullCompIso'_assoc`**: `gfe^* Q ⟶ g^* fe^* Q ⟶ g^* f^* e^* Q` equals `gfe^* Q ⟶ gf^* e^* Q ⟶ g^* f^* e^* Q`
  (germ chase on the sections `pbSec`, `pull_hom_ext`); **`pullCompIso'_assoc_inv`**: the same for the inverses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (e : C ⟶ D)
  (gf : A ⟶ C) (fe : B ⟶ D) (gfe : A ⟶ D) (h1 : gfe = g ≫ fe) (h2 : fe = f ≫ e) (h3 : gfe = gf ≫ e)
  (h4 : gf = g ≫ f)

/-- The site identity behind `pullCompIso'_assoc`. -/
theorem etPullCompHom'_assoc (V : D.Etale) :
    etPullCompHom' g fe gfe h1 V ≫ (etPull g).map (etPullCompHom' f e fe h2 V) =
      etPullCompHom' gf e gfe h3 V ≫ etPullCompHom' g f gf h4 ((etPull e).obj V) := by
  refine etPull3_hom_ext g f e ?_
  simp only [etLeft_comp, Category.assoc, EtPBC.etPull_map_left_fst_r, etPullCompHom'_fst_r,
    etPullCompHom'_fst]

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtCupA_SqProd =====
section

/-!
# S4-EtCup-A, part 7 (STALK framework): products and base changes of cartesian morphisms

* `isPullback_pullbackMap`: fibre products of two pullback squares over a base change `T' ⟶ T` form a
  pullback square (any category with pullbacks);
* **`CptSq.prod q q₂ : CptSq (c'.prod c₂') (c.prod c₂) gB`**;
* **`CptSq.bc q gY hY : CptSq (c'.baseChange g') (c.baseChange g) gY`** for `g' ≫ gB = gY ≫ g`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtCompact

section PbMap

universe v w

variable {C : Type w} [Category.{v} C] [HasPullbacks C]

@[reassoc (attr := simp)]
theorem pbMap_fst {X Y Z X' Y' Z' : C} (f₁ : X ⟶ Z) (f₂ : Y ⟶ Z) (g₁ : X' ⟶ Z') (g₂ : Y' ⟶ Z')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z') (e₁ : f₁ ≫ i₃ = i₁ ≫ g₁) (e₂ : f₂ ≫ i₃ = i₂ ≫ g₂) :
    pullback.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂ ≫ pullback.fst g₁ g₂ = pullback.fst f₁ f₂ ≫ i₁ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pbMap_snd {X Y Z X' Y' Z' : C} (f₁ : X ⟶ Z) (f₂ : Y ⟶ Z) (g₁ : X' ⟶ Z') (g₂ : Y' ⟶ Z')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z') (e₁ : f₁ ≫ i₃ = i₁ ≫ g₁) (e₂ : f₂ ≫ i₃ = i₂ ≫ g₂) :
    pullback.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂ ≫ pullback.snd g₁ g₂ = pullback.snd f₁ f₂ ≫ i₂ :=
  pullback.lift_snd _ _ _

/-- **Fibre products of pullback squares** over a base change `gT : T' ⟶ T` form a pullback square. -/
theorem isPullback_pullbackMap {A₁ A₂ C₁ C₂ T A₁' A₂' C₁' C₂' T' : C}
    {a₁ : A₁ ⟶ C₁} {a₂ : A₂ ⟶ C₂} {t₁ : C₁ ⟶ T} {t₂ : C₂ ⟶ T} {fA₁ : A₁ ⟶ T} {fA₂ : A₂ ⟶ T}
    {a₁' : A₁' ⟶ C₁'} {a₂' : A₂' ⟶ C₂'} {t₁' : C₁' ⟶ T'} {t₂' : C₂' ⟶ T'} {fA₁' : A₁' ⟶ T'}
    {fA₂' : A₂' ⟶ T'} {g₁ : A₁' ⟶ A₁} {g₂ : A₂' ⟶ A₂} {h₁ : C₁' ⟶ C₁} {h₂ : C₂' ⟶ C₂} {gT : T' ⟶ T}
    (sq₁ : IsPullback g₁ a₁' a₁ h₁) (sq₂ : IsPullback g₂ a₂' a₂ h₂)
    (w₁ : t₁' ≫ gT = h₁ ≫ t₁) (w₂ : t₂' ≫ gT = h₂ ≫ t₂)
    (eg₁ : fA₁' ≫ gT = g₁ ≫ fA₁) (eg₂ : fA₂' ≫ gT = g₂ ≫ fA₂)
    (ej₁ : fA₁' ≫ 𝟙 T' = a₁' ≫ t₁') (ej₂ : fA₂' ≫ 𝟙 T' = a₂' ≫ t₂')
    (ek₁ : fA₁ ≫ 𝟙 T = a₁ ≫ t₁) (ek₂ : fA₂ ≫ 𝟙 T = a₂ ≫ t₂) :
    IsPullback (pullback.map fA₁' fA₂' fA₁ fA₂ g₁ g₂ gT eg₁ eg₂)
      (pullback.map fA₁' fA₂' t₁' t₂' a₁' a₂' (𝟙 T') ej₁ ej₂)
      (pullback.map fA₁ fA₂ t₁ t₂ a₁ a₂ (𝟙 T) ek₁ ek₂)
      (pullback.map t₁' t₂' t₁ t₂ h₁ h₂ gT w₁ w₂) := by
  have e₁' : fA₁' = a₁' ≫ t₁' := by simpa using ej₁
  have e₂' : fA₂' = a₂' ≫ t₂' := by simpa using ej₂
  refine IsPullback.of_isLimit' ⟨by ext <;> simp [sq₁.w, sq₂.w]⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s => pullback.lift
      (sq₁.lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ pullback.fst _ _) (by
        have := s.condition =≫ pullback.fst t₁ t₂
        simpa using this))
      (sq₂.lift (s.fst ≫ pullback.snd _ _) (s.snd ≫ pullback.snd _ _) (by
        have := s.condition =≫ pullback.snd t₁ t₂
        simpa using this))
      (by simp only [e₁', e₂', IsPullback.lift_snd_assoc, Category.assoc, pullback.condition]))
    (fun s => by
      apply pullback.hom_ext
      · simp only [Category.assoc, pbMap_fst_assoc, pbMap_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd, IsPullback.lift_fst, IsPullback.lift_snd]
      · simp only [Category.assoc, pbMap_fst_assoc, pbMap_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd, IsPullback.lift_fst, IsPullback.lift_snd])
    (fun s => by
      apply pullback.hom_ext
      · simp only [Category.assoc, pbMap_fst_assoc, pbMap_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd, IsPullback.lift_fst, IsPullback.lift_snd]
      · simp only [Category.assoc, pbMap_fst_assoc, pbMap_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd, IsPullback.lift_fst, IsPullback.lift_snd])
    (fun s m h₁' h₂' => by
      apply pullback.hom_ext
      · apply sq₁.hom_ext
        · simp only [Category.assoc, pbMap_fst_assoc, pbMap_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd, IsPullback.lift_fst, IsPullback.lift_snd]; simpa using h₁' =≫ pullback.fst fA₁ fA₂
        · simp only [Category.assoc, pbMap_fst_assoc, pbMap_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd, IsPullback.lift_fst, IsPullback.lift_snd]; simpa using h₂' =≫ pullback.fst t₁' t₂'
      · apply sq₂.hom_ext
        · simp only [Category.assoc, pbMap_fst_assoc, pbMap_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd, IsPullback.lift_fst, IsPullback.lift_snd]; simpa using h₁' =≫ pullback.snd fA₁ fA₂
        · simp only [Category.assoc, pbMap_fst_assoc, pbMap_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd, IsPullback.lift_fst, IsPullback.lift_snd]; simpa using h₂' =≫ pullback.snd t₁' t₂')

end PbMap

namespace CptSq

universe u

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_PairPullA =====
section

/-!
# S4-EtCup-A, STALK (P3) part A: `pullCongr` absorbed into `pullCompIso'`

* `pullCongr_refl_comp`, `pullCongr_refl_map` (term proofs);
* `pci'_congr_left` (its kernel check costs ~13 s on the laptop: the middle objects `(pull f ⋙ pull g).obj F` and
  `(pull g).obj ((pull f).obj F)` are reconciled by unfolding `pull`; it sits alone here to keep files under 60 s).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithB2T RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

section Coh

variable {Λ : Type} [CommRing Λ]

theorem pullCongr_refl_comp {A' B' : Scheme.{0}} {u : A' ⟶ B'} (p : u = u) (Y : EtSh Λ B') {W : EtSh Λ A'}
    (k : W ⟶ (pull u Λ).obj Y) : k ≫ (pullCongr Λ p).hom.app Y = k :=
  -- term proof: `simp [pullCongr]` cost 13 s of kernel time here
  (congrArg (fun y => k ≫ y) (rfl : (pullCongr Λ p).hom.app Y = 𝟙 _)).trans (Category.comp_id k)

theorem pullCongr_refl_map {A' B' D : Scheme.{0}} {u : A' ⟶ B'} (p : u = u) (g : D ⟶ A') (Y : EtSh Λ B')
    {W : EtSh Λ D} (k : W ⟶ (pull g Λ).obj ((pull u Λ).obj Y)) :
    k ≫ (pull g Λ).map ((pullCongr Λ p).hom.app Y) = k :=
  (congrArg (fun y => k ≫ (pull g Λ).map y) (rfl : (pullCongr Λ p).hom.app Y = 𝟙 _)).trans
    ((congrArg (fun y => k ≫ y) ((pull g Λ).map_id _)).trans (Category.comp_id k))

end Coh

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_PairPull =====
section

/-!
# S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change

For `gX : X' ⟶ X` over `gB : B' ⟶ B` (`hX : f' ≫ gB = gX ≫ f`), with `gXX : X' ×_{B'} X' ⟶ X ×_B X`:
* `pci'_congr_right` (`pci'_congr_left` and the `pullCongr_refl_*` lemmas are in `PairPullA`);
* `diagCoh`: the generic coherence for `Δ^* pr^*` (sections `d ≫ p = 𝟙`) under a base change square;
* `diagCoh'`: the same in the exact shape of the unfolded `fstCoh` goal (proofs implicit, plain objects);
* `pairPullGen`: generic P3 with all isos as variables (the instance abstracts `pullCompIso`/`pullCongr`);
* for any `γ` over `gX` (square proofs as arguments): `fstPull`, `sndPull`, `boxPull γ h1 h2 F G : γ^*(F ⊠ G) ⟶
  gX^*F ⊠ gX^*G`, `diagPull γ h E : gX^*Δ^*E ⟶ Δ'^*γ^*E` (plain components), `fstCoh`, `sndCoh`;
* **`pairPull`**: `gX^*(diagTens F G) ≫ pullTensMap = diagPull ≫ Δ'^*(boxPull) ≫ diagTens (gX^*F) (gX^*G)`;
* `pullPair e`: the pulled-back pairing `gX^*F ⊗ gX^*G ⟶ Λ`, and `pairPull_e` (the form STALK uses).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithB2T RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

section Coh

end Coh

section PairGen

end PairGen

section Gen

variable {Λ : Type} [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'}
  (gX : X' ⟶ X) (gB : B' ⟶ B) (hX : f' ≫ gB = gX ≫ f)

/-- `X' ×_{B'} X' ⟶ X ×_B X`. -/
abbrev gXX : pullback f' f' ⟶ pullback f f := pullback.map f' f' f f gX gX gB hX hX

theorem gXX_fst : gXX gX gB hX ≫ pullback.fst f f = pullback.fst f' f' ≫ gX :=
  pbMap_fst _ _ _ _ _ _ _ _ _

theorem gXX_snd : gXX gX gB hX ≫ pullback.snd f f = pullback.snd f' f' ≫ gX :=
  pbMap_snd _ _ _ _ _ _ _ _ _

theorem diag_gXX : dg f' ≫ gXX gX gB hX = gX ≫ dg f := by
  apply pullback.hom_ext
  · rw [Category.assoc, gXX_fst, dg_fst_assoc, Category.assoc, dg_fst,
      Category.comp_id]
  · rw [Category.assoc, gXX_snd, dg_snd_assoc, Category.assoc, dg_snd,
      Category.comp_id]

end Gen

section Par

/-! The pulled-back structure for any `γ : X' ×_{B'} X' ⟶ X ×_B X` over `gX` (e.g. `gXX` or `(q.prod q).gX`);
the square proofs are arguments, so that they stay syntactic (no abstracted nested proofs). -/

variable (Λ : Type) [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'}
  (gX : X' ⟶ X) (γ : pullback f' f' ⟶ pullback f f)

/-- `γ^* pr1^* F ⟶ pr1'^* gX^* F`. -/
def fstPull (h1 : γ ≫ pullback.fst f f = pullback.fst f' f' ≫ gX) (F : EtSh Λ X) :
    (pull γ Λ).obj ((pull (pullback.fst f f) Λ).obj F) ⟶
      (pull (pullback.fst f' f') Λ).obj ((pull gX Λ).obj F) :=
  (pullCompIso Λ γ (pullback.fst f f)).inv.app F ≫
    (pullCongr Λ h1).hom.app F ≫ (pullCompIso Λ (pullback.fst f' f') gX).hom.app F

/-- `γ^* pr2^* G ⟶ pr2'^* gX^* G`. -/
def sndPull (h2 : γ ≫ pullback.snd f f = pullback.snd f' f' ≫ gX) (G : EtSh Λ X) :
    (pull γ Λ).obj ((pull (pullback.snd f f) Λ).obj G) ⟶
      (pull (pullback.snd f' f') Λ).obj ((pull gX Λ).obj G) :=
  (pullCompIso Λ γ (pullback.snd f f)).inv.app G ≫
    (pullCongr Λ h2).hom.app G ≫ (pullCompIso Λ (pullback.snd f' f') gX).hom.app G

/-- **External product under base change**: `γ^*(F ⊠ G) ⟶ gX^*F ⊠ gX^*G`. -/
def boxPull (h1 : γ ≫ pullback.fst f f = pullback.fst f' f' ≫ gX)
    (h2 : γ ≫ pullback.snd f f = pullback.snd f' f' ≫ gX) (F G : EtSh Λ X) :
    (pull γ Λ).obj (boxT Λ F G) ⟶ boxT Λ ((pull gX Λ).obj F) ((pull gX Λ).obj G) :=
  pullTensMap Λ γ _ _ ≫ (fstPull Λ gX γ h1 F ⊗ₘ sndPull Λ gX γ h2 G)

/-- `gX^* Δ^* E ⟶ Δ'^* γ^* E` (plain components, no iso glue). -/
def diagPull (h : gX ≫ dg f = dg f' ≫ γ) (E : EtSh Λ (pullback f f)) :
    (pull gX Λ).obj ((pull (dg f) Λ).obj E) ⟶ (pull (dg f') Λ).obj ((pull γ Λ).obj E) :=
  (pullCompIso Λ gX (dg f)).inv.app E ≫ (pullCongr Λ h).hom.app E ≫
    (pullCompIso Λ (dg f') γ).hom.app E

end Par

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_SqCompB =====
section

/-!
# S4-EtCup-A, STALK (K2, L2b): `bcS` of a composite square

`bcS_comp`: `θ_B ≫ gB'^*(bcS q₁ F) ≫ bcS q₂ (gX₁^*F) = bcS (q₁.comp q₂) F ≫ R^n_!(c'')(θ_X)`, with `θ = pullCompIso'`.
Proof: `bcS_app`, `bcMorSq_natural`, `bcMorSq_paste` and `extS_comp`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1

universe u

/-- The paste of two base change maps, for abstract functors, with the functors `RE = E ⋙ R` in two spellings. -/
theorem bcS_comp_abs {X P B X' P' B' X'' P'' B'' : Type*} [Category X] [Category P] [Category B] [Category X']
    [Category P'] [Category B'] [Category X''] [Category P''] [Category B''] {E : X ⥤ P} {R : P ⥤ B} {E' : X' ⥤ P'}
    {R' : P' ⥤ B'} {E'' : X'' ⥤ P''} {R'' : P'' ⥤ B''} {GX : X ⥤ X'} {GP : P ⥤ P'} {GB : B ⥤ B'} {GX' : X' ⥤ X''}
    {GP' : P' ⥤ P''} {GB' : B' ⥤ B''} {GXc : X ⥤ X''} {GPc : P ⥤ P''} {GBc : B ⥤ B''} (κB : GBc ⟶ GB ⋙ GB')
    (κP : GPc ⟶ GP ⋙ GP') (κX : GXc ⟶ GX ⋙ GX') (b1 : ∀ M, GB.obj (R.obj M) ⟶ R'.obj (GP.obj M))
    (b2 : ∀ M, GB'.obj (R'.obj M) ⟶ R''.obj (GP'.obj M)) (bc : ∀ M, GBc.obj (R.obj M) ⟶ R''.obj (GPc.obj M))
    (hn : ∀ {M N : P'} (f : M ⟶ N), GB'.map (R'.map f) ≫ b2 N = b2 M ≫ R''.map (GP'.map f))
    (hb : ∀ M, κB.app (R.obj M) ≫ GB'.map (b1 M) ≫ b2 (GP.obj M) = bc M ≫ R''.map (κP.app M))
    (η1 : E ⋙ GP ⟶ GX ⋙ E') (η2 : E' ⋙ GP' ⟶ GX' ⋙ E'') (ηc : E ⋙ GPc ⟶ GXc ⋙ E'') (F : X)
    (hη : κP.app (E.obj F) ≫ GP'.map (η1.app F) ≫ η2.app (GX.obj F) = ηc.app F ≫ E''.map (κX.app F))
    {RE : X ⥤ B} (h1 : RE = E ⋙ R) {RE' : X' ⥤ B'} (h2 : RE' = E' ⋙ R') {RE'' : X'' ⥤ B''} (h3 : RE'' = E'' ⋙ R'')
    (β1 : RE ⋙ GB ⟶ GX ⋙ RE') (hβ1 : HEq (β1.app F) (b1 (E.obj F) ≫ R'.map (η1.app F)))
    (β2 : RE' ⋙ GB' ⟶ GX' ⋙ RE'') (hβ2 : HEq (β2.app (GX.obj F)) (b2 (E'.obj (GX.obj F)) ≫ R''.map (η2.app (GX.obj F))))
    (βc : RE ⋙ GBc ⟶ GXc ⋙ RE'') (hβc : HEq (βc.app F) (bc (E.obj F) ≫ R''.map (ηc.app F))) :
    κB.app (RE.obj F) ≫ GB'.map (β1.app F) ≫ β2.app (GX.obj F) = βc.app F ≫ RE''.map (κX.app F) := by
  subst h1 h2 h3
  have e1 : β1.app F = b1 (E.obj F) ≫ R'.map (η1.app F) := eq_of_heq hβ1
  have e2 : β2.app (GX.obj F) = b2 (E'.obj (GX.obj F)) ≫ R''.map (η2.app (GX.obj F)) := eq_of_heq hβ2
  have ec : βc.app F = bc (E.obj F) ≫ R''.map (ηc.app F) := eq_of_heq hβc
  have h4 : GB'.map (R'.map (η1.app F)) ≫ b2 (E'.obj (GX.obj F)) =
    b2 (GP.obj (E.obj F)) ≫ R''.map (GP'.map (η1.app F)) := hn (η1.app F)
  have h5 := hb (E.obj F)
  have h6 := congrArg R''.map hη
  rw [R''.map_comp, R''.map_comp, R''.map_comp] at h6
  rw [e1, e2, ec, GB'.map_comp, Category.assoc, Category.assoc]
  erw [reassoc_of% h4, reassoc_of% h5]
  erw [h6]
  rfl

namespace CptSq

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_KSt =====
section

/-!
# S4-EtCup-A, STALK (K2, ★'): two base changes around a commutative square, inverse form

`CptSq.bcS_sq_iso`: `CptSq.bcS_sq` with the two horizontal `bcS` replaced by abstract isomorphisms `B`, `B'`
(KERNEL RULE s14: variables + `HEq`), the pull coherences by `Mate.sqQ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

theorem starIso_alg {C : Type*} [Category C] {A B D E G : C} (b : A ≅ B) (b' : E ≅ G) (q : B ⟶ D)
    (r : D ⟶ G) (t : A ⟶ E) (H : b.hom ≫ q ≫ r = t ≫ b'.hom) : b.inv ≫ t = q ≫ r ≫ b'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc q, ← Category.assoc, Iso.eq_comp_inv, H]

namespace CptSq

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjNatL =====
section

/-!
# S4-EtPBC-C4, part 14: naturality of the projection morphism in `L`

`lam_natural_N`, `kappaE_natural`, `kappaIso_natural_L`, and
`projMor_natural_L`: `(R^q f_! F ◁ ψ) ≫ projMor L' F = projMor L F ≫ R^q f_!(F ◁ f^*ψ)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ]

theorem inv_pullTensMap_natural_right {X Y : Scheme.{u}} (f : X ⟶ Y) (A : EtSh Λ Y) {N N' : EtSh Λ Y}
    (χ : N ⟶ N') :
    ((pull f Λ).obj A ◁ (pull f Λ).map χ) ≫ inv (pullTensMap Λ f A N') =
      inv (pullTensMap Λ f A N) ≫ (pull f Λ).map (A ◁ χ) := by
  rw [IsIso.comp_inv_eq, Category.assoc, pullTensMap_natural_right, IsIso.inv_hom_id_assoc]

section Open

variable {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j]

theorem lamMap_natural_N (F : EtSh Λ X) {N N' : EtSh Λ Z} (χ : N ⟶ N') :
    (F ◁ (pull j Λ).map χ) ≫ lamMap j F N' = lamMap j F N ≫ (res j Λ).map ((lsh j Λ).obj F ◁ χ) := by
  have h3 := inv_pullTensMap_natural_right j ((lsh j Λ).obj F) χ
  have h4 := (pullIsoRes j Λ).hom.naturality ((lsh j Λ).obj F ◁ χ)
  unfold lamMap
  rw [whisker_exchange_assoc, reassoc_of% h3, h4]
  simp only [Category.assoc]

theorem lam_natural_N (F : EtSh Λ X) {N N' : EtSh Λ Z} (χ : N ⟶ N') :
    (lsh j Λ).map (F ◁ (pull j Λ).map χ) ≫ lam j F N' = lam j F N ≫ ((lsh j Λ).obj F ◁ χ) := by
  apply ((lshAdj j Λ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [lam, Equiv.apply_symm_apply]
  exact lamMap_natural_N j F χ

theorem inv_lam_natural_N (F : EtSh Λ X) {N N' : EtSh Λ Z} (χ : N ⟶ N') [IsIso (lam j F N)]
    [IsIso (lam j F N')] :
    ((lsh j Λ).obj F ◁ χ) ≫ inv (lam j F N') = inv (lam j F N) ≫ (lsh j Λ).map (F ◁ (pull j Λ).map χ) := by
  rw [IsIso.comp_inv_eq, Category.assoc, lam_natural_N, IsIso.inv_hom_id_assoc]

end Open

section Comp

variable {P B : Scheme.{u}} (g : P ⟶ B)

theorem projGen_comp_natural_L {L L' : EtSh Λ B} (ψ : L ⟶ L') [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull g Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull g Λ).obj L)).PreservesMonomorphisms] [(tensorRight L').PreservesHomology]
    [(tensorRight ((pull g Λ).obj L')).PreservesHomology]
    [(tensorRight ((pull g Λ).obj L')).PreservesMonomorphisms] (q : ℕ) (W : EtSh Λ P) {V V' : EtSh Λ P}
    (κ : W ⊗ (pull g Λ).obj L ⟶ V) (κ' : W ⊗ (pull g Λ).obj L' ⟶ V') (χ : V ⟶ V')
    (h : (W ◁ (pull g Λ).map ψ) ≫ κ' = κ ≫ χ) :
    (((push g Λ).rightDerived q).obj W ◁ ψ) ≫ (projGen Λ g L' q W ≫ ((push g Λ).rightDerived q).map κ') =
      (projGen Λ g L q W ≫ ((push g Λ).rightDerived q).map κ) ≫ ((push g Λ).rightDerived q).map χ := by
  rw [reassoc_of% (projGen_natural_L Λ g ψ q W), ← Functor.map_comp, h, Functor.map_comp,
    Category.assoc]

end Comp

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_KapBCC =====
section

/-!
# Base change of the extension-by-zero tensor iso (KapBC, part C)

(*) `kapBC_ext`: `kappaIso` commutes with base change along `g`, through `projTc` (the `sqQ` form of the
projection-formula base change), `itExtNat` (base change of `c.ext`) and `bcTens`. The proof unfolds
`itExtNat` (`itExtNat_hom_app`) and `kappaIso` (`kappaIso_hom`), moves the cells past each other with
whisker exchange, `projCell` naturality and `projCell_bcCell`, and reduces under `push (itCpt c g).i`
to `kapBC_core`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact.PushBC

universe u

theorem kc_natR_assoc {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    (P : C ⥤ D) (L : D) (L' : C) (α : P ⋙ tensorRight L ⟶ tensorRight L' ⋙ P) {A A' : C} (φ : A ⟶ A')
    {T : D} (r : P.obj (A' ⊗ L') ⟶ T) :
    (P.map φ ▷ L) ≫ α.app A' ≫ r = α.app A ≫ P.map (φ ▷ L') ≫ r := by
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ r) (α.naturality φ)

theorem kc_natC_assoc {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
    (F₁ : C₁ ⥤ C₂) (G₁ : C₂ ⥤ C₄) (H₁ : C₁ ⥤ C₃) (K₁ : C₃ ⥤ C₄) (α : F₁ ⋙ G₁ ⟶ H₁ ⋙ K₁)
    {A A' : C₁} (φ : A ⟶ A') {T : C₄} (r : K₁.obj (H₁.obj A') ⟶ T) :
    G₁.map (F₁.map φ) ≫ α.app A' ≫ r = α.app A ≫ K₁.map (H₁.map φ) ≫ r := by
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ r) (α.naturality φ)

theorem kc_wxc2 {C E₁ E₂ : Type*} [Category C] [MonoidalCategory C] [Category E₁] [Category E₂]
    (G₁ : E₁ ⥤ E₂) (G₂ : E₂ ⥤ C) (m : E₁) {W X Z Z' : C} (φ : W ⟶ X) (σ : (G₁ ⋙ G₂).obj m ⟶ Z)
    (t : Z ⟶ Z') {T : C} (r : X ⊗ Z' ⟶ T) :
    (W ◁ σ) ≫ (φ ▷ Z) ≫ (X ◁ t) ≫ r = (φ ▷ G₂.obj (G₁.obj m)) ≫ (X ◁ (σ ≫ t)) ≫ r := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
  all_goals rfl

theorem kc_pre2 {C : Type*} [Category C] {P Q R S : C} (a : P ⟶ Q) (b : Q ⟶ R) {x y : R ⟶ S} (h : x = y) :
    a ≫ b ≫ x = a ≫ b ≫ y := by rw [h]

theorem kc_pmap54 {C D : Type*} [Category C] [Category D] (P : C ⥤ D) {X₀ X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ Y₃ : C}
    {a₁ : X₀ ⟶ X₁} {a₂ : X₁ ⟶ X₂} {a₃ : X₂ ⟶ X₃} {a₄ : X₃ ⟶ X₄} {a₅ : X₄ ⟶ X₅}
    {b₁ : X₀ ⟶ Y₁} {b₂ : Y₁ ⟶ Y₂} {b₃ : Y₂ ⟶ Y₃} {b₄ : Y₃ ⟶ X₅}
    (h : a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ = b₁ ≫ b₂ ≫ b₃ ≫ b₄) :
    P.map a₁ ≫ P.map a₂ ≫ P.map a₃ ≫ P.map a₄ ≫ P.map a₅ = P.map b₁ ≫ P.map b₂ ≫ P.map b₃ ≫ P.map b₄ := by
  simp only [← Functor.map_comp, h]

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsAlgClosed K]

section Cells

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem kc_pnL_assoc {L L' : EtSh Λ Y} (ψ : L ⟶ L') (A : EtSh Λ X) {T : EtSh Λ Y}
    (r : (push f Λ).obj (A ⊗ (pull f Λ).obj L') ⟶ T) :
    ((push f Λ).obj A ◁ ψ) ≫ (projCell Λ f L').app A ≫ r =
      (projCell Λ f L).app A ≫ (push f Λ).map (A ◁ (pull f Λ).map ψ) ≫ r := by
  rw [← Category.assoc, projCell_natural_L, Category.assoc]

variable {Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h' : Xs ⟶ Ys) (w : h' ≫ ιY = ιX ≫ f)

theorem kc_pbc_assoc (L : EtSh Λ Y) (A : EtSh Λ X) {T : EtSh Λ Ys}
    (r : (push h' Λ).obj ((pull ιX Λ).obj A ⊗ (pull h' Λ).obj ((pull ιY Λ).obj L)) ⟶ T) :
    pullTensMap Λ ιY ((push f Λ).obj A) L ≫ ((bcCell Λ ιX ιY f h' w).app A ▷ (pull ιY Λ).obj L) ≫
      (projCell Λ h' ((pull ιY Λ).obj L)).app ((pull ιX Λ).obj A) ≫ r =
    (pull ιY Λ).map ((projCell Λ f L).app A) ≫ (bcCell Λ ιX ιY f h' w).app (A ⊗ (pull f Λ).obj L) ≫
      (push h' Λ).map (pullTensMap Λ ιX A ((pull f Λ).obj L) ≫
        ((pull ιX Λ).obj A ◁ (Mate.sqQ ιX ιY f h' w).inv.app L)) ≫ r := by
  have e := congrArg (· ≫ r) (projCell_bcCell Λ ιX ιY f h' w L A)
  simpa only [Category.assoc] using e

end Cells

variable {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B)

theorem itExtNat_eq : itExtNat Λ c g = (Functor.associator (lsh c.j Λ) (push c.i Λ) (pull (itgP c g) Λ) ≪≫
    Functor.isoWhiskerLeft (lsh c.j Λ) (itClosedNat Λ c g) ≪≫
    (Functor.associator (lsh c.j Λ) (pull (itgZ c g) Λ) (push (itCpt c g).i Λ)).symm ≪≫
    Functor.isoWhiskerRight (lshPullBC Λ c.j (itgZ c g)) (push (itCpt c g).i Λ) ≪≫
    Functor.associator (pull (pullback.fst c.j (itgZ c g)) Λ) (lsh (pullback.snd c.j (itgZ c g)) Λ)
      (push (itCpt c g).i Λ)) := rfl

theorem itClosedNat_hom2 (w : (itCpt c g).i ≫ itgP c g = itgZ c g ≫ c.i) :
    (itClosedNat Λ c g).hom = bcCell Λ (itgZ c g) (itgP c g) c.i (itCpt c g).i w := rfl

variable (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]

theorem kappaIso_hom (F : EtSh Λ X) (L : EtSh Λ B)
    [IsIso (lam c.j F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)))] :
    (kappaIso c gP F L).hom = (projCell Λ c.i ((pull c.fbar Λ).obj L)).app ((lsh c.j Λ).obj F) ≫
      (push c.i Λ).map (inv (lam c.j F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)))) ≫
      (push c.i Λ).map ((lsh c.j Λ).map (F ◁ (kappaE Λ c L).hom)) := by
  unfold kappaIso
  simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, whiskerLeftIso_hom,
    Functor.map_comp]

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtCupA_KKapC =====
section

/-!
# S4-EtCup-A, STALK (K1b, part C): `kappaIso` commutes with `extS` of a `CptSq`

**`kapSq_ext`** (the `CptSq` form of C4's `kapBC_ext`): for `q : CptSq c' c gB`,
`projTc(gP, gB) ≫ (extS F ▷ _) ≫ κ_{c'}(gX^*F, gB^*L) = gP^*(κ_c(F, L)) ≫ extS (F ⊗ f^*L) ≫ c'.ext(bcTensS)`.
Proof as in C4: the `i`-part by `kc_pbc_assoc` (C4 `projCell_bcCell`, any square; `pullPushSq_hom_eq`), the
`j`-part by `kapSq_core` (`lamCell`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsAlgClosed K]

/-- `kc_natR_assoc` with the middle object written `P.obj (A ⊗ L')` (not `(tensorRight L' ⋙ P).obj A`), so
that later steps meet the `⊗` form syntactically (the kernel unfolds the monoidal structure otherwise). -/
theorem kc_natR_assoc' {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    (P : C ⥤ D) (L : D) (L' : C) (α : P ⋙ tensorRight L ⟶ tensorRight L' ⋙ P) {A A' : C} (φ : A ⟶ A')
    {T : D} (r : P.obj (A' ⊗ L') ⟶ T) :
    (P.map φ ▷ L) ≫ α.app A' ≫ r = CategoryStruct.comp (Y := P.obj (A ⊗ L')) (α.app A) (P.map (φ ▷ L') ≫ r) :=
  kc_natR_assoc P L L' α φ r

namespace CptSq

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjMorBCa =====
section

/-!
# Helpers for the base change of the projection morphism (S4-EtPBC-C4, obligation (10))

`kc_bcAlg` (generic algebra of the base-change square), `kc_pmap3` (functor image of a three-step
equation) and `bcMor_eq_it` (`bcMor_eq` restated through `itCpt`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact.PushBC

universe u

/-- The algebra of the base-change square of the projection morphism (generic form). -/
theorem kc_bcAlg {C₀ C : Type*} [Category C₀] [Category C] [MonoidalCategory C] (G : C₀ ⥤ C)
    {X₀ X₁ X₂ : C₀} {P Q Q' Lg T₀ T₁ T Y U V : C}
    {pT : G.obj X₀ ⟶ P ⊗ Lg} {s1 : P ⟶ Q} {e : Q ⟶ Q'} {pg' : Q' ⊗ Lg ⟶ T₁} {k' : T₁ ⟶ T}
    {pg : X₀ ⟶ X₁} {k : X₁ ⟶ X₂} {s2 : G.obj X₂ ⟶ U} {e2 : U ⟶ V} {b : V ⟶ T}
    {pg'' : Q ⊗ Lg ⟶ T₀} {n : T₀ ⟶ T₁} {s1' : G.obj X₁ ⟶ Y} {t : Y ⟶ T₀} {m : Y ⟶ U}
    (hN : (e ▷ Lg) ≫ pg' = pg'' ≫ n)
    (hB : pT ≫ (s1 ▷ Lg) ≫ pg'' = G.map pg ≫ s1' ≫ t)
    (hS : G.map k ≫ s2 = s1' ≫ m)
    (hK : t ≫ n ≫ k' = m ≫ e2 ≫ b) :
    pT ≫ ((s1 ≫ e) ▷ Lg) ≫ (pg' ≫ k') = G.map (pg ≫ k) ≫ (s2 ≫ e2) ≫ b := by
  simp only [comp_whiskerRight, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hN, reassoc_of% hB, hK, reassoc_of% hS]

/-- `P.map` of a three-step equation whose last step is `Q.map c`. -/
theorem kc_pmap3 {C D E : Type*} [Category C] [Category D] [Category E] (P : C ⥤ D) (Q : E ⥤ C)
    {X₀ X₁ X₂ Y₁ : C} {Z₂ Z₃ : E} {a₁ : X₀ ⟶ X₁} {a₂ : X₁ ⟶ X₂} {a₃ : X₂ ⟶ Q.obj Z₃}
    {b₁ : X₀ ⟶ Y₁} {b₂ : Y₁ ⟶ Q.obj Z₂} {c : Z₂ ⟶ Z₃}
    (h : a₁ ≫ a₂ ≫ a₃ = b₁ ≫ b₂ ≫ Q.map c) :
    P.map a₁ ≫ P.map a₂ ≫ P.map a₃ = P.map b₁ ≫ P.map b₂ ≫ (Q ⋙ P).map c := by
  simp only [Functor.comp_map, ← Functor.map_comp, h]

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtCupA_KPIso =====
section

/-!
# S4-EtCup-A, STALK (K1d): the projection-formula isomorphism commutes with `bcS` of a `CptSq`

`projIso_bcS` / `projIso_bcS_inv`: `projMor_bcS` for `projIso` (towers, free closed stalks; `gP := c.fbar ≫ gS`,
`gP' := c'.fbar ≫ gS'`), and the same square with both `projIso`s inverted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact

/-- Inverting the two isomorphisms of a commutative square. -/
theorem kk_inv {C : Type*} [Category C] {A B A' B' : C} (P : A ≅ B) (P' : A' ≅ B') {u : A ⟶ A'}
    {v : B ⟶ B'} (h : u ≫ P'.hom = P.hom ≫ v) : P.inv ≫ u = v ≫ P'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

namespace CptSq

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_KRel =====
section

/-!
# S4-EtCup-A, STALK (K2): base change of "projection formula, then base change"

`CptSq.kunRel_gen`: the base change of `J = P⁻¹ ≪≫ (B⁻¹ ▷ L)` for abstract projection isos `P` and base change
isos `B` (KERNEL RULE s14: variables + `HEq`); instance `kunRelIso` in `Def_RP_EtCupA_KRelB`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

theorem kunRel_alg {C : Type*} [Category C] {A A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : C}
    (p1 : A ⟶ A1) (bL : A1 ⟶ A2) (t2 : A2 ⟶ A3) (Θ : A3 ⟶ A4) (t1 : A1 ⟶ A5) (b' : A5 ⟶ A3) (β : A5 ⟶ A6)
    (r : A6 ⟶ A7) (B2 : A7 ⟶ A4) (βT : A ⟶ A8) (s : A8 ⟶ A9) (i0 : A9 ⟶ A6) (rφ : A9 ⟶ A10) (i2 : A10 ⟶ A7)
    (hn : bL ≫ t2 = t1 ≫ b') (hs : b' ≫ Θ = β ≫ r ≫ B2) (hP : p1 ≫ t1 ≫ β = βT ≫ s ≫ i0)
    (hk : i0 ≫ r = rφ ≫ i2) : (p1 ≫ bL) ≫ t2 ≫ Θ = βT ≫ (s ≫ rφ) ≫ i2 ≫ B2 := by
  rw [Category.assoc, reassoc_of% hn, hs, reassoc_of% hP, reassoc_of% hk]
  simp only [Category.assoc]

namespace CptSq

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_KCoh =====
section

/-!
# S4-EtCup-A, STALK (K2): `bcTensIsoS` is the plain pull square iso

`kapCoh`: three pull squares paste (all maps variables); `CptSq.bcTensIsoS_eq q L hX :
(bcTensIsoS Λ q L).hom = (Mate.sqQ f' f gB q.gX hX).hom.app L`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

theorem kapCoh_alg {C : Type*} [Category C] {A0 A B E G H I Z I' : C} (x1 : A ≅ B) (x2 : A0 ≅ A) (s1 : B ⟶ E)
    (j2 : E ⟶ G) (y1 : H ≅ G) (s12 : A ⟶ H) (s3 : H ⟶ I) (s : A0 ⟶ Z) (y2 : Z ≅ I) (s3' : G ⟶ I') (y3 : I ≅ I')
    (pA : x1.hom ≫ s1 ≫ j2 = s12 ≫ y1.hom) (pB : x2.hom ≫ s12 ≫ s3 = s ≫ y2.hom)
    (n : s3 ≫ y3.hom = y1.hom ≫ s3') : (x1.inv ≫ x2.inv) ≫ s = s1 ≫ (j2 ≫ s3') ≫ y3.inv ≫ y2.inv := by
  have e1 : s1 ≫ j2 = x1.inv ≫ s12 ≫ y1.hom := by rw [← pA, Iso.inv_hom_id_assoc]
  have e2 : s3' = y1.inv ≫ s3 ≫ y3.hom := by rw [n, Iso.inv_hom_id_assoc]
  have e3 : s = x2.hom ≫ s12 ≫ s3 ≫ y2.inv := by
    rw [← cancel_mono y2.hom, ← pB]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, Category.assoc j2, reassoc_of% e1, e2, e3]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

section Gen

variable {Λ : Type} [CommRing Λ] {X' Z' P' B' X Z P B : Scheme.{0}} {j : X ⟶ Z} {i : Z ⟶ P} {fb : P ⟶ B}
  {f : X ⟶ B} {j' : X' ⟶ Z'} {i' : Z' ⟶ P'} {fb' : P' ⟶ B'} {f' : X' ⟶ B'} {gX : X' ⟶ X} {gZ : Z' ⟶ Z}
  {gP : P' ⟶ P} {gB : B' ⟶ B}

theorem pciInv0 {A A' C : Scheme.{0}} (p : A ⟶ A') (c : A' ⟶ C) (pc : A ⟶ C) (h : p ≫ c = pc) :
    (pullCompIso Λ p c).inv ≫ (pullCongr Λ h).hom = (pullCompIso' Λ p c pc h.symm).inv :=
  rfl

end Gen

namespace CptSq

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_KRelB =====
section

/-!
# S4-EtCup-A, STALK (K2): `kunRelIso` commutes with base change

* `boxSq`: `γ^*(K1 ⊠ K2) ⟶ g1^*K1 ⊠ g2^*K2` for a map `γ` of fibre products over `(g1, g2)`;
* **`kunRelIso_bc`**: `kunRelIso` commutes with the `bcS` of `q1.bc h2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

section Box

variable (Λ : Type) [CommRing Λ] {S S' X1 X2 X1' X2' : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} {f1' : X1' ⟶ S'}
  {f2' : X2' ⟶ S'} (g1 : X1' ⟶ X1) (g2 : X2' ⟶ X2) (γ : pullback f1' f2' ⟶ pullback f1 f2)

/-- **External product under base change** `γ^*(K1 ⊠ K2) ⟶ g1^*K1 ⊠ g2^*K2`. -/
def boxSq (h1 : γ ≫ pullback.fst f1 f2 = pullback.fst f1' f2' ≫ g1)
    (h2 : γ ≫ pullback.snd f1 f2 = pullback.snd f1' f2' ≫ g2) (K1 : EtSh Λ X1) (K2 : EtSh Λ X2) :
    (pull γ Λ).obj (boxT Λ K1 K2) ⟶ boxT Λ ((pull g1 Λ).obj K1) ((pull g2 Λ).obj K2) :=
  pullTensMap Λ γ _ _ ≫
    ((Mate.sqQ (Λ := Λ) (pullback.fst f1' f2') (pullback.fst f1 f2) g1 γ h1).hom.app K1 ⊗ₘ
      (Mate.sqQ (Λ := Λ) (pullback.snd f1' f2') (pullback.snd f1 f2) g2 γ h2).hom.app K2)

end Box

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K5a =====
section

/-!
# S4-EtCup-A, STALK (K5): the Künneth row under base change, algebra and the relative term

* `kunIso_alg`, `kunRow_alg`: the two diagram chases;
* `tensSwap_pull`, `tensSwap_nat`: `tensSwap` under pullback and its naturality;
* `boxSq_congr`: `boxSq` does not depend on the spelling of the map of fibre products.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

section Swap

variable (Λ : Type) [CommRing Λ]

variable {S S' X1 X2 X1' X2' : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} {f1' : X1' ⟶ S'}
  {f2' : X2' ⟶ S'} (g1 : X1' ⟶ X1) (g2 : X2' ⟶ X2)

theorem boxSq_congr {γ0 γ : pullback f1' f2' ⟶ pullback f1 f2} (e : γ0 = γ)
    (h1 : γ0 ≫ pullback.fst f1 f2 = pullback.fst f1' f2' ≫ g1)
    (h2 : γ0 ≫ pullback.snd f1 f2 = pullback.snd f1' f2' ≫ g2)
    (h1' : γ ≫ pullback.fst f1 f2 = pullback.fst f1' f2' ≫ g1)
    (h2' : γ ≫ pullback.snd f1 f2 = pullback.snd f1' f2' ≫ g2) (K1 : EtSh Λ X1) (K2 : EtSh Λ X2) :
    (pullCongr Λ e).hom.app (boxT Λ K1 K2) ≫ boxSq Λ g1 g2 γ h1' h2' K1 K2 = boxSq Λ g1 g2 γ0 h1 h2 K1 K2 := by
  subst e
  exact Category.id_comp _

end Swap

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Nb =====
section

/-!
# S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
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
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

theorem lerayNat_alg {X Y : Type*} [Category X] [Category Y] (G : X ⥤ Y) {A A' B B' : Y} {M M' L L' : X} (a : A ⟶ A')
    (b : B ⟶ B') (x : M ⟶ M') (y : L ⟶ L') (u : A ≅ B) (u' : A' ≅ B') (v : B ≅ G.obj M) (v' : B' ≅ G.obj M')
    (k : M ≅ L) (k' : M' ≅ L') (h1 : a ≫ u'.hom = u.hom ≫ b) (h2 : b ≫ v'.hom = v.hom ≫ G.map x)
    (h3 : x ≫ k'.hom = k.hom ≫ y) :
    a ≫ (u' ≪≫ v' ≪≫ G.mapIso k').hom = (u ≪≫ v ≪≫ G.mapIso k).hom ≫ G.map y := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, ← G.map_comp, h3, G.map_comp]

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))

theorem rderPr_nat {F F' : EtSh Λ (pullback f0 g)} (ψ : F ⟶ F') (n : ℕ) :
   ((push (c0.prod d).fbar Λ).rightDerived n).map (((c0.prod d).ext Λ).map ψ) ≫ ((rderPrIso c0 d n).app (((c0.prod d).ext Λ).obj F')).hom =
    ((rderPrIso c0 d n).app (((c0.prod d).ext Λ).obj F)).hom ≫ ((push (prodPr c0 d) Λ ⋙ push d.fbar Λ).rightDerived n).map (((c0.prod d).ext Λ).map ψ) :=
  (rderPrIso c0 d n).hom.naturality (((c0.prod d).ext Λ).map ψ)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K5b =====
section

/-!
# S4-EtCup-A, STALK (K5): the relative term of the Künneth row under base change

* `kunW`: the comparison `h2^*(K2 ⊗ f2^*L) ⟶ h2^*K2 ⊗ f2'^*L'` for `φ : h^*L ⟶ L'`;
* **`kunRow_bc`**: `kunRelIso ≫ tensSwap` commutes with base change.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

section W

variable (Λ : Type) [CommRing Λ] {S S' X2 X2' : Scheme.{0}} {f2 : X2 ⟶ S} {f2' : X2' ⟶ S'} {g : S' ⟶ S}
  (h2 : X2' ⟶ X2) (hY : h2 ≫ f2 = f2' ≫ g)

/-- The comparison `h2^*(K2 ⊗ f2^*L) ⟶ h2^*K2 ⊗ f2'^*L'` induced by `φ : g^*L ⟶ L'`. -/
def kunW (K2 : EtSh Λ X2) (L : EtSh Λ S) {L' : EtSh Λ S'} (φ : (pull g Λ).obj L ⟶ L') :
    (pull h2 Λ).obj (K2 ⊗ (pull f2 Λ).obj L) ⟶ (pull h2 Λ).obj K2 ⊗ (pull f2' Λ).obj L' :=
  pullTensMap Λ h2 K2 ((pull f2 Λ).obj L) ≫
    ((pull h2 Λ).obj K2 ◁ ((Mate.sqQ (Λ := Λ) f2' f2 g h2 hY).hom.app L ≫ (pull f2' Λ).map φ))

theorem kunW_eq (K2 : EtSh Λ X2) (L : EtSh Λ S) {L' : EtSh Λ S'} (φ : (pull g Λ).obj L ⟶ L') :
    kunW Λ h2 hY K2 L φ = pullTensMap Λ h2 K2 ((pull f2 Λ).obj L) ≫
    ((pull h2 Λ).obj K2 ◁ ((Mate.sqQ (Λ := Λ) f2' f2 g h2 hY).hom.app L ≫ (pull f2' Λ).map φ)) := rfl

end W

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K5c =====
section

/-!
# S4-EtCup-A, STALK (K5): the projection formula term of the Künneth row under base change

* **`projInv_bc`**: `projIso⁻¹` commutes with base change, with a coefficient map `φ : g^*L ⟶ L'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

/-- The chase of `projInv_bc`. -/
theorem projInv_alg {C : Type*} [Category C] {A B T T1 V V1 M1 M2 : C} (pI : A ⟶ B) (t : B ⟶ T) (r : T ⟶ T1) (f : T1 ⟶ V)
    (b : A ⟶ M1) (β : M1 ⟶ M2) (pI1 : M2 ⟶ T1) (H : pI ≫ t ≫ r = b ≫ β ≫ pI1) (y : M2 ⟶ V1) (pI2 : V1 ⟶ V)
    (hn : pI1 ≫ f = y ≫ pI2) (w : M1 ⟶ V1) (hw : w = β ≫ y) (z : T ⟶ V) (hz : z = r ≫ f) :
    pI ≫ t ≫ z = b ≫ w ≫ pI2 := by
  subst hw hz
  rw [Category.assoc, ← hn, ← reassoc_of% H]

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MHa =====
section

/-!
# S4-EtCup-A, STALK (K3): base change of relative Leray for three commuting squares of schemes

* `cell_tail`: the base change cell of a composite is the paste of the cells;
* **`relLeray_sq`**: `relLeray_gen` for the squares `(pi, pi')` and `(fb, fb')`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

theorem push_pfl {X Y : Scheme.{0}} (f : X ⟶ Y) : PreservesFiniteLimits (push f Λ) :=
  haveI := (pullAdj f Λ).rightAdjoint_preservesLimits
  inferInstance

theorem push_pinj {X Y : Scheme.{0}} (f : X ⟶ Y) : (push f Λ).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (pullAdj f Λ)

section Sq

end Sq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MEc =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): the characterisation of `keyIso`

* **`keyIso_chi`**: the restriction of `keyIso` along `d.j ≫ d.i` is the base change morphism of `sqK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

/-- Algebra of `keyIso_chi` (the middle object has two spellings `M`, `M'`). -/
theorem keyFin_alg {B C : Type*} [Category B] [Category C] (J : B ⥤ C) {A0 O T : C} {B0 M M' : B} (hM : M = M')
    (k : A0 ⟶ T) (pc : A0 ⟶ J.obj B0) (m : J.obj B0 ⟶ T) (hk : k = pc ≫ m) (a : B0 ⟶ M) (o : J.obj M ⟶ O)
    (η : O ⟶ T) (hm : m = J.map a ≫ o ≫ η) (a' : B0 ⟶ M') (ha : HEq a a') (o' : J.obj M' ⟶ O) (ho : HEq o o')
    {Q : C} (b : A0 ⟶ Q) (r : Q ⟶ O) (hs : pc ≫ J.map a' ≫ o' = b ≫ r) : k = b ≫ r ≫ η := by
  subst hM
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq ho
  rw [hk, hm, reassoc_of% hs]

section Chi

end Chi

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MNa =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): **`keyIso_nat`**, the naturality of `keyIso` in the sheaf
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

/-- Algebra of `keyIso_nat`. -/
theorem keyNat_alg {X Y P : Type*} [Category X] [Category Y] [Category P] (RP : X ⥤ P) (RY : X ⥤ Y) (E : P ⥤ Y)
    {U : X ⥤ X} (bW : RP ⋙ E ⟶ U ⋙ RY) (i : U ≅ 𝟭 X) {F F' : X} (ψ : F ⟶ F') {D D' : P} (key : RP.obj F ⟶ D)
    (key' : RP.obj F' ⟶ D') (y : D ⟶ D') {T T' : Y} (τ : E.obj D ⟶ T) (τ' : E.obj D' ⟶ T') (v : T ⟶ T')
    (η : RY.obj F ⟶ T) (η' : RY.obj F' ⟶ T') (hk : E.map key ≫ τ = bW.app F ≫ RY.map (i.hom.app F) ≫ η)
    (hk' : E.map key' ≫ τ' = bW.app F' ≫ RY.map (i.hom.app F') ≫ η') (hτ : E.map y ≫ τ' = τ ≫ v)
    (hη : RY.map ψ ≫ η' = η ≫ v) : E.map (RP.map ψ ≫ key') ≫ τ' = E.map (key ≫ y) ≫ τ' := by
  have h1 : E.map (RP.map ψ) ≫ bW.app F' = bW.app F ≫ RY.map (U.map ψ) := bW.naturality ψ
  have h2 : U.map ψ ≫ i.hom.app F' = i.hom.app F ≫ ψ := i.hom.naturality ψ
  rw [E.map_comp, E.map_comp, Category.assoc, Category.assoc, hk', hτ, reassoc_of% hk, reassoc_of% h1,
    ← RY.map_comp_assoc, h2, RY.map_comp, Category.assoc, hη]

section Nat

end Nat

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MN =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso` with a coefficient map

* **`keyIso_bc_psi`**: base change of `keyIso` followed by a map `ψ` of the coefficients.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

/-- Algebra of `keyIso_bc_psi`. -/
theorem keyPsi_alg {Y Z P : Type*} [Category Y] [Category Z] [Category P] (I : Z ⥤ P) (L : Y ⥤ Z) {A B B1 C1 : P}
    {G G1 G2 : Y} (a : A ⟶ B) (x : B ⟶ I.obj (L.obj G)) (b : G ⟶ G1) (c : G1 ⟶ G2) (bc : G ⟶ G2) (hbc : bc = b ≫ c)
    (β : A ⟶ B1) (key' : B1 ⟶ I.obj (L.obj G1)) (r : B1 ⟶ C1) (key'' : C1 ⟶ I.obj (L.obj G2))
    (h : a ≫ x ≫ I.map (L.map b) = β ≫ key') (hn : r ≫ key'' = key' ≫ I.map (L.map c)) :
    a ≫ x ≫ I.map (L.map bc) = β ≫ r ≫ key'' := by
  subst hbc
  rw [hn, ← reassoc_of% h, L.map_comp, I.map_comp]

section Bc

end Bc

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MHk0 =====
section

/-!
# S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`

* `fin_heq`: an identity of composites, with every object in two spellings;
* `keyP`: `keyIso` with its source spelled with `prodPr`;
* `sqKP_tail`, `midBc`.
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
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

/-- Transport of a commutative square along other spellings of its objects. -/
theorem fin_heq {C : Type*} [Category C] {A0 A1 A2 A3 B0 B1 B2 B3 : C} (h0 : A0 = B0) (h1 : A1 = B1) (h2 : A2 = B2)
    (h3 : A3 = B3) (u : A0 ⟶ A1) (t : A1 ⟶ A2) (s : A0 ⟶ A3) (r : A3 ⟶ A2) (u' : B0 ⟶ B1) (t' : B1 ⟶ B2)
    (s' : B0 ⟶ B3) (r' : B3 ⟶ B2) (hu : HEq u u') (ht : HEq t t') (hs : HEq s s') (hr : HEq r r')
    (H : u' ≫ t' = s' ≫ r') : u ≫ t = s ≫ r := by
  subst h0 h1 h2 h3
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hr
  exact H

theorem mapHom_heq {C D : Type*} [Category C] [Category D] (J : C ⥤ D) {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
    (f : X ≅ Y) (f' : X' ≅ Y') (hf : HEq f f') : HEq (J.map f.hom) (J.map f'.hom) := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  rfl

theorem isoHom_heq {C : Type*} [Category C] {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
    (f : X ≅ Y) (f' : X' ≅ Y') (hf : HEq f f') : HEq f.hom f'.hom := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  rfl

section KeyP

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (n : ℕ) (F : EtSh Λ (pullback f0 g))

theorem keyP_src : ((push (prodPr c0 d) Λ).rightDerived n).obj (((c0.prod d).ext Λ).obj F) =
    ((push (pullback.snd c0.fbar d.fbar) Λ).rightDerived n).obj (((c0.prod d).ext Λ).obj F) :=
  congrArg (fun T : EtSh Λ (c0.prod d).P ⥤ EtSh Λ d.P => T.obj (((c0.prod d).ext Λ).obj F))
    (rfl : (push (prodPr c0 d) Λ).rightDerived n = (push (pullback.snd c0.fbar d.fbar) Λ).rightDerived n)

end KeyP

section Geo

end Geo

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K5d =====
section

/-!
# S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**

* `KunHyp`: the hypotheses of the Künneth row in degree one;
* `prodGX_fst`, `prodGX_snd`: the projections of `(q1.prod q2).gX`;
* **`kunIso_bc`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

/-- The hypotheses of the Künneth row `R^(n+1)(f1 × f2)_!(K1 ⊠ K2) ≅ R^n f2_! K2 ⊗ R^1 f1_! K1`. -/
structure KunHyp (Λ : Type) [CommRing Λ] {S X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} (c1 : Cpt f1) (K1 : EtSh Λ X1)
    (K2 : EtSh Λ X2) : Prop where
  van : ∀ q : ℕ, q ≠ 1 → IsZero ((c1.Rshriek Λ q).obj K1)
  free : FreeClosedStalks Λ ((c1.Rshriek Λ 1).obj K1)
  freeR : FreeClosedStalks Λ K2

section Geo

end Geo

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K6b =====
section

/-!
# S4-EtCup-A, STALK (K6): **the Künneth isomorphism commutes with base change** (degrees one, one)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

theorem kunn_alg {C C' : Type*} [Category C] [Category C'] (P : C ⥤ C') {E A A1 : C} (k : E ⟶ A) (s : A ⟶ A1)
    (k1 : E ⟶ A1) (hk1 : k1 = k ≫ s) {E' A' A1' D D1 : C'} (w : P.obj E ⟶ E') (k' : E' ⟶ D) (s' : D ⟶ D1)
    (k1' : E' ⟶ D1) (hk1' : k1' = k' ≫ s') (t : P.obj A ⟶ A') (b : A' ⟶ D) (hk : P.map k ≫ t ≫ b = w ≫ k')
    (t' : P.obj A1 ⟶ A1') (s1 : A' ⟶ A1') (hs : P.map s ≫ t' = t ≫ s1) (b' : A1' ⟶ D1) (hn : s1 ≫ b' = b ≫ s') :
    P.map k1 ≫ t' ≫ b' = w ≫ k1' := by
  subst hk1 hk1'
  rw [P.map_comp, Category.assoc, reassoc_of% hs, hn, reassoc_of% hk]

variable (Λ : Type) [CommRing Λ] (K : Type) [Field K] [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S'] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS'] {X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S} [IsNoetherian X2] [LocallyOfFiniteType (f2 ≫ gS)] {X1' X2' : Scheme.{0}} {f1' : X1' ⟶ S'} {f2' : X2' ⟶ S'} [IsNoetherian X2'] [LocallyOfFiniteType (f2' ≫ gS')] {c1 : Cpt f1} {c1' : Cpt f1'} {c2 : Cpt f2} {c2' : Cpt f2'} {g : S' ⟶ S}

theorem kunnethIso_hom_eq (hc1 : C2.IsTower K gS c1.fbar) (hc2 : C2.IsTower K gS c2.fbar) (K1 : EtSh Λ X1)
    (K2 : EtSh Λ X2) (H : KunHyp Λ c1 K1 K2) :
    (kunnethIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2 1 H.van H.free H.freeR 1).hom =
      (kunIso Λ K p l hl m hΛ gS c1 hc1 c2 hc2 K1 K2 1 H.van H.free H.freeR 1).hom ≫ (tensSwap _ _).hom :=
  Category.id_comp _

end RamanujanPetersson.EtCupA

end

end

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

variable {S X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S}

/-- The external product is functorial in the second sheaf. -/
def boxMapR (K1 : EtSh Λ X1) {K2 K2' : EtSh Λ X2} (φ : K2 ⟶ K2') :
    boxT (f1 := f1) (f2 := f2) Λ K1 K2 ⟶ boxT Λ K1 K2' :=
  (pull (pullback.fst f1 f2) Λ).obj K1 ◁ (pull (pullback.snd f1 f2) Λ).map φ

end Box

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DGen =====
section

/-!
# S4-EtCup-A, STALK (D, generic): pasting and base change for the restriction to the diagonal

All schemes and maps are variables.
* `sqInv` (pure category);
* `pasteP`: two horizontal pastings of base change cells (EtArithA `bcCell_pasteH`) move a `Z`-level identity
  `gZZ^* N ≫ bcCell ≫ dZ'_* M = K ≫ N'` up to the ambient level through `ci ≫ dP = dZ ≫ cci`;
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

/-- Pure category: move two inverses across a square (all maps are variables, so the kernel check is cheap). -/
theorem sqInv {C : Type*} [Category C] {a b c d e : C} (u : a ⟶ b) (ui : b ⟶ a) (q₁ : a ⟶ e) (q₂ : e ⟶ c)
    (v : c ⟶ d) (vi : d ⟶ c) (k : b ⟶ d) (hu : ui ≫ u = 𝟙 b) (hv : v ≫ vi = 𝟙 c)
    (h : q₁ ≫ q₂ ≫ v = u ≫ k) : ui ≫ q₁ ≫ q₂ = k ≫ vi := by
  calc ui ≫ q₁ ≫ q₂ = ui ≫ (q₁ ≫ q₂ ≫ v) ≫ vi := by simp only [Category.assoc, hv, Category.comp_id]
    _ = ui ≫ (u ≫ k) ≫ vi := by rw [h]
    _ = k ≫ vi := by rw [← Category.assoc, ← Category.assoc, hu, Category.id_comp]

section Paste

variable {Z₀ P₀ ZZ PP Z₁ P₁ ZZ₁ PP₁ : Scheme.{u}}
  (ci : Z₀ ⟶ P₀) (dZ : Z₀ ⟶ ZZ) (dP : P₀ ⟶ PP) (cci : ZZ ⟶ PP) (e : ci ≫ dP = dZ ≫ cci)
  (ci₁ : Z₁ ⟶ P₁) (dZ₁ : Z₁ ⟶ ZZ₁) (dP₁ : P₁ ⟶ PP₁) (cci₁ : ZZ₁ ⟶ PP₁) (e₁ : ci₁ ≫ dP₁ = dZ₁ ≫ cci₁)
  (gZ : Z₁ ⟶ Z₀) (gP : P₁ ⟶ P₀) (gZZ : ZZ₁ ⟶ ZZ) (gPP : PP₁ ⟶ PP)
  (wi : ci₁ ≫ gP = gZ ≫ ci) (wd : dP₁ ≫ gPP = gP ≫ dP) (wz : dZ₁ ≫ gZZ = gZ ≫ dZ)
  (wc : cci₁ ≫ gPP = gZZ ≫ cci)

/-- **Ambient pasting**: a `Z`-level base change identity gives the `P`-level one. -/
theorem pasteP {A : EtSh Λ ZZ} {G : EtSh Λ Z₀} {A₁ : EtSh Λ ZZ₁} {T : EtSh Λ Z₁}
    (N : A ⟶ (push dZ Λ).obj G) (M : (pull gZ Λ).obj G ⟶ T) (K : (pull gZZ Λ).obj A ⟶ A₁)
    (N₁ : A₁ ⟶ (push dZ₁ Λ).obj T)
    (hZ : (pull gZZ Λ).map N ≫ (bcCell Λ gZ gZZ dZ dZ₁ wz).app G ≫ (push dZ₁ Λ).map M = K ≫ N₁) :
    (pull gPP Λ).map ((push cci Λ).map N ≫ (pushCompIso' Λ dZ cci (ci ≫ dP) e).hom.app G ≫
        (pushCompIso Λ ci dP).inv.app G) ≫
      (bcCell Λ gP gPP dP dP₁ wd).app ((push ci Λ).obj G) ≫
      (push dP₁ Λ).map ((bcCell Λ gZ gP ci ci₁ wi).app G ≫ (push ci₁ Λ).map M) =
    (bcCell Λ gZZ gPP cci cci₁ wc).app A ≫ (push cci₁ Λ).map (K ≫ N₁) ≫
      (pushCompIso' Λ dZ₁ cci₁ (ci₁ ≫ dP₁) e₁).hom.app T ≫ (pushCompIso Λ ci₁ dP₁).inv.app T := by
  have wk : (ci₁ ≫ dP₁) ≫ gPP = gZ ≫ (ci ≫ dP) := by
    rw [Category.assoc, wd, ← Category.assoc, wi, Category.assoc]
  have hA := bcCell_pasteH (Λ := Λ) gZ gP gPP ci dP ci₁ dP₁ wi wd (ci ≫ dP) (ci₁ ≫ dP₁) rfl rfl wk G
  have hB := bcCell_pasteH (Λ := Λ) gZ gZZ gPP dZ cci dZ₁ cci₁ wz wc (ci ≫ dP) (ci₁ ≫ dP₁) e e₁ wk G
  have eA : (pushCompIso' Λ ci dP (ci ≫ dP) rfl).hom = (pushCompIso Λ ci dP).hom := by
    simp [pushCompIso', RamanujanPetersson.EtLeray.pushCongr]
  have eA₁ : (pushCompIso' Λ ci₁ dP₁ (ci₁ ≫ dP₁) rfl).hom = (pushCompIso Λ ci₁ dP₁).hom := by
    simp [pushCompIso', RamanujanPetersson.EtLeray.pushCongr]
  rw [eA, eA₁] at hA
  have hu : (pull gPP Λ).map ((pushCompIso Λ ci dP).inv.app G) ≫
      (pull gPP Λ).map ((pushCompIso Λ ci dP).hom.app G) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have hv := Iso.hom_inv_id_app (pushCompIso Λ ci₁ dP₁) ((pull gZ Λ).obj G)
  have hA' : (pull gPP Λ).map ((pushCompIso Λ ci dP).inv.app G) ≫
      (bcCell Λ gP gPP dP dP₁ wd).app ((push ci Λ).obj G) ≫
      (push dP₁ Λ).map ((bcCell Λ gZ gP ci ci₁ wi).app G) =
      (bcCell Λ gZ gPP (ci ≫ dP) (ci₁ ≫ dP₁) wk).app G ≫
        (pushCompIso Λ ci₁ dP₁).inv.app ((pull gZ Λ).obj G) :=
    sqInv _ _ _ _ _ _ _ hu hv hA
  have n1 := (pushCompIso Λ ci₁ dP₁).inv.naturality M
  have n2 := (pushCompIso' Λ dZ₁ cci₁ (ci₁ ≫ dP₁) e₁).hom.naturality M
  have n3 := (bcCell Λ gZZ gPP cci cci₁ wc).naturality N
  simp only [Functor.comp_map] at n1 n2 n3
  rw [← hZ]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hA', ← reassoc_of% hB, ← n1, ← reassoc_of% n2, reassoc_of% n3]

end Paste

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DC =====
section

/-!
# S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal

For a cartesian morphism `q : CptSq c' c gB` and `qq := q.prod q`:
* the atomic instances `etale_cj`, `etale_ccj`, ... of `Def_RP_EtCupA_Diag` are local instances here, so all
  statements carry the instance terms of `diagP`'s body;
* `ext_map_eq`, `app_ext_obj`, `extPA_hom`: `rfl` normal forms of `Cpt.ext` and `Cpt.extPushAlongIso`;
* `diagP_ext`: `diagP ≫ extPushAlongIso.hom` in the `pasteP` shape;
* `extS_hom_app'`: `extS` through `bcCell` (`pullPushSq_hom_eq`);
* `wdP q : dP c' ≫ qq.gP = q.gP ≫ dP c`, `wdZ q`, `hdg q : q.gX ≫ dg f = dg f' ≫ qq.gX`;
* **`diagC_norm`**: the base change identity of the restriction to the diagonal in `pasteP` normal form, from
  `pasteP` with the `Z`-level cube `cubeZu_gen`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

section Ext

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `Cpt.ext` on morphisms, with this file's instance terms. -/
theorem ext_map_eq {F G : EtSh Λ X} (φ : F ⟶ G) :
    (c.ext Λ).map φ = (push c.i Λ).map ((lsh c.j Λ).map φ) := rfl

/-- A component at `c.ext Y`, with the object in the `push`/`lsh` form. -/
theorem app_ext_obj {D : Type*} [Category D] {F G : EtSh Λ c.P ⥤ D} (α : F ⟶ G) (Y : EtSh Λ X) :
    α.app ((c.ext Λ).obj Y) = α.app ((push c.i Λ).obj ((lsh c.j Λ).obj Y)) := rfl

theorem extPA_hom {P' : Scheme.{u}} (ι : c.P ⟶ P') [IsClosedImmersion ι] (fbar' : P' ⟶ B) [IsProper fbar']
    (h : ι ≫ fbar' = c.fbar) (G : EtSh Λ X) :
    (c.extPushAlongIso ι fbar' h G).hom = (pushCompIso Λ c.i ι).inv.app ((lsh c.j Λ).obj G) := rfl

end Ext

section DC

end DC

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DResA =====
section

/-!
# S4-EtCup-A, STALK (D, part A): normal forms for the base change of `diagRes`

* `diagRes_eq` (rfl): `diagRes c q E = R^q(diagP) ≫ R^q(extPA.hom) ≫ ambCore.hom`, with `R^q` carrying the
  instance terms of statements (the body of `diagRes` carries abstracted `_proof_` instances; comparing the two
  costs the kernel a deep unfolding, paid once here);
* `rshriek_map'` (rfl): `R^n c_!` on morphisms;
* `dAlgL`, `dAlgR`: the algebra of the two sides of D on variables.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

section Gen

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- Algebra for the left side of D. -/
theorem dAlgL {C D D1 C2 C3 : Type*} [Category C] [Category D] [Category D1] [Category C2] [Category C3]
    (G : C ⥤ D) (R'' : D1 ⥤ D) (H : C2 ⥤ D1) (P' : C3 ⥤ D1)
    {x0 x1 x2 x3 : C} {y1 y2 y3 : D} {u0 u1 u2 : C2} {v0 v1 v2 : C3}
    {a1 : x0 ⟶ x1} {a2 : x1 ⟶ x2} {a3 : x2 ⟶ x3} {l4 : G.obj x3 ⟶ y1} {a5 : y1 ⟶ y2} {a6 : y2 ⟶ y3}
    {l7 : G.obj x2 ⟶ R''.obj (H.obj u2)} {l9 : R''.obj (P'.obj v0) ⟶ y1} {l10 : R''.obj (P'.obj v2) ⟶ y3}
    {l11 : G.obj x0 ⟶ R''.obj (H.obj u0)}
    {m1 : u0 ⟶ u1} {m2 : u1 ⟶ u2} {m8 : H.obj u2 ⟶ P'.obj v0} {m5 : v0 ⟶ v1} {m6 : v1 ⟶ v2}
    (h1 : G.map a3 ≫ l4 = l7 ≫ R''.map m8 ≫ l9)
    (h2 : l9 ≫ a5 ≫ a6 = R''.map (P'.map m5) ≫ R''.map (P'.map m6) ≫ l10)
    (h3 : G.map a1 ≫ G.map a2 ≫ l7 = l11 ≫ R''.map (H.map m1) ≫ R''.map (H.map m2)) :
    G.map (a1 ≫ a2 ≫ a3) ≫ (l4 ≫ a5) ≫ a6 =
      l11 ≫ R''.map (H.map (m1 ≫ m2) ≫ m8 ≫ P'.map (m5 ≫ m6)) ≫ l10 := by
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h1, h2, reassoc_of% h3]

/-- Algebra for the right side of D. -/
theorem dAlgR {D D1 : Type*} [Category D] [Category D1] (R'' : D1 ⥤ D) {y0 y3 : D} {w0 w1 w2 w3 : D1}
    {l11 : y0 ⟶ R''.obj w0} {m12 : w0 ⟶ w1} {m13 : w1 ⟶ w2} {m14 : w2 ⟶ w3} {l10 : R''.obj w3 ⟶ y3} :
    (l11 ≫ R''.map m12) ≫ R''.map m13 ≫ R''.map m14 ≫ l10 = l11 ≫ R''.map (m12 ≫ m13 ≫ m14) ≫ l10 := by
  simp only [Functor.map_comp, Category.assoc]

end Gen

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

theorem diagA_alg {Z Z0 P : Type*} [Category Z] [Category Z0] [Category P] (J : Z ⥤ P) (D : Z0 ⥤ Z) (Dp : Z ⥤ Z0)
    {x x' : Z} {y y' : Z0} (a : x ⟶ x') (b : y ⟶ y') (u : x ⟶ D.obj (Dp.obj x)) (u' : x' ⟶ D.obj (Dp.obj x'))
    (hu : a ≫ u' = u ≫ D.map (Dp.map a)) (v : Dp.obj x ⟶ y) (v' : Dp.obj x' ⟶ y') (hv : Dp.map a ≫ v' = v ≫ b)
    {N N' M M' : P} (n1 : J.obj (D.obj y) ⟶ N) (n1' : J.obj (D.obj y') ⟶ N') (β1 : N ⟶ N')
    (h1 : J.map (D.map b) ≫ n1' = n1 ≫ β1) (n2 : N ⟶ M) (n2' : N' ⟶ M') (β : M ⟶ M') (h2 : β1 ≫ n2' = n2 ≫ β) :
    J.map a ≫ J.map (u' ≫ D.map v') ≫ n1' ≫ n2' = (J.map (u ≫ D.map v) ≫ n1 ≫ n2) ≫ β := by
  rw [← J.map_comp_assoc, reassoc_of% hu, ← D.map_comp, hv, D.map_comp, ← Category.assoc u, J.map_comp,
    Category.assoc, reassoc_of% h1, h2]
  simp only [Category.assoc]

theorem diagN_alg {P B : Type*} [Category P] [Category B] (F : P ⥤ B) {x x' y y' z z' : P} {T T' : B} (a : x ⟶ x')
    (p : x ⟶ y) (e : y ⟶ z) (p' : x' ⟶ y') (e' : y' ⟶ z') (b : z ⟶ z') (hA : a ≫ p' ≫ e' = (p ≫ e) ≫ b)
    (m : F.obj z ⟶ T) (m' : F.obj z' ⟶ T') (t : T ⟶ T') (hm : m ≫ t = F.map b ≫ m') :
    F.map a ≫ F.map p' ≫ F.map e' ≫ m' = (F.map p ≫ F.map e ≫ m) ≫ t := by
  rw [← F.map_comp_assoc p', ← F.map_comp_assoc a, hA, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, hm]

universe u

-- the atomic instance terms of `Def_RP_EtCupA_Diag`
attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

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

theorem diagNat_alg {C : Type*} [Category C] [MonoidalCategory C] {T T' A1 B1 B1' F G G' : C} (x : T ⟶ T')
    (t : T ⟶ A1 ⊗ B1) (t' : T' ⟶ A1 ⊗ B1') (w : B1 ⟶ B1') (h : x ≫ t' = t ≫ (A1 ◁ w)) (a : A1 ⟶ F) (d : B1 ⟶ G)
    (d' : B1' ⟶ G') (φ : G ⟶ G') (hd : w ≫ d' = d ≫ φ) :
    x ≫ t' ≫ (a ⊗ₘ d') = (t ≫ (a ⊗ₘ d)) ≫ (F ◁ φ) := by
  rw [reassoc_of% h, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, hd, Category.assoc,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

theorem cupNat_alg {X Y : Type*} [Category X] [Category Y] (R : X ⥤ Y) {A A' B B' T : Y} {D D' N N' M : X}
    (b : A ⟶ A') (w : B ⟶ B') (kI : A ≅ B) (kI' : A' ≅ B') (h1 : b ≫ kI'.hom = kI.hom ≫ w) (dr : A ⟶ R.obj D)
    (dr' : A' ⟶ R.obj D') (x : D ⟶ D') (h2 : b ≫ dr' = dr ≫ R.map x) (dt : D ⟶ N) (dt' : D' ⟶ N') (z : N ⟶ N')
    (h3 : x ≫ dt' = dt ≫ z) (e : N' ⟶ M) (tr : R.obj M ⟶ T) :
    w ≫ kI'.inv ≫ dr' ≫ R.map (dt' ≫ e) ≫ tr = kI.inv ≫ dr ≫ R.map (dt ≫ z ≫ e) ≫ tr := by
  have h1' : w ≫ kI'.inv = kI.inv ≫ b := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have h3' : R.map x ≫ R.map (dt' ≫ e) = R.map (dt ≫ z ≫ e) := by
    rw [← R.map_comp, reassoc_of% h3]
  rw [reassoc_of% h1', reassoc_of% h2, reassoc_of% h3']

/-- Naturality of `a ≫ b ≫ c : Q (P _) ⟶ _`, with the composite and the identity functor written out. -/
theorem nat3_alg {X Y : Type*} [Category X] [Category Y] {P : X ⥤ Y} {Q : Y ⥤ X} {F1 F2 : X ⥤ X} (a : P ⋙ Q ⟶ F1)
    (b : F1 ⟶ F2) (c : F2 ⟶ 𝟭 X) {G G' : X} (φ : G ⟶ G') (d : Q.obj (P.obj G) ⟶ G)
    (hd : d = (a.app G ≫ b.app G ≫ c.app G : Q.obj (P.obj G) ⟶ G)) (d' : Q.obj (P.obj G') ⟶ G')
    (hd' : d' = (a.app G' ≫ b.app G' ≫ c.app G' : Q.obj (P.obj G') ⟶ G')) :
    Q.map (P.map φ) ≫ d' = d ≫ φ := by
  subst hd hd'
  have h1 : Q.map (P.map φ) ≫ a.app G' = a.app G ≫ F1.map φ := a.naturality φ
  have h3 : F2.map φ ≫ c.app G' = c.app G ≫ φ := c.naturality φ
  rw [reassoc_of% h1, b.naturality_assoc, h3, Category.assoc, Category.assoc]

variable (Λ : Type) [CommRing Λ]

section Diag

variable {S X : Scheme.{0}} {f : X ⟶ S}

/-- KERNEL RULE s20: `diagSnd.eq_1` (not a retyped copy of the definition) keeps the proof terms inside `pullCongr`
syntactically equal; otherwise the kernel unfolds every composition. -/
theorem diagSnd_nat {G G' : EtSh Λ X} (φ : G ⟶ G') :
    (pull (dg f) Λ).map ((pull (pullback.snd f f) Λ).map φ) ≫ diagSnd Λ G' = diagSnd Λ G ≫ φ :=
  nat3_alg _ _ _ φ _ (diagSnd.eq_1 Λ G) _ (diagSnd.eq_1 Λ G')

theorem diagTens_natR (F : EtSh Λ X) {G G' : EtSh Λ X} (φ : G ⟶ G') :
    (pull (dg f) Λ).map (boxMapR Λ F φ) ≫ diagTens Λ F G' = diagTens Λ F G ≫ (F ◁ φ) :=
  diagNat_alg _ _ _ _ (pullTensMap_natural_right Λ (dg f) ((pull (pullback.fst f f) Λ).obj F)
    ((pull (pullback.snd f f) Λ).map φ)) _ _ _ φ (diagSnd_nat Λ φ)

end Diag

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Tb =====
section

/-!
# S4-EtCup-A, STALK (T): the forget map `(ι ≫ j)_! ι^* ⟶ j_!` under base change

* `forget_unit`: the transpose of the forget map is the unit of `j`;
* **`forget_cell`**: the forget map commutes with the extension-by-zero base change cells.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

/-- `forget_unit` for abstract adjunctions. -/
theorem forgetU_gen {U X Z : Type*} [Category U] [Category X] [Category Z] {Lι : U ⥤ X} {Rι : X ⥤ U} (aι : Lι ⊣ Rι)
    {Lj : X ⥤ Z} {Rj : Z ⥤ X} (aj : Lj ⊣ Rj) {L : U ⥤ Z} {R : Z ⥤ U} (a : L ⊣ R) (pc : R ≅ Rj ⋙ Rι) (G : X) :
    a.unit.app (Rι.obj G) ≫ R.map ((a.leftAdjointUniq ((aι.comp aj).ofNatIsoRight pc.symm)).hom.app (Rι.obj G) ≫
        Lj.map (aι.counit.app G)) = Rι.map (aj.unit.app G) ≫ pc.inv.app (Lj.obj G) := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app a ((aι.comp aj).ofNatIsoRight pc.symm) (Rι.obj G)
  have h2 : ((aι.comp aj).ofNatIsoRight pc.symm).unit.app (Rι.obj G) =
      aι.unit.app (Rι.obj G) ≫ Rι.map (aj.unit.app (Lι.obj (Rι.obj G))) ≫ pc.inv.app _ := by
    simp [Adjunction.ofNatIsoRight]
  have n1 : pc.inv.app (Lj.obj (Lι.obj (Rι.obj G))) ≫ R.map (Lj.map (aι.counit.app G)) =
      Rι.map (Rj.map (Lj.map (aι.counit.app G))) ≫ pc.inv.app (Lj.obj G) :=
    (pc.inv.naturality (Lj.map (aι.counit.app G))).symm
  have n2 : aj.unit.app (Lι.obj (Rι.obj G)) ≫ Rj.map (Lj.map (aι.counit.app G)) = aι.counit.app G ≫ aj.unit.app G :=
    (aj.unit.naturality (aι.counit.app G)).symm
  rw [R.map_comp, reassoc_of% h1, h2, Category.assoc, Category.assoc, n1, ← Rι.map_comp_assoc, n2, Rι.map_comp,
    Category.assoc, aι.right_triangle_components_assoc]

/-- The chase of `forget_cell` after transposition. -/
theorem forgetC_alg {U Z U' Z' : Type*} [Category U] [Category Z] [Category U'] [Category Z']
    {L' : U' ⥤ Z'} {R' : Z' ⥤ U'} (a' : L' ⊣ R') (Kk : U ⥤ U') (R : Z ⥤ U) (Gz : Z ⥤ Z') (sq2 : R ⋙ Kk ⟶ Gz ⋙ R')
    {M N : Z} (w : M ⟶ N) {u0 : U} (ηij : u0 ⟶ R.obj M) (cell2 : L'.obj (Kk.obj u0) ⟶ Gz.obj M)
    (h2 : Kk.map ηij ≫ sq2.app M = a'.unit.app (Kk.obj u0) ≫ R'.map cell2) {y : U} (c1 : u0 ⟶ y) (c2 : y ⟶ R.obj N)
    (hU : ηij ≫ R.map w = c1 ≫ c2) {v0 v1 : U'} (p : Kk.obj u0 ⟶ v0) (cell1 : L'.obj v0 ⟶ Gz.obj N)
    (e1 : v0 ⟶ v1) (s1 : v1 ⟶ R'.obj (Gz.obj N)) (h1 : e1 ≫ s1 = a'.unit.app v0 ≫ R'.map cell1)
    (p1 : Kk.obj y ⟶ v1) (hp : Kk.map c1 ≫ p1 = p ≫ e1) (hc : Kk.map c2 ≫ sq2.app N = p1 ≫ s1) :
    cell2 ≫ Gz.map w = L'.map p ≫ cell1 := by
  apply (a'.homEquiv _ _).injective
  have n2 : sq2.app M ≫ R'.map (Gz.map w) = Kk.map (R.map w) ≫ sq2.app N := (sq2.naturality w).symm
  have n3 : a'.unit.app (Kk.obj u0) ≫ R'.map (L'.map p) = p ≫ a'.unit.app v0 := (a'.unit.naturality p).symm
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, R'.map_comp, R'.map_comp, ← reassoc_of% h2, n2,
    ← Kk.map_comp_assoc, hU, Kk.map_comp, Category.assoc, hc, reassoc_of% hp, h1, ← reassoc_of% n3]

variable {Λ : Type} [CommRing Λ]

/-! `lshCell` and `openCpt` use the etale instance of an open immersion, also for `ι ≫ j` (KERNEL RULE s18). -/
attribute [local instance 2000] Etale.instOfIsOpenImmersion

section Forget

variable {U X Z : Scheme.{0}} (ι : U ⟶ X) [IsOpenImmersion ι] (j : X ⟶ Z) [IsOpenImmersion j]

/-- The forget map `(ι ≫ j)_! ι^* G ⟶ j_! G`. -/
def forgetZ (G : EtSh Λ X) : (lsh (ι ≫ j) Λ).obj ((pull ι Λ).obj G) ⟶ (lsh j Λ).obj G :=
  (lshCompIso ι j).hom.app ((pull ι Λ).obj G) ≫ (lsh j Λ).map ((lshPullAdj ι Λ).counit.app G)

theorem forget_unit (G : EtSh Λ X) :
    (lshPullAdj (ι ≫ j) Λ).unit.app ((pull ι Λ).obj G) ≫ (pull (ι ≫ j) Λ).map (forgetZ ι j G) =
      (pull ι Λ).map ((lshPullAdj j Λ).unit.app G) ≫ (pullCompIso Λ ι j).inv.app ((lsh j Λ).obj G) :=
  forgetU_gen (lshPullAdj ι Λ) (lshPullAdj j Λ) (lshPullAdj (ι ≫ j) Λ) (pullCompIso Λ ι j) G

variable {X' Z' : Scheme.{0}} (j' : X' ⟶ Z') [IsOpenImmersion j'] (gZ : Z' ⟶ Z) (gX : X' ⟶ X) (k : X' ⟶ U)
  (hk : gX = k ≫ ι) (w1 : gX ≫ j = j' ≫ gZ) (w2 : k ≫ (ι ≫ j) = j' ≫ gZ)

theorem sqQ_pci {X Y Xs Ys : Scheme.{0}} (a : Xs ⟶ X) (b : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys) (w : h' ≫ b = a ≫ h)
    (N : EtSh Λ Y) : (Mate.sqQ (Λ := Λ) a b h h' w).hom.app N =
      (pullCompIso' Λ h' b (a ≫ h) w.symm).inv.app N ≫ (pullCompIso Λ a h).hom.app N := by
  rw [Mate.sqQ_hom_app, ← pciInv0 h' b (a ≫ h) w, NatTrans.comp_app, Category.assoc]

/-- `forget_cell` with the cells as variable natural transformations (KERNEL RULE s14). -/
theorem forget_cell_aux (G : EtSh Λ X) (cc2 : pull k Λ ⋙ lsh j' Λ ⟶ lsh (ι ≫ j) Λ ⋙ pull gZ Λ)
    (cc1 : pull gX Λ ⋙ lsh j' Λ ⟶ lsh j Λ ⋙ pull gZ Λ) (s2 : pull (ι ≫ j) Λ ⋙ pull k Λ ⟶ pull gZ Λ ⋙ pull j' Λ)
    (s1 : pull j Λ ⋙ pull gX Λ ⟶ pull gZ Λ ⋙ pull j' Λ) (p : pull ι Λ ⋙ pull k Λ ⟶ pull gX Λ)
    (pij : pull j Λ ⋙ pull ι Λ ⟶ pull (ι ≫ j) Λ) (w : (lsh (ι ≫ j) Λ).obj ((pull ι Λ).obj G) ⟶ (lsh j Λ).obj G)
    (hw : (lshPullAdj (ι ≫ j) Λ).unit.app ((pull ι Λ).obj G) ≫ (pull (ι ≫ j) Λ).map w =
      (pull ι Λ).map ((lshPullAdj j Λ).unit.app G) ≫ pij.app ((lsh j Λ).obj G))
    (h2 : ∀ F, (pull k Λ).map ((lshPullAdj (ι ≫ j) Λ).unit.app F) ≫ s2.app ((lsh (ι ≫ j) Λ).obj F) =
      (lshPullAdj j' Λ).unit.app ((pull k Λ).obj F) ≫ (pull j' Λ).map (cc2.app F))
    (h1 : ∀ F, (pull gX Λ).map ((lshPullAdj j Λ).unit.app F) ≫ s1.app ((lsh j Λ).obj F) =
      (lshPullAdj j' Λ).unit.app ((pull gX Λ).obj F) ≫ (pull j' Λ).map (cc1.app F))
    (hc : ∀ N, (pull k Λ).map (pij.app N) ≫ s2.app N = p.app ((pull j Λ).obj N) ≫ s1.app N) :
    cc2.app ((pull ι Λ).obj G) ≫ (pull gZ Λ).map w = (lsh j' Λ).map (p.app G) ≫ cc1.app G :=
  forgetC_alg (lshPullAdj j' Λ) (pull k Λ) (pull (ι ≫ j) Λ) (pull gZ Λ) s2 w _ _ (h2 ((pull ι Λ).obj G)) _ _ hw
    _ _ _ _ (h1 G) (p.app ((pull j Λ).obj ((lsh j Λ).obj G))) (p.naturality ((lshPullAdj j Λ).unit.app G))
    (hc ((lsh j Λ).obj G))

end Forget

end RamanujanPetersson.EtCupA

end

end


