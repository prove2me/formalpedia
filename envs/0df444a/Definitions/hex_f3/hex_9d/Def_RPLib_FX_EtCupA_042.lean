-- Prove2me | Definitions.hex_f3.hex_9d.Def_RPLib_FX_EtCupA_042
-- name    : RPLib_FX_EtCupA_042
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:42:51.810175+00:00
-- url     : https://prove2.me/theorems/f39d684b-85b3-5cbc-82c2-203231593db5
-- title:
--   The relative cup pairing of an open curve over a base, library file 042
-- statement:
--   File 042 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MHk0`: S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`
--   * `S4.Def_RP_EtCupA_Te`: S4-EtCup-A, STALK (T): the traces under base change along a section
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_ea.hex_33.Def_RPLib_FX_EtCupA_018
import Definitions.hex_9c.hex_ed.Def_RPLib_FX_EtCupA_020
import Definitions.hex_3c.hex_fc.Def_RPLib_FX_EtCupA_027
import Definitions.hex_8e.hex_d5.Def_RPLib_FX_EtCupA_032

/-!
# The relative cup pairing of an open curve over a base, library file 042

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

* `S4.Def_RP_EtCupA_MHk0`: S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`
* `S4.Def_RP_EtCupA_Te`: S4-EtCup-A, STALK (T): the traces under base change along a section
-/

set_option autoImplicit false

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

section KeyP

end KeyP

section Geo

variable {S S' X0 X0' Y Y' : Scheme.{0}} {f0 : X0 ⟶ S} {f0' : X0' ⟶ S'} {g : Y ⟶ S} {g' : Y' ⟶ S'}
  {c0 : Cpt f0} {c0' : Cpt f0'} {d : Cpt g} {d' : Cpt g'} {h : S' ⟶ S} (q1 : CptSq c0' c0 h) (q2 : CptSq d' d h)
  {Λ : Type} [CommRing Λ]

/-- `bcS` of `sqKP` (with a coefficient map) in the form of the product compactification. -/
theorem sqKP_tail (n : ℕ) (F : EtSh Λ (pullback f0 g)) {F' : EtSh Λ (pullback f0' g')}
    (ψ : (pull (q1.prod q2).gX Λ).obj F ⟶ F') :
    HEq (((sqKP q1 q2).bcS Λ n).app F ≫ ((cptP c0' d').Rshriek Λ n).map ψ)
      (bcF (push (prodPr c0 d) Λ) (push (prodPr c0' d') Λ) (pull (q1.prod q2).gP Λ) (pull q2.gP Λ)
        (bcCell Λ (q1.prod q2).gP q2.gP (prodPr c0 d) (prodPr c0' d') (prodPr_sq q1 q2)) n (extT (q1.prod q2) F ψ)) := by
  refine (bcS_tail (sqKP q1 q2) n F ψ).trans ?_
  rw [extT_extW, extT_extW]
  exact HEq.rfl

end Geo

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

variable (ι : U ⟶ P) [IsOpenImmersion ι] (k : X ⟶ U) (hk : q₂.gX = k ≫ ι)

include hl hΛ in
/-- **`σ^*` of the trace of the open part is the trace.** -/
theorem trU_sec (r : (c.Rshriek Λ 2).obj (tw K Λ (l ^ m) X 1) ⟶ unitSh Λ B)
    (rO : (c'.Rshriek Λ 2).obj (tw K Λ (l ^ m) P 1) ⟶ unitSh Λ S)
    (hO : (pull σ Λ).map rO ≫ (pullUnit Λ σ).inv =
      (q₂.bcS Λ 2).app (tw K Λ (l ^ m) P 1) ≫ (c.Rshriek Λ 2).map (twPull K Λ (l ^ m) q₂.gX 1).hom ≫ r) :
    (pull σ Λ).map (((openCpt c' ι).Rshriek Λ 2).map (twPull K Λ (l ^ m) ι 1).inv ≫
        (rForget c' ι Λ 2).app (tw K Λ (l ^ m) P 1) ≫ rO) ≫ (pullUnit Λ σ).inv =
      ((openSq q₂ ι k hk).bcS Λ 2).app (tw K Λ (l ^ m) U 1) ≫
        (c.Rshriek Λ 2).map (twPull K Λ (l ^ m) k 1).hom ≫ r :=
  trU_alg (pull σ Λ) (c.Rshriek Λ 2) (c'.Rshriek Λ 2) ((openCpt c' ι).Rshriek Λ 2) (pull ι Λ) (pull q₂.gX Λ) (pull k Λ)
    (q₂.bcS Λ 2) ((openSq q₂ ι k hk).bcS Λ 2) (rForget c' ι Λ 2) (pullCompIso' Λ k ι q₂.gX hk).inv
    (openSq_bc q₂ ι k hk 2 (tw K Λ (l ^ m) P 1)) (twPull K Λ (l ^ m) ι 1) (twPull K Λ (l ^ m) q₂.gX 1).hom
    (twPull K Λ (l ^ m) k 1).hom (twPull_comp' K Λ l hl m hΛ k ι q₂.gX hk 1) r (pullUnit Λ σ).inv rO hO

end RamanujanPetersson.EtCupA

end

end


