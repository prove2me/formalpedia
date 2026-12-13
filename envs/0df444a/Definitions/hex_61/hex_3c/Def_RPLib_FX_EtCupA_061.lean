-- Prove2me | Definitions.hex_61.hex_3c.Def_RPLib_FX_EtCupA_061
-- name    : RPLib_FX_EtCupA_061
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T09:35:06.341409+00:00
-- url     : https://prove2.me/theorems/613c0e22-83c6-546c-812b-82ca57b1b39a
-- title:
--   The relative cup pairing of an open curve over a base, library file 061
-- statement:
--   File 061 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MHb`: S4-EtCup-A, STALK (K3): **`relLerayIso` commutes with base change**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_f7.hex_bb.Def_RPLib_FX_EtCupA_060

/-!
# The relative cup pairing of an open curve over a base, library file 061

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

* `S4.Def_RP_EtCupA_MHb`: S4-EtCup-A, STALK (K3): **`relLerayIso` commutes with base change**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MHb =====
section

/-!
# S4-EtCup-A, STALK (K3): **`relLerayIso` commutes with base change**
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

section Bc

variable {S S' X0 X0' Y Y' : Scheme.{0}} {f0 : X0 ⟶ S} {f0' : X0' ⟶ S'} {g : Y ⟶ S} {g' : Y' ⟶ S'}
  {c0 : Cpt f0} {c0' : Cpt f0'} {d : Cpt g} {d' : Cpt g'} {h : S' ⟶ S} (q1 : CptSq c0' c0 h) (q2 : CptSq d' d h)
  {Λ : Type} [CommRing Λ] {K K' : Type} [Field K] [Field K'] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ] (gZ' : d'.Z ⟶ Spec (CommRingCat.of K')) [LocallyOfFiniteType gZ']
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (hP' : ∀ x : d'.Z, IsClosed ({x} : Set d'.Z) → x ∉ Set.range d'.j → PBCGood Λ (prZ c0' d') (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) {F' : EtSh Λ (pullback f0' g')} (ψ : (pull (q1.prod q2).gX Λ).obj F ⟶ F')
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))
    (hF' : ∀ q : ℕ, q ≠ 1 → IsZero (((c0'.baseChange g').Rshriek Λ q).obj F'))

/-- **`relLerayIso` commutes with base change** (with a map `ψ` of the coefficients). -/
theorem relLerayIso_bc (m : ℕ) :
    (pull h Λ).map (relLerayIso c0 d gZ hP F 1 hF (m + 1)).hom ≫
        (q2.bcS Λ (m + 1)).app (((c0.baseChange g).Rshriek Λ 1).obj F) ≫
        (d'.Rshriek Λ (m + 1)).map (midBc q1 q2 F ψ 1) =
      (((q1.prod q2).bcS Λ (m + 1 + 1)).app F ≫ ((c0'.prod d').Rshriek Λ (m + 1 + 1)).map ψ) ≫
        (relLerayIso c0' d' gZ' hP' F' 1 hF' (m + 1)).hom := by
  have i1 := push_pfl (Λ := Λ) (prodPr c0 d)
  have i2 := push_pfl (Λ := Λ) d.fbar
  have i3 := push_pinj (Λ := Λ) (prodPr c0 d)
  have i1' := push_pfl (Λ := Λ) (prodPr c0' d')
  have i2' := push_pfl (Λ := Λ) d'.fbar
  have i3' := push_pinj (Λ := Λ) (prodPr c0' d')
  exact fin_heq (congrArg (pull h Λ).obj (Rsh_obj (c0.prod d) (m + 1 + 1) F))
    (congrArg (pull h Λ).obj (Rsh_obj d (m + 1) _)) (Rsh_obj d' (m + 1) _) (Rsh_obj (c0'.prod d') (m + 1 + 1) F')
    _ _ _ _ _ _ _ _
    (mapHom_heq (pull h Λ) (Rsh_obj (c0.prod d) (m + 1 + 1) F) (Rsh_obj d (m + 1) _) _ _
      (relLerayIso_heq c0 d gZ hP F hF m))
    (bcS_tail q2 (m + 1) (((c0.baseChange g).Rshriek Λ 1).obj F) (midBc q1 q2 F ψ 1))
    (bcS_tail (q1.prod q2) (m + 1 + 1) F ψ)
    (isoHom_heq (Rsh_obj (c0'.prod d') (m + 1 + 1) F') (Rsh_obj d' (m + 1) _) _ _
      (relLerayIso_heq c0' d' gZ' hP' F' hF' m))
    (relLeray_sqT (Λ := Λ) (prodPr c0 d) d.fbar (prodPr c0' d') d'.fbar (q1.prod q2).gP q2.gP h
      (prodPr_sq q1 q2) q2.hf (c0.prod d).fbar rfl (c0'.prod d').fbar rfl (q1.prod q2).hf
      (prodE Λ c0 d) HEq.rfl (prodE Λ c0' d') HEq.rfl
      (extT (q1.prod q2) F ψ) (isZero_rderPr c0 d gZ hP F 1 hF) (isZero_rderPr c0' d' gZ' hP' _ 1 hF') m
      (keyP c0 d gZ hP 1 F) (keyP c0' d' gZ' hP' 1 F')
      (extT q2 (((c0.baseChange g).Rshriek Λ 1).obj F) (midBc q1 q2 F ψ 1))
      (keyIso_bcP q1 q2 gZ gZ' hP hP' F ψ 1))

end Bc

end RamanujanPetersson.EtCupA

end

end


