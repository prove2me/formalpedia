-- Prove2me | Definitions.hex_1e.hex_f9.Def_RPLib_FX_EtCupA_047
-- name    : RPLib_FX_EtCupA_047
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:46:55.58543+00:00
-- url     : https://prove2.me/theorems/1ef9dff8-b31e-5bf8-a3b2-33d073962223
-- title:
--   The relative cup pairing of an open curve over a base, library file 047
-- statement:
--   File 047 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_SqSq`: S4-EtCup-A, STALK (K2, ★): a commutative square of cartesian squares
--   * `S4.Def_RP_EtCupA_KSt`: S4-EtCup-A, STALK (K2, ★'): two base changes around a commutative square, inverse form
--   * `S4.Def_RP_EtCupA_MD`: S4-EtCup-A, STALK (K3, sheaf instance): base change of an isomorphism characterised on the open part
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_50.hex_03.Def_RPLib_FX_EtCupA_044

/-!
# The relative cup pairing of an open curve over a base, library file 047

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

* `S4.Def_RP_EtCupA_SqSq`: S4-EtCup-A, STALK (K2, ★): a commutative square of cartesian squares
* `S4.Def_RP_EtCupA_KSt`: S4-EtCup-A, STALK (K2, ★'): two base changes around a commutative square, inverse form
* `S4.Def_RP_EtCupA_MD`: S4-EtCup-A, STALK (K3, sheaf instance): base change of an isomorphism characterised on the open part
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_SqSq =====
section

/-!
# S4-EtCup-A, STALK (K2, ★): a commutative square of cartesian squares

For `qa : CptSq cA c ga`, `qb : CptSq cD cA gb`, `qc : CptSq cB c gc`, `qd : CptSq cD cB gd` with
`gd ≫ gc = gb ≫ ga` and the same for the source, closure and ambient maps, the two pasted base change maps agree:
`gb^*(qa.bcS) ≫ qb.bcS ≫ R(ψ) = θ ≫ gd^*(qc.bcS) ≫ qd.bcS` (`ψ`, `θ` = the `pullCompIso'` comparisons).
Proof: `bcS_comp'` (for `qa`, `qb`) and `bcS_comp` (for `qc`, `qd`) through the composite `qc.comp qd`.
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

namespace CptSq

variable {Λ : Type u} [CommRing Λ] {X XA XB XD B BA BB BD : Scheme.{u}} {f : X ⟶ B} {fA : XA ⟶ BA}
  {fB : XB ⟶ BB} {fD : XD ⟶ BD} {c : Cpt f} {cA : Cpt fA} {cB : Cpt fB} {cD : Cpt fD}
  {ga : BA ⟶ B} {gb : BD ⟶ BA} {gc : BB ⟶ B} {gd : BD ⟶ BB}
  (qa : CptSq cA c ga) (qb : CptSq cD cA gb) (qc : CptSq cB c gc) (qd : CptSq cD cB gd)

/-- **Two pastings of base change maps around a commutative square of cartesian squares agree.** -/
theorem bcS_sq (hB : gd ≫ gc = gb ≫ ga) (hX : (qc.comp qd).gX = qb.gX ≫ qa.gX)
    (hZ : (qc.comp qd).gZ = qb.gZ ≫ qa.gZ) (hP : (qc.comp qd).gP = qb.gP ≫ qa.gP) (n : ℕ) (F : EtSh Λ X) :
    (pull gb Λ).map ((qa.bcS Λ n).app F) ≫ (qb.bcS Λ n).app ((pull qa.gX Λ).obj F) ≫
      (cD.Rshriek Λ n).map ((pullCompIso' Λ qb.gX qa.gX (qc.comp qd).gX hX).inv.app F ≫
        (pullCompIso' Λ qd.gX qc.gX (qc.comp qd).gX rfl).hom.app F) =
    (pullCompIso' Λ gb ga (gd ≫ gc) hB).inv.app ((c.Rshriek Λ n).obj F) ≫
      (pullCompIso' Λ gd gc (gd ≫ gc) rfl).hom.app ((c.Rshriek Λ n).obj F) ≫
      (pull gd Λ).map ((qc.bcS Λ n).app F) ≫ (qd.bcS Λ n).app ((pull qc.gX Λ).obj F) := by
  have E1 := bcS_comp' qa qb (qc.comp qd) hB hX hZ hP n F
  have E2 := bcS_comp qc qd n F
  rw [← cancel_epi ((pullCompIso' Λ gb ga (gd ≫ gc) hB).hom.app ((c.Rshriek Λ n).obj F)),
    Iso.hom_inv_id_app_assoc, reassoc_of% E1, E2, Functor.map_comp, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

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

namespace CptSq

variable {Λ : Type} [CommRing Λ] {X XA XB XD B BA BB BD : Scheme.{0}} {f : X ⟶ B} {fA : XA ⟶ BA}
  {fB : XB ⟶ BB} {fD : XD ⟶ BD} {c : Cpt f} {cA : Cpt fA} {cB : Cpt fB} {cD : Cpt fD}
  {ga : BA ⟶ B} {gb : BD ⟶ BA} {gc : BB ⟶ B} {gd : BD ⟶ BB}
  (qa : CptSq cA c ga) (qb : CptSq cD cA gb) (qc : CptSq cB c gc) (qd : CptSq cD cB gd)

theorem bcS_sq_sqQ (hB : gb ≫ ga = gd ≫ gc) (hX : qb.gX ≫ qa.gX = qd.gX ≫ qc.gX)
    (hZ : qb.gZ ≫ qa.gZ = qd.gZ ≫ qc.gZ) (hP : qb.gP ≫ qa.gP = qd.gP ≫ qc.gP) (n : ℕ) (F : EtSh Λ X) :
    (pull gb Λ).map ((qa.bcS Λ n).app F) ≫ (qb.bcS Λ n).app ((pull qa.gX Λ).obj F) ≫
      (cD.Rshriek Λ n).map ((Mate.sqQ (Λ := Λ) qd.gX qa.gX qc.gX qb.gX hX).hom.app F) =
    ((Mate.sqQ (Λ := Λ) gd ga gc gb hB).hom.app ((c.Rshriek Λ n).obj F) ≫
      (pull gd Λ).map ((qc.bcS Λ n).app F)) ≫ (qd.bcS Λ n).app ((pull qc.gX Λ).obj F) := by
  have H := bcS_sq qa qb qc qd hB.symm hX.symm hZ.symm hP.symm n F
  rw [sqQ_hom_app_pc', sqQ_hom_app_pc',
    pc'_zigzag qb.gX qa.gX qd.gX qc.gX (qb.gX ≫ qa.gX) (qc.comp qd).gX hX rfl hX hX.symm rfl F,
    pc'_zigzag gb ga gd gc (gb ≫ ga) (gd ≫ gc) hB rfl hB hB.symm rfl ((c.Rshriek Λ n).obj F),
    Category.assoc, Category.assoc]
  exact H

/-- **(★')**: the inverse form with abstract isomorphisms `B`, `B'`. -/
theorem bcS_sq_iso (hB : gb ≫ ga = gd ≫ gc)
    (hZ : qb.gZ ≫ qa.gZ = qd.gZ ≫ qc.gZ) (hP : qb.gP ≫ qa.gP = qd.gP ≫ qc.gP) (n : ℕ) (F : EtSh Λ X)
    {aa : XA ⟶ X} {ad : XD ⟶ XB} (ha : qa.gX = aa) (hd : qd.gX = ad) (wX : qb.gX ≫ aa = ad ≫ qc.gX)
    (B₁ : (pull ga Λ).obj ((c.Rshriek Λ n).obj F) ≅ (cA.Rshriek Λ n).obj ((pull aa Λ).obj F))
    (hB₁ : HEq B₁.hom ((qa.bcS Λ n).app F))
    (B₂ : (pull gd Λ).obj ((cB.Rshriek Λ n).obj ((pull qc.gX Λ).obj F)) ≅
      (cD.Rshriek Λ n).obj ((pull ad Λ).obj ((pull qc.gX Λ).obj F)))
    (hB₂ : HEq B₂.hom ((qd.bcS Λ n).app ((pull qc.gX Λ).obj F))) :
    (pull gb Λ).map B₁.inv ≫ (Mate.sqQ (Λ := Λ) gd ga gc gb hB).hom.app ((c.Rshriek Λ n).obj F) ≫
      (pull gd Λ).map ((qc.bcS Λ n).app F) =
    (qb.bcS Λ n).app ((pull aa Λ).obj F) ≫
      (cD.Rshriek Λ n).map ((Mate.sqQ (Λ := Λ) ad aa qc.gX qb.gX wX).hom.app F) ≫ B₂.inv := by
  subst ha hd
  have e₁ : B₁.hom = (qa.bcS Λ n).app F := eq_of_heq hB₁
  have e₂ : B₂.hom = (qd.bcS Λ n).app ((pull qc.gX Λ).obj F) := eq_of_heq hB₂
  have H := bcS_sq_sqQ qa qb qc qd hB wX hZ hP n F
  rw [← e₁, ← e₂] at H
  exact starIso_alg ((pull gb Λ).mapIso B₁) B₂ _ _ _ H

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MD =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): base change of an isomorphism characterised on the open part

* `idE u hu : u^* ≅ 𝟭` for `u = 𝟙`, `idE_coh`;
* **`key_bc_gen`**: if `key : R^n π_! F ≅ d.ext (R^n f_! F)` is characterised by its restriction along `d.j ≫ d.i`
  (a `bcS`), and the same for `key'`, then `key` is compatible with base change.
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

variable {Λ : Type} [CommRing Λ]

section Key

variable {X X' Y Y' S S' : Scheme.{0}} {g : Y ⟶ S} {g' : Y' ⟶ S'} {d : Cpt g} {d' : Cpt g'} {h : S' ⟶ S}
  (q2 : CptSq d' d h) {fP : X ⟶ d.P} {fP' : X' ⟶ d'.P} {fY : X ⟶ Y} {fY' : X' ⟶ Y'}
  {cP : Cpt fP} {cP' : Cpt fP'} {cY : Cpt fY} {cY' : Cpt fY'} (qP : CptSq cP' cP q2.gP)
  (qY : CptSq cY' cY q2.gX) {e : Y ⟶ d.P} {e' : Y' ⟶ d'.P} (w : CptSq cY cP e) (w' : CptSq cY' cP' e')
  (hu : w.gX = 𝟙 X) (hu' : w'.gX = 𝟙 X') (hk : qY.gX = qP.gX)
  (hB : e' ≫ q2.gP = q2.gX ≫ e) (hZ : w'.gZ ≫ qP.gZ = qY.gZ ≫ w.gZ) (hP : w'.gP ≫ qP.gP = qY.gP ≫ w.gP)

include hZ hP in
/-- The two ways around the cube of `bcS` (identity constraints removed). -/
theorem key_sq (n : ℕ) (F : EtSh Λ X) :
    (Mate.sqQ (Λ := Λ) q2.gX q2.gP e e' hB).hom.app ((cP.Rshriek Λ n).obj F) ≫
        (pull q2.gX Λ).map ((w.bcS Λ n).app F) ≫
        (pull q2.gX Λ).map ((cY.Rshriek Λ n).map ((idE Λ w.gX hu).hom.app F)) ≫
        (qY.bcS Λ n).app F ≫ (cY'.Rshriek Λ n).map ((pullCongr Λ hk).hom.app F) =
      (pull e' Λ).map ((qP.bcS Λ n).app F) ≫ (w'.bcS Λ n).app ((pull qP.gX Λ).obj F) ≫
        (cY'.Rshriek Λ n).map ((idE Λ w'.gX hu').hom.app ((pull qP.gX Λ).obj F)) := by
  have hX : w'.gX ≫ qP.gX = qY.gX ≫ w.gX := by rw [hu, hu', hk, Category.id_comp, Category.comp_id]
  exact keySq_gen (qP.bcS Λ n) (w.bcS Λ n) (qY.bcS Λ n) (w'.bcS Λ n) (Mate.sqQ (Λ := Λ) q2.gX q2.gP e e' hB)
    (Mate.sqQ (Λ := Λ) qY.gX qP.gX w.gX w'.gX hX) (idE Λ w.gX hu) (idE Λ w'.gX hu') (pullCongr Λ hk) F
    (CptSq.bcS_sq_sqQ (Λ := Λ) qP w' w qY hB hX hZ hP n F)
    (idE_coh (Λ := Λ) qY.gX qP.gX hk w.gX hu w'.gX hu' hX F)

end Key

end RamanujanPetersson.EtCupA

end

end


