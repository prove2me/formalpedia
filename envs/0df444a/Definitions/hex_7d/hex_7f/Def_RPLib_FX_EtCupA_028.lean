-- Prove2me | Definitions.hex_7d.hex_7f.Def_RPLib_FX_EtCupA_028
-- name    : RPLib_FX_EtCupA_028
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:39:16.999535+00:00
-- url     : https://prove2.me/theorems/7d7f622b-21bb-5fa1-a0a9-ca5616294a52
-- title:
--   The relative cup pairing of an open curve over a base, library file 028
-- statement:
--   File 028 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Degeneration_TrV`: S4-Degeneration, transport composition (FIB-BR T1): vertical pasting of base change cells
--   * `S4.Def_RP_EtCupA_SqComp`: S4-EtCup-A, STALK (K2, L2): composite squares of compactifications
--   * `S4.Def_RP_EtCupA_KCoh`: S4-EtCup-A, STALK (K2): `bcTensIsoS` is the plain pull square iso
--   * `S4.Def_RP_EtCupA_KRelB`: S4-EtCup-A, STALK (K2): `kunRelIso` commutes with base change
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_48.hex_6b.Def_RPLib_FX_EtCupA_013
import Definitions.hex_9c.hex_ed.Def_RPLib_FX_EtCupA_020

/-!
# The relative cup pairing of an open curve over a base, library file 028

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

* `S4.Def_RP_Degeneration_TrV`: S4-Degeneration, transport composition (FIB-BR T1): vertical pasting of base change cells
* `S4.Def_RP_EtCupA_SqComp`: S4-EtCup-A, STALK (K2, L2): composite squares of compactifications
* `S4.Def_RP_EtCupA_KCoh`: S4-EtCup-A, STALK (K2): `bcTensIsoS` is the plain pull square iso
* `S4.Def_RP_EtCupA_KRelB`: S4-EtCup-A, STALK (K2): `kunRelIso` commutes with base change
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Degeneration_TrV =====
section

/-!
# S4-Degeneration, transport composition (FIB-BR T1): vertical pasting of base change cells

`sqQ_hom_app'` (the pull-square iso through any diagonal `t`), **`sqQ_pasteV`** (pull squares paste along the
pull direction, from `pullCompIso'_assoc`) and **`bcCell_pasteV`**: base change cells paste along the pull
direction (counit characterisation of the mate). All schemes and maps are variables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithB2T

universe u

variable {Λ : Type u} [CommRing Λ]

section PasteV

variable {X Y Xs1 Ys1 Xs2 Ys2 : Scheme.{u}} (h : X ⟶ Y)
  (ιX1 : Xs1 ⟶ X) (ιY1 : Ys1 ⟶ Y) (h1' : Xs1 ⟶ Ys1) (w1 : h1' ≫ ιY1 = ιX1 ≫ h)
  (ιX2 : Xs2 ⟶ Xs1) (ιY2 : Ys2 ⟶ Ys1) (h2' : Xs2 ⟶ Ys2) (w2 : h2' ≫ ιY2 = ιX2 ≫ h1')
  (ιX : Xs2 ⟶ X) (hX : ιX = ιX2 ≫ ιX1) (ιY : Ys2 ⟶ Y) (hY : ιY = ιY2 ≫ ιY1) (w : h2' ≫ ιY = ιX ≫ h)

/-- **Pull squares paste along the pull direction.** -/
theorem sqQ_pasteV (Q : EtSh Λ Y) :
    (pull h2' Λ).map ((pullCompIso' Λ ιY2 ιY1 ιY hY).hom.app Q) ≫
        (Mate.sqQ (Λ := Λ) ιX2 ιY2 h1' h2' w2).hom.app ((pull ιY1 Λ).obj Q) ≫
        (pull ιX2 Λ).map ((Mate.sqQ (Λ := Λ) ιX1 ιY1 h h1' w1).hom.app Q) =
      (Mate.sqQ (Λ := Λ) ιX ιY h h2' w).hom.app Q ≫ (pullCompIso' Λ ιX2 ιX1 ιX hX).hom.app ((pull h Λ).obj Q) := by
  have h3 : h2' ≫ ιY = (h2' ≫ ιY2) ≫ ιY1 := by rw [hY, Category.assoc]
  have h1 : h2' ≫ ιY = ιX2 ≫ (h1' ≫ ιY1) := by rw [h3, w2, Category.assoc]
  rw [sqQ_hom_app' ιX2 ιY2 h1' h2' w2, sqQ_hom_app' ιX1 ιY1 h h1' w1, sqQ_hom_app' ιX ιY h h2' w]
  have s1 := pullCompIso'_assoc (Λ := Λ) h2' ιY2 ιY1 (h2' ≫ ιY2) ιY (h2' ≫ ιY) rfl hY h3 rfl Q
  have s2 := pullCompIso'_assoc (Λ := Λ) ιX2 h1' ιY1 (h2' ≫ ιY2) (h1' ≫ ιY1) (h2' ≫ ιY) h1 rfl h3 w2 Q
  have s3 := pullCompIso'_assoc (Λ := Λ) ιX2 ιX1 h ιX (h1' ≫ ιY1) (h2' ≫ ιY) h1 w1 w hX Q
  rw [← cancel_epi ((pullCompIso' Λ h2' ιY (h2' ≫ ιY) rfl).hom.app Q)]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% s1, Iso.hom_inv_id_app_assoc, reassoc_of% s2.symm, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, s3]

/-- **Base change cells paste along the pull direction.** -/
theorem bcCell_pasteV (G : EtSh Λ X) :
    (pullCompIso' Λ ιY2 ιY1 ιY hY).hom.app ((push h Λ).obj G) ≫
        (pull ιY2 Λ).map ((bcCell Λ ιX1 ιY1 h h1' w1).app G) ≫
        (bcCell Λ ιX2 ιY2 h1' h2' w2).app ((pull ιX1 Λ).obj G) =
      (bcCell Λ ιX ιY h h2' w).app G ≫ (push h2' Λ).map ((pullCompIso' Λ ιX2 ιX1 ιX hX).hom.app G) := by
  have c2 := bcCell_counit Λ ιX2 ιY2 h1' h2' w2 ((pull ιX1 Λ).obj G)
  have c1 := bcCell_counit Λ ιX1 ιY1 h h1' w1 G
  have c := bcCell_counit Λ ιX ιY h h2' w G
  have P := sqQ_pasteV h ιX1 ιY1 h1' w1 ιX2 ιY2 h2' w2 ιX hX ιY hY w ((push h Λ).obj G)
  have n2 := (Mate.sqQ (Λ := Λ) ιX2 ιY2 h1' h2' w2).hom.naturality ((bcCell Λ ιX1 ιY1 h h1' w1).app G)
  simp only [Functor.comp_map] at n2
  have n3 : (pull ιX Λ).map ((pullAdj h Λ).counit.app G) ≫ (pullCompIso' Λ ιX2 ιX1 ιX hX).hom.app G =
      (pullCompIso' Λ ιX2 ιX1 ιX hX).hom.app ((pull h Λ).obj ((push h Λ).obj G)) ≫
        (pull ιX2 Λ).map ((pull ιX1 Λ).map ((pullAdj h Λ).counit.app G)) :=
    (pullCompIso' Λ ιX2 ιX1 ιX hX).hom.naturality ((pullAdj h Λ).counit.app G)
  obtain ⟨KY, hKY⟩ : ∃ T, T = pullCompIso' Λ ιY2 ιY1 ιY hY := ⟨_, rfl⟩
  obtain ⟨KX, hKX⟩ : ∃ T, T = pullCompIso' Λ ιX2 ιX1 ιX hX := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ T, T = Mate.sqQ (Λ := Λ) ιX2 ιY2 h1' h2' w2 := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ T, T = Mate.sqQ (Λ := Λ) ιX1 ιY1 h h1' w1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ T, T = Mate.sqQ (Λ := Λ) ιX ιY h h2' w := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ T, T = bcCell Λ ιX2 ιY2 h1' h2' w2 := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ T, T = bcCell Λ ιX1 ιY1 h h1' w1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ T, T = bcCell Λ ιX ιY h h2' w := ⟨_, rfl⟩
  rw [← hB2, ← hS2] at c2
  rw [← hB1, ← hS1] at c1
  rw [← hB, ← hS] at c
  rw [← hS2, ← hB1] at n2
  rw [← hKX] at n3
  rw [← hKY, ← hS2, ← hS1, ← hS, ← hKX] at P
  rw [← hKY, ← hKX, ← hB1, ← hB2, ← hB]
  apply ((pullAdj h2' Λ).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, Adjunction.counit_naturality]
  rw [c2, reassoc_of% c, reassoc_of% n2, ← Functor.map_comp, c1, Functor.map_comp, n3, reassoc_of% P]

end PasteV

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtCupA_SqComp =====
section

/-!
# S4-EtCup-A, STALK (K2, L2): composite squares of compactifications

`CptSq.comp q₁ q₂ : CptSq c'' c (gB' ≫ gB)` for `q₁ : CptSq c' c gB`, `q₂ : CptSq c'' c' gB'` (pullback squares
pasted horizontally), and the pasting of the extension isomorphisms: `lshS_comp` (the `j_!` part, from
`lshPaste`) and `extS_comp` (`extS` of the composite square, via `bcCell_pasteV`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1 RamanujanPetersson.Degeneration

universe u

namespace CptSq

variable {Λ : Type u} [CommRing Λ] {X'' B'' X' B' X B : Scheme.{u}} {f'' : X'' ⟶ B''} {f' : X' ⟶ B'}
  {f : X ⟶ B} {c'' : Cpt f''} {c' : Cpt f'} {c : Cpt f} {gB' : B'' ⟶ B'} {gB : B' ⟶ B}
  (q₁ : CptSq c' c gB) (q₂ : CptSq c'' c' gB')

/-- **`extS` of the composite square** is the paste of the two `extS`. -/
theorem extS_comp (F : EtSh Λ X) :
    (pullCompIso' Λ q₂.gP q₁.gP (q₁.comp q₂).gP rfl).hom.app ((c.ext Λ).obj F) ≫
      (pull q₂.gP Λ).map ((q₁.extS Λ).hom.app F) ≫ (q₂.extS Λ).hom.app ((pull q₁.gX Λ).obj F) =
    ((q₁.comp q₂).extS Λ).hom.app F ≫
      (push c''.i Λ).map ((lsh c''.j Λ).map ((pullCompIso' Λ q₂.gX q₁.gX (q₁.comp q₂).gX rfl).hom.app F)) := by
  rw [extS_hom_app, extS_hom_app, extS_hom_app, pullPushSq_hom_eq, pullPushSq_hom_eq, pullPushSq_hom_eq,
    Functor.map_comp]
  simp only [Category.assoc]
  have N := (bcCell Λ q₂.gZ q₂.gP c'.i c''.i q₂.pbi.w.symm).naturality (pullLshSq q₁.pbj F).hom
  rw [Functor.comp_map, Functor.comp_map] at N
  rw [reassoc_of% N]
  have P := bcCell_pasteV (Λ := Λ) c.i q₁.gZ q₁.gP c'.i q₁.pbi.w.symm q₂.gZ q₂.gP c''.i q₂.pbi.w.symm
    (q₁.comp q₂).gZ rfl (q₁.comp q₂).gP rfl (q₁.comp q₂).pbi.w.symm ((lsh c.j Λ).obj F)
  erw [reassoc_of% P]
  rw [← Functor.map_comp, ← Functor.map_comp, lshS_comp q₁ q₂ F, Functor.map_comp]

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

section Gen

variable {Λ : Type} [CommRing Λ] {X' Z' P' B' X Z P B : Scheme.{0}} {j : X ⟶ Z} {i : Z ⟶ P} {fb : P ⟶ B}
  {f : X ⟶ B} {j' : X' ⟶ Z'} {i' : Z' ⟶ P'} {fb' : P' ⟶ B'} {f' : X' ⟶ B'} {gX : X' ⟶ X} {gZ : Z' ⟶ Z}
  {gP : P' ⟶ P} {gB : B' ⟶ B}

/-- **Three pull squares paste** (through the comparison `(pull j) (pull i) (pull fb) ≅ pull f`). -/
theorem kapCoh (w1 : gX ≫ j = j' ≫ gZ) (w2 : i' ≫ gP = gZ ≫ i) (w3 : fb' ≫ gB = gP ≫ fb)
    (h : (j ≫ i) ≫ fb = f) (h' : (j' ≫ i') ≫ fb' = f') (w : gX ≫ f = f' ≫ gB) (L : EtSh Λ B) :
    (pull gX Λ).map ((pullCompIso Λ j i).inv.app ((pull fb Λ).obj L) ≫
        (pullCompIso Λ (j ≫ i) fb).inv.app L ≫ (pullCongr Λ h).hom.app L) ≫
      (Mate.sqQ (Λ := Λ) f' f gB gX w).hom.app L =
    (Mate.sqQ (Λ := Λ) j' j gZ gX w1).hom.app ((pull i Λ).obj ((pull fb Λ).obj L)) ≫
      (pull j' Λ).map ((Mate.sqQ (Λ := Λ) gZ gP i i' w2).inv.app ((pull fb Λ).obj L) ≫
        (pull i' Λ).map ((Mate.sqQ (Λ := Λ) gP gB fb fb' w3).inv.app L)) ≫
      (pullCompIso Λ j' i').inv.app ((pull fb' Λ).obj ((pull gB Λ).obj L)) ≫
        (pullCompIso Λ (j' ≫ i') fb').inv.app ((pull gB Λ).obj L) ≫ (pullCongr Λ h').hom.app ((pull gB Λ).obj L) := by
  have w12 : gX ≫ (j ≫ i) = (j' ≫ i') ≫ gP := by rw [reassoc_of% w1, Category.assoc, w2]
  have pA := Degeneration.sqQ_pasteV (Λ := Λ) gP i' i gZ w2.symm j' j gX w1 (j' ≫ i') rfl (j ≫ i) rfl w12
    ((pull fb Λ).obj L)
  have pB := Degeneration.sqQ_pasteV (Λ := Λ) gB fb' fb gP w3.symm (j' ≫ i') (j ≫ i) gX w12 f' h'.symm f h.symm w L
  -- KERNEL RULE s10: switch the proofs at the level of the regular definition `sqQ`
  have hp2 : Mate.sqQ (Λ := Λ) gZ gP i i' w2.symm.symm = Mate.sqQ (Λ := Λ) gZ gP i i' w2 := rfl
  have hp3 : Mate.sqQ (Λ := Λ) gP gB fb fb' w3.symm.symm = Mate.sqQ (Λ := Λ) gP gB fb fb' w3 := rfl
  rw [sqQ_flip_nt i gP gZ i' w2.symm, hp2] at pA
  rw [sqQ_flip_nt fb gB gP fb' w3.symm, hp3] at pB
  rw [← EtArithB2T.pullCompIso_eq', ← EtArithB2T.pullCompIso_eq'] at pA
  have nat := (pullCompIso Λ j' i').hom.naturality ((Mate.sqQ (Λ := Λ) gP gB fb fb' w3).inv.app L)
  rw [← NatTrans.comp_app, pciInv0, ← NatTrans.comp_app, pciInv0, Functor.map_comp, Functor.map_comp]
  exact kapCoh_alg ((pull gX Λ).mapIso ((pullCompIso Λ j i).app ((pull fb Λ).obj L)))
    ((pull gX Λ).mapIso ((pullCompIso' Λ (j ≫ i) fb f h.symm).app L)) _ _
    ((pullCompIso Λ j' i').app ((pull gP Λ).obj ((pull fb Λ).obj L))) _ _ _
    ((pullCompIso' Λ (j' ≫ i') fb' f' h'.symm).app ((pull gB Λ).obj L)) _
    ((pullCompIso Λ j' i').app ((pull fb' Λ).obj ((pull gB Λ).obj L))) pA pB nat

/-- `kapCoh` for abstract isomorphisms (KERNEL RULE s14): `k`, `k'` the `kappaE`s, `t` the `tIsoS`. -/
theorem kapCoh_iso (w1 : gX ≫ j = j' ≫ gZ) (w2 : i' ≫ gP = gZ ≫ i) (w3 : fb' ≫ gB = gP ≫ fb)
    (h : (j ≫ i) ≫ fb = f) (h' : (j' ≫ i') ≫ fb' = f') (w : gX ≫ f = f' ≫ gB) (L : EtSh Λ B)
    (k : (pull j Λ).obj ((pull i Λ).obj ((pull fb Λ).obj L)) ≅ (pull f Λ).obj L)
    (hk : k = ((pullCompIso Λ j i).app _).symm ≪≫ ((pullCompIso Λ (j ≫ i) fb).app L).symm ≪≫
      (pullCongr Λ h).app L)
    (k' : (pull j' Λ).obj ((pull i' Λ).obj ((pull fb' Λ).obj ((pull gB Λ).obj L))) ≅
      (pull f' Λ).obj ((pull gB Λ).obj L))
    (hk' : k' = ((pullCompIso Λ j' i').app _).symm ≪≫
      ((pullCompIso Λ (j' ≫ i') fb').app ((pull gB Λ).obj L)).symm ≪≫ (pullCongr Λ h').app ((pull gB Λ).obj L))
    (t : (pull gZ Λ).obj ((pull i Λ).obj ((pull fb Λ).obj L)) ≅
      (pull i' Λ).obj ((pull fb' Λ).obj ((pull gB Λ).obj L)))
    (ht : t = (Mate.sqQ (Λ := Λ) gZ gP i i' w2).symm.app ((pull fb Λ).obj L) ≪≫
      (pull i' Λ).mapIso ((Mate.sqQ (Λ := Λ) gP gB fb fb' w3).symm.app L))
    (T : (pull gX Λ).obj ((pull f Λ).obj L) ≅ (pull f' Λ).obj ((pull gB Λ).obj L))
    (hT : T = (pull gX Λ).mapIso k.symm ≪≫
      (Mate.sqQ (Λ := Λ) j' j gZ gX w1).app ((pull i Λ).obj ((pull fb Λ).obj L)) ≪≫ (pull j' Λ).mapIso t ≪≫ k') :
    T.hom = (Mate.sqQ (Λ := Λ) f' f gB gX w).hom.app L := by
  have h2 := kapCoh (Λ := Λ) w1 w2 w3 h h' w L
  have h1 : (pull gX Λ).map k.hom ≫ T.hom = (Mate.sqQ (Λ := Λ) j' j gZ gX w1).hom.app
      ((pull i Λ).obj ((pull fb Λ).obj L)) ≫ (pull j' Λ).map t.hom ≫ k'.hom := by
    rw [hT, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, Iso.symm_hom,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.app_hom]
  rw [← cancel_epi ((pull gX Λ).map k.hom), h1, hk, hk', ht]
  -- `rw`, not `simp only`: the `rfl`-lemmas stay propositional for the kernel
  repeat rw [Iso.trans_hom]
  rw [Functor.mapIso_hom]
  repeat rw [Iso.symm_hom]
  repeat rw [Iso.app_inv]
  repeat rw [Iso.app_hom]
  repeat rw [Iso.symm_hom]
  exact h2.symm

end Gen

namespace CptSq

variable {Λ : Type} [CommRing Λ] {X' B' X B : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f}
  {gB : B' ⟶ B} (q : CptSq c' c gB)

/-- **`bcTensIsoS` is the pull square iso of `(gX, gB)`.** -/
theorem bcTensIsoS_eq (w : q.gX ≫ f = f' ≫ gB) (L : EtSh Λ B) :
    (bcTensIsoS Λ q L).hom = (Mate.sqQ (Λ := Λ) f' f gB q.gX w).hom.app L :=
  kapCoh_iso (Λ := Λ) q.pbj.w q.pbi.w.symm q.hf (by rw [Category.assoc, c.comm])
    (by rw [Category.assoc, c'.comm]) w L (kappaE Λ c L) rfl (kappaE Λ c' ((pull gB Λ).obj L)) rfl
    (tIsoS Λ q L) rfl (bcTensIsoS Λ q L) rfl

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

theorem boxSq_eq {c1 : Cpt f1} {c1' : Cpt f1'} {g : S' ⟶ S} (q1 : CptSq c1' c1 g) (h2 : X2' ⟶ X2)
    (hY : f2' ≫ g = h2 ≫ f2) (K1 : EtSh Λ X1) (K2 : EtSh Λ X2)
    (h1 : (q1.bc h2 hY).gX ≫ pullback.fst f1 f2 = pullback.fst f1' f2' ≫ q1.gX)
    (h2' : (q1.bc h2 hY).gX ≫ pullback.snd f1 f2 = pullback.snd f1' f2' ≫ h2) :
    CptSq.bcTensS Λ (q1.bc h2 hY) ((pull (pullback.fst f1 f2) Λ).obj K1) K2 ≫
        ((Mate.sqQ (Λ := Λ) (pullback.fst f1' f2') (pullback.fst f1 f2) q1.gX (q1.bc h2 hY).gX h1).hom.app K1 ▷
          (pull (pullback.snd f1' f2') Λ).obj ((pull h2 Λ).obj K2)) =
      boxSq Λ q1.gX h2 (q1.bc h2 hY).gX h1 h2' K1 K2 := by
  rw [CptSq.bcTensS_eq, CptSq.bcTensIsoS_eq _ h2', boxSq, Category.assoc, MonoidalCategory.tensorHom_def']

end Box

end RamanujanPetersson.EtCupA

end

end


