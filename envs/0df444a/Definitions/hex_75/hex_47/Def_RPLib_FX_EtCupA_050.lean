-- Prove2me | Definitions.hex_75.hex_47.Def_RPLib_FX_EtCupA_050
-- name    : RPLib_FX_EtCupA_050
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:49:25.524654+00:00
-- url     : https://prove2.me/theorems/7547e728-99a2-5d85-a7ca-29e50f434644
-- title:
--   The relative cup pairing of an open curve over a base, library file 050
-- statement:
--   File 050 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_KRel`: S4-EtCup-A, STALK (K2): base change of "projection formula, then base change"
--   * `S4.Def_RP_EtCupA_MD`: S4-EtCup-A, STALK (K3, sheaf instance): base change of an isomorphism characterised on the open part
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_2c.hex_13.Def_RPLib_FX_EtCupA_025
import Definitions.hex_1e.hex_f9.Def_RPLib_FX_EtCupA_047

/-!
# The relative cup pairing of an open curve over a base, library file 050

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

* `S4.Def_RP_EtCupA_KRel`: S4-EtCup-A, STALK (K2): base change of "projection formula, then base change"
* `S4.Def_RP_EtCupA_MD`: S4-EtCup-A, STALK (K3, sheaf instance): base change of an isomorphism characterised on the open part
-/

set_option autoImplicit false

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

namespace CptSq

variable {Λ : Type} [CommRing Λ] {X XA XB XD B BA BB BD : Scheme.{0}} {f : X ⟶ B} {fA : XA ⟶ BA}
  {fB : XB ⟶ BB} {fD : XD ⟶ BD} {c : Cpt f} {cA : Cpt fA} {cB : Cpt fB} {cD : Cpt fD}
  {ga : BA ⟶ B} {gb : BD ⟶ BA} {gc : BB ⟶ B} {gd : BD ⟶ BB}
  (qa : CptSq cA c ga) (qb : CptSq cD cA gb) (qc : CptSq cB c gc) (qd : CptSq cD cB gd)

theorem kunRel_gen (hB : gb ≫ ga = gd ≫ gc)
    (hZ : qb.gZ ≫ qa.gZ = qd.gZ ≫ qc.gZ) (hP : qb.gP ≫ qa.gP = qd.gP ≫ qc.gP) (n : ℕ) (F : EtSh Λ X)
    (L : EtSh Λ BA)
    {aa : XA ⟶ X} {ad : XD ⟶ XB} (ha : qa.gX = aa) (hd : qd.gX = ad) (wX : qb.gX ≫ aa = ad ≫ qc.gX)
    (B₁ : (pull ga Λ).obj ((c.Rshriek Λ n).obj F) ≅ (cA.Rshriek Λ n).obj ((pull aa Λ).obj F))
    (hB₁ : HEq B₁.hom ((qa.bcS Λ n).app F))
    (B₂ : (pull gd Λ).obj ((cB.Rshriek Λ n).obj ((pull qc.gX Λ).obj F)) ≅
      (cD.Rshriek Λ n).obj ((pull ad Λ).obj ((pull qc.gX Λ).obj F)))
    (hB₂ : HEq B₂.hom ((qd.bcS Λ n).app ((pull qc.gX Λ).obj F)))
    (P₁ : (cA.Rshriek Λ n).obj ((pull aa Λ).obj F) ⊗ L ≅
      (cA.Rshriek Λ n).obj ((pull aa Λ).obj F ⊗ (pull fA Λ).obj L))
    (P₀ : (cD.Rshriek Λ n).obj ((pull qb.gX Λ).obj ((pull aa Λ).obj F)) ⊗ (pull gb Λ).obj L ≅
      (cD.Rshriek Λ n).obj ((pull qb.gX Λ).obj ((pull aa Λ).obj F) ⊗ (pull fD Λ).obj ((pull gb Λ).obj L)))
    (P₂ : (cD.Rshriek Λ n).obj ((pull ad Λ).obj ((pull qc.gX Λ).obj F)) ⊗ (pull gb Λ).obj L ≅
      (cD.Rshriek Λ n).obj ((pull ad Λ).obj ((pull qc.gX Λ).obj F) ⊗ (pull fD Λ).obj ((pull gb Λ).obj L)))
    (hP₁ : (pull gb Λ).map P₁.inv ≫ pullTensMap Λ gb ((cA.Rshriek Λ n).obj ((pull aa Λ).obj F)) L ≫
        ((qb.bcS Λ n).app ((pull aa Λ).obj F) ▷ (pull gb Λ).obj L) =
      (qb.bcS Λ n).app ((pull aa Λ).obj F ⊗ (pull fA Λ).obj L) ≫
        (cD.Rshriek Λ n).map (bcTensS Λ qb ((pull aa Λ).obj F) L) ≫ P₀.inv)
    (hP₂ : ∀ φ : (pull qb.gX Λ).obj ((pull aa Λ).obj F) ⟶ (pull ad Λ).obj ((pull qc.gX Λ).obj F),
      ((cD.Rshriek Λ n).map φ ▷ (pull gb Λ).obj L) ≫ P₂.hom =
        P₀.hom ≫ (cD.Rshriek Λ n).map (φ ▷ (pull fD Λ).obj ((pull gb Λ).obj L)))
    (J₁ : (cA.Rshriek Λ n).obj ((pull aa Λ).obj F ⊗ (pull fA Λ).obj L) ≅
      (pull ga Λ).obj ((c.Rshriek Λ n).obj F) ⊗ L) (hJ₁ : J₁ = P₁.symm ≪≫ whiskerRightIso B₁.symm L)
    (J₂ : (cD.Rshriek Λ n).obj ((pull ad Λ).obj ((pull qc.gX Λ).obj F) ⊗ (pull fD Λ).obj ((pull gb Λ).obj L)) ≅
      (pull gd Λ).obj ((cB.Rshriek Λ n).obj ((pull qc.gX Λ).obj F)) ⊗ (pull gb Λ).obj L)
    (hJ₂ : J₂ = P₂.symm ≪≫ whiskerRightIso B₂.symm ((pull gb Λ).obj L)) :
    (pull gb Λ).map J₁.hom ≫ pullTensMap Λ gb ((pull ga Λ).obj ((c.Rshriek Λ n).obj F)) L ≫
      (((Mate.sqQ (Λ := Λ) gd ga gc gb hB).hom.app ((c.Rshriek Λ n).obj F) ≫
        (pull gd Λ).map ((qc.bcS Λ n).app F)) ▷ (pull gb Λ).obj L) =
    (qb.bcS Λ n).app ((pull aa Λ).obj F ⊗ (pull fA Λ).obj L) ≫
      (cD.Rshriek Λ n).map (bcTensS Λ qb ((pull aa Λ).obj F) L ≫
        ((Mate.sqQ (Λ := Λ) ad aa qc.gX qb.gX wX).hom.app F ▷ (pull fD Λ).obj ((pull gb Λ).obj L))) ≫ J₂.hom := by
  have star := bcS_sq_iso qa qb qc qd hB hZ hP n F ha hd wX B₁ hB₁ B₂ hB₂
  have star' := congrArg (· ▷ (pull gb Λ).obj L) star
  simp only [comp_whiskerRight] at star'
  have hk := kk_inv _ _ (hP₂ ((Mate.sqQ (Λ := Λ) ad aa qc.gX qb.gX wX).hom.app F))
  have hn := pullTensMap_natural_left (Λ := Λ) gb B₁.inv L
  subst hJ₁ hJ₂
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.symm_hom, Functor.map_comp, Functor.map_comp, comp_whiskerRight]
  exact kunRel_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn star' hP₁ hk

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

include hZ hP hu hu' hk hB in
/-- **Base change of an isomorphism characterised on the open part.** -/
theorem key_bc_gen (he : e = d.j ≫ d.i) (he' : e' = d'.j ≫ d'.i) (n : ℕ) (F : EtSh Λ X)
    (key : (cP.Rshriek Λ n).obj F ≅ (push d.i Λ).obj ((lsh d.j Λ).obj ((cY.Rshriek Λ n).obj F)))
    (key' : (cP'.Rshriek Λ n).obj ((pull qP.gX Λ).obj F) ≅
      (push d'.i Λ).obj ((lsh d'.j Λ).obj ((cY'.Rshriek Λ n).obj ((pull qP.gX Λ).obj F))))
    (hkey : (pull e Λ).map key.hom ≫ tauE d.j d.i e he ((cY.Rshriek Λ n).obj F) =
      (w.bcS Λ n).app F ≫ (cY.Rshriek Λ n).map ((idE Λ w.gX hu).hom.app F) ≫
        (lshPullAdj d.j Λ).unit.app ((cY.Rshriek Λ n).obj F))
    (hkey' : (pull e' Λ).map key'.hom ≫ tauE d'.j d'.i e' he' ((cY'.Rshriek Λ n).obj ((pull qP.gX Λ).obj F)) =
      (w'.bcS Λ n).app ((pull qP.gX Λ).obj F) ≫
        (cY'.Rshriek Λ n).map ((idE Λ w'.gX hu').hom.app ((pull qP.gX Λ).obj F)) ≫
        (lshPullAdj d'.j Λ).unit.app ((cY'.Rshriek Λ n).obj ((pull qP.gX Λ).obj F)))
    (x : (pull q2.gP Λ).obj ((push d.i Λ).obj ((lsh d.j Λ).obj ((cY.Rshriek Λ n).obj F))) ≅
      (push d'.i Λ).obj ((lsh d'.j Λ).obj ((pull q2.gX Λ).obj ((cY.Rshriek Λ n).obj F))))
    (hx : x.hom = (pullPushSq q2.pbi ((lsh d.j Λ).obj ((cY.Rshriek Λ n).obj F))).hom ≫
      (push d'.i Λ).map (pullLshSq q2.pbj ((cY.Rshriek Λ n).obj F)).hom) :
    (pull q2.gP Λ).map key.hom ≫ x.hom ≫ (push d'.i Λ).map ((lsh d'.j Λ).map
        ((qY.bcS Λ n).app F ≫ (cY'.Rshriek Λ n).map ((pullCongr Λ hk).hom.app F))) =
      (qP.bcS Λ n).app F ≫ key'.hom := by
  refine tauE_inj d' e' he' ((pull q2.gP Λ).mapIso key ≪≫ x).symm _ _ ?_
  exact key_alg (pull q2.gP Λ) (pull e Λ) (pull e' Λ) (pull q2.gX Λ)
    (Mate.sqQ (Λ := Λ) q2.gX q2.gP e e' hB).hom key.hom (tauE d.j d.i e he _) _ _ _ hkey
    x.hom (tauE d'.j d'.i e' he' _) (kapE d.j d'.j q2.gX q2.gZ q2.pbj.w _ (pullLshSq q2.pbj _)) (extS_tau q2 e he e' he' hB _ x.hom hx)
    _ (tauE d'.j d'.i e' he' _) _ (tauE_nat d'.j d'.i e' he' _) _ (unit_kapE q2 _) _ _
    ((lshPullAdj d'.j Λ).unit.naturality _).symm _ key'.hom _ _ hkey'
    (key_sq q2 qP qY w w' hu hu' hk hB hZ hP n F)

end Key

end RamanujanPetersson.EtCupA

end

end


