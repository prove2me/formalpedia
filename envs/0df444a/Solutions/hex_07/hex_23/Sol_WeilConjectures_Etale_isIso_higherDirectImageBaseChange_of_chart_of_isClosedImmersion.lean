-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_chart_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:34.299013+00:00
-- url     : https://prove2.me/submissions/ae7cfab9-7409-42e5-aeb0-1b9bfd224503

import Mathlib
import Definitions.hex_a9.hex_9c.Def_WeilConjectures_Etale_ProperBaseChangeOSh
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Theorems.hex_6e.hex_1a.Thm_WeilConjectures_Etale_ProperBaseChange_bijective_res_phiY_of_isIso
import Theorems.hex_0b.hex_be.Thm_WeilConjectures_Etale_ProperBaseChange_isIso_of_bijective_res_phiY
import Theorems.hex_b0.hex_56.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_projective_of_isClosedImmersion
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_chart_of_isClosedImmersion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.Etale.ProperBaseChange

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim CohPb

set_option backward.isDefEq.respectTransparency.types false

section Comp

variable {X₀ X₁ X₂ : Scheme.{0}} (a : X₂ ⟶ X₁) (b : X₁ ⟶ X₀) {Ω : Type} [Field Ω]
  [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X₂)

lemma bcNComp_fst (V : Nbhd ((t ≫ a) ≫ b)) :
    (bcNComp a b t V).1.left ≫ ShStalk.bcFst (a ≫ b) t V =
      ShStalk.bcFst a t ((ShStalk.bcN b (t ≫ a)).obj V) ≫ ShStalk.bcFst b (t ≫ a) V :=
  pullbackLeftPullbackSndIso_hom_fst _ _ _

lemma rho_comp : ShStalk.rho b (t ≫ a) ≫ ShStalk.rho a t = ShStalk.rho (a ≫ b) t := by
  apply colimit.hom_ext
  rintro ⟨V⟩
  let W' := (ShStalk.bcN b (t ≫ a)).obj V
  let W₁ := (ShStalk.bcN a t).obj W'
  let W₂ := (ShStalk.bcN (a ≫ b) t).obj V
  have h1 := ShStalk.ι_rho b (t ≫ a) V
  have h2 := ShStalk.ι_rho a t W'
  have h3 := ShStalk.ι_rho (a ≫ b) t V
  have h4 : (bcNComp a b t V).1.left.appTop ≫ colimit.ι (shDiagram t) (op W₁) =
      colimit.ι (shDiagram t) (op W₂) := colimit.w (shDiagram t) (bcNComp a b t V).op
  have h5 := bcNComp_fst a b t V
  have e1 : colimit.ι (shDiagram ((t ≫ a) ≫ b)) (op V) ≫ ShStalk.rho b (t ≫ a) ≫
      ShStalk.rho a t = ((ShStalk.bcFst b (t ≫ a) V).appTop ≫
        (ShStalk.bcFst a t W').appTop) ≫ colimit.ι (shDiagram t) (op W₁) :=
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ ShStalk.rho a t) h1).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg ((ShStalk.bcFst b (t ≫ a) V).appTop ≫ ·) h2).trans (Category.assoc _ _ _).symm
  have e2 : colimit.ι (shDiagram ((t ≫ a) ≫ b)) (op V) ≫ ShStalk.rho (a ≫ b) t =
      ((ShStalk.bcFst (a ≫ b) t V).appTop ≫ (bcNComp a b t V).1.left.appTop) ≫
        colimit.ι (shDiagram t) (op W₁) :=
    h3.trans <| (congrArg ((ShStalk.bcFst (a ≫ b) t V).appTop ≫ ·) h4.symm).trans
      (Category.assoc _ _ _).symm
  have e3 : (ShStalk.bcFst b (t ≫ a) V).appTop ≫ (ShStalk.bcFst a t W').appTop =
      (ShStalk.bcFst (a ≫ b) t V).appTop ≫ (bcNComp a b t V).1.left.appTop :=
    (Scheme.Hom.comp_appTop _ _).symm.trans <| (congrArg Scheme.Hom.appTop h5.symm).trans
      (Scheme.Hom.comp_appTop _ _)
  exact e1.trans ((congrArg (· ≫ colimit.ι (shDiagram t) (op W₁)) e3).trans e2.symm)

lemma psi_comp : ShStalk.psi a t ≫ ShStalk.psi b (t ≫ a) = ShStalk.psi (a ≫ b) t := by
  rw [ShStalk.psi, ShStalk.psi, ShStalk.psi, ← Spec.map_comp]
  exact congrArg (fun r ↦ Spec.map r) (rho_comp a b t)

end Comp

section Paste

variable {X X₁ X₂ Y Y₁ Y₂ : Scheme.{0}} {f : Y ⟶ X} {g₁ : X₁ ⟶ X} {f₁ : Y₁ ⟶ X₁} {g₁' : Y₁ ⟶ Y}
  (h₁ : IsPullback g₁' f₁ f g₁) {g₂ : X₂ ⟶ X₁} {f₂ : Y₂ ⟶ X₂} {g₂' : Y₂ ⟶ Y₁}
  (h₂ : IsPullback g₂' f₂ f₁ g₂) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f₁]
  [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ X₂)

lemma phiY_paste : phiY h₂ t ≫ phiY h₁ (t ≫ g₂) = phiY (h₂.paste_horiz h₁) t := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (phiY h₂ t ≫ ·) (phiY_psh h₁ (t ≫ g₂))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g₁') (phiY_psh h₂ t)).trans
        ((Category.assoc _ _ _).trans (phiY_psh (h₂.paste_horiz h₁) t).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (phiY h₂ t ≫ ·) (phiY_snd h₁ (t ≫ g₂))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ShStalk.psi g₁ (t ≫ g₂)) (phiY_snd h₂ t)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (pullback.snd f₂ (tc t) ≫ ·) (psi_comp g₂ g₁ t)).trans
              (phiY_snd (h₂.paste_horiz h₁) t).symm)))))

end Paste

section Converse

variable {X Y X' Y' : Scheme.{0}}
  {f : Y ⟶ X}
  {f' : Y' ⟶ X'}
  [QuasiCompact f]
  [QuasiSeparated f]
  [QuasiCompact f']
  [QuasiSeparated f']

end Converse

end WeilConjectures.Etale.ProperBaseChange
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale.ProperBaseChange (isIso_of_bijective_res_phiY bijective_res_phiY_of_isIso bijective_res_of_iso phiY_paste)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Proper base change at a closed point for a chart of a locally projective morphism -/
theorem _root_.solution
    (K L : Type) [fieldK : Field K] [perfectK : PerfectField K] [fieldL : Field L]
    [perfectL : PerfectField L]
    {A B : Type} [ringA : CommRing A] [ringB : CommRing B] [algKA : Algebra K A]
    [algLB : Algebra L B] [finTypeA : Algebra.FiniteType K A] [finTypeB : Algebra.FiniteType L B]
    {S P P' : Scheme.{0}} (fbar : P ⟶ S) [qcF : QuasiCompact fbar] [qsF : QuasiSeparated fbar]
    (u : Spec (.of A) ⟶ S) [openU : IsOpenImmersion u]
    (N : ℕ) (j : pullback fbar u ⟶ PS A N) [closedJ : IsClosedImmersion j]
    (hj : j ≫ ProjSpace.π A N = pullback.snd fbar u)
    {g₀ : Spec (.of B) ⟶ Spec (.of A)} [closedG : IsClosedImmersion g₀]
    (f' : P' ⟶ Spec (.of B)) [qcF' : QuasiCompact f'] [qsF' : QuasiSeparated f']
    {g'' : P' ⟶ pullback fbar u} (h₀ : IsPullback g'' f' (pullback.snd fbar u) g₀)
    (N' : ℕ) (j' : P' ⟶ PS B N') [closedJ' : IsClosedImmersion j']
    (hj' : j' ≫ ProjSpace.π B N' = f')
    (G : SmallEtaleAbelianSheaf P) (hG : HenselPair.IsTorsionSheaf G) (q : ℕ) :
    IsIso (higherDirectImageBaseChange (h₀.paste_horiz (IsPullback.of_hasPullback fbar u)) q G) := by
  have hu_sq : IsPullback (pullback.fst fbar u) (pullback.snd fbar u) fbar u :=
    IsPullback.of_hasPullback fbar u
  have qcA : QuasiCompact (pullback.snd fbar u) := hj ▸ inferInstance
  have qsA : QuasiSeparated (pullback.snd fbar u) := hj ▸ inferInstance
  refine isIso_of_bijective_res_phiY (h₀.paste_horiz hu_sq) q G fun Ω _ _ t' ↦ ?_
  let GU : SmallEtaleAbelianSheaf (pullback fbar u) :=
    (smallEtalePullback (pullback.fst fbar u)).obj G
  have compA : CompactSpace ↥(pullback fbar u : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd fbar u)
  have qsepA : QuasiSeparatedSpace ↥(pullback fbar u : Scheme.{0}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd fbar u)
  have hGU : HenselPair.IsTorsionSheaf GU := P1BaseChange.isTorsionSheaf_pullback _ hG

  have isoA : IsIso (higherDirectImageBaseChange h₀ q GU) :=
    isIso_higherDirectImageBaseChange_of_projective_of_isClosedImmersion K L (pullback.snd fbar u)
      f' h₀ N j hj N' j' hj' GU hGU q
  have hres := bijective_res_phiY_of_isIso h₀ q GU t'

  have isoPhi := isIso_phiY hu_sq (t' ≫ g₀)
  let eGU : (smallEtalePullback (psh (t' ≫ g₀) (pullback.snd fbar u))).obj GU ≅
      (smallEtalePullback (phiY hu_sq (t' ≫ g₀))).obj
        ((smallEtalePullback (psh ((t' ≫ g₀) ≫ u) fbar)).obj G) :=
    ((smallEtalePullbackComp (psh (t' ≫ g₀) (pullback.snd fbar u)) (pullback.fst fbar u)).app
        G).symm ≪≫
      eqToIso (congrArg (fun k ↦ (smallEtalePullback k).obj G)
        (phiY_psh hu_sq (t' ≫ g₀)).symm) ≪≫
      (smallEtalePullbackComp (phiY hu_sq (t' ≫ g₀)) (psh ((t' ≫ g₀) ≫ u) fbar)).app G
  have hcomp := (bijective_res_iff_comp_right (phiY h₀ t') (phiY hu_sq (t' ≫ g₀))
    ((smallEtalePullback (psh ((t' ≫ g₀) ≫ u) fbar)).obj G) q
    (P1BaseChange.bijective_res_of_isIso _ _ _)).1 (bijective_res_of_iso _ eGU q hres)
  rw [phiY_paste hu_sq h₀ t'] at hcomp
  exact hcomp

end WeilConjectures.Etale
end

end
