-- Prove2me | solution 1 for WeilConjectures.Etale.RSts.germ_baseChange_globalSection_coeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:38.019728+00:00
-- url     : https://prove2.me/submissions/9d55c000-6a58-4eb4-9af7-77cf5829fff8

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSts.germ_baseChange_globalSection_coeff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.CompactTrace

namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_ctsExt {Omega : Type} [Field Omega] [IsSepClosed Omega] {Y : Scheme.{0}}
    (c : Y ⟶ Spec (.of Omega)) (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (z : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) G q) :
    cohomologyToStalk c q G (WeilConjectures.P1Proper.ElemFib.extTopEquiv G q z) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber (topEtale _)
        (tP (𝟙 (Spec (.of Omega)))) ((higherDirectImage c q).obj G).obj
        (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection c q z) :=
  congrArg (fun w => ((Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber (topEtale _)
      (tP (𝟙 (Spec (.of Omega)))) ((higherDirectImage c q).obj G).obj).hom
      (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSectionHom c q G w))
    ((WeilConjectures.P1Proper.ElemFib.extTopEquiv G q).symm_apply_apply z)

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_germEq {S : Scheme.{0}} {Omega : Type} [Field Omega] [IsSepClosed Omega]
    (t s : Spec (.of Omega) ⟶ S) (h : t = s) (R : SmallEtaleAbelianSheaf S)
    (z : ToType (R.obj.obj (Opposite.op (topEtale S)))) :
    (eqToHom (congrArg (fun u : Spec (.of Omega) ⟶ S => (Scheme.pointSmallEtale u).sheafFiber (A := Ab.{1}))
        h.symm)).app R ((Scheme.pointSmallEtale s).toPresheafFiber (topEtale S) (tP s) R.obj z) =
      (Scheme.pointSmallEtale t).toPresheafFiber (topEtale S) (tP t) R.obj z := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- Germ at the identity of the base change of a global class -/
theorem _root_.solution {S' P' Ps : Scheme.{0}} {f' : P' ⟶ S'} {iF : Ps ⟶ P'} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {sn : Ps ⟶ Spec (.of Ω)} {s' : Spec (.of Ω) ⟶ S'} (h₁ : IsPullback iF sn f' s')
    [QuasiCompact f'] [QuasiSeparated f'] [QuasiCompact sn] [QuasiSeparated sn] (q : ℕ)
    (F : SmallEtaleAbelianSheaf P') {H : SmallEtaleAbelianSheaf Ps} (c : (smallEtalePullback iF).obj F ⟶ H)
    (ξ : Abelian.Ext (freeSheaf (smallEtaleSiteTopology P') (topEtale P')) F q) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber.map ((higherDirectImage sn q).map c)
      ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber.map (higherDirectImageBaseChange h₁ q F)
        ((stalkToPulledStalkIso s').hom.app ((higherDirectImage f' q).obj F)
          ((Scheme.pointSmallEtale s').toPresheafFiber (topEtale S') (tP s') ((higherDirectImage f' q).obj F).obj
            (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection f' q ξ)))) =
    cohomologyToStalk sn q H (WeilConjectures.P1Proper.ElemFib.extTopEquiv H q
      ((GabberAffine.res iF F q ξ).comp (Abelian.Ext.mk₀ c) (add_zero q))) := by
  have hg := WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_germ_baseChange h₁
    (𝟙 (Spec (.of Ω))) q ξ
  have hz := ts_germEq (𝟙 (Spec (.of Ω)) ≫ s') s' (Category.id_comp s') ((higherDirectImage f' q).obj F)
    (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection f' q ξ)
  rw [stalkToPulledStalkIso, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply, eqToIso.hom]
  erw [hz]
  refine (congrArg (fun y => (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber.map
    ((higherDirectImage sn q).map c) y) hg).trans ?_
  rw [ts_ctsExt, ← WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_coefficient]
  exact (Scheme.pointSmallEtale (𝟙 _)).toPresheafFiber_naturality_apply ((higherDirectImage sn q).map c).hom
    (topEtale _) (tP _) _

end WeilConjectures.Etale.RSts
end

end
