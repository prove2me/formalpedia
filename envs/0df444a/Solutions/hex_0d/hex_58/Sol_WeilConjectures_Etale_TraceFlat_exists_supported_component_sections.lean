-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.exists_supported_component_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:41:58.374664+00:00
-- url     : https://prove2.me/submissions/ba217a9a-8d4c-451c-b58e-77988d96e389

import Mathlib
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_37.hex_8a.Def_WeilConjectures_Etale_TraceFlatLocalSections
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Theorems.hex_36.hex_4e.Thm_WeilConjectures_Etale_TraceFlat_exists_component_sections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.exists_supported_component_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)

namespace WeilConjectures.Etale.TraceFlat

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]

variable {Y : Scheme.{0}} (p : P ⟶ Y) [IsFinite p]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)

local notation "G" => Functor.obj (smallEtalePullback (j ≫ p) ⋙ shriek j) F
local notation "H" => Functor.obj (smallEtalePushforward p) (Functor.obj (smallEtalePullback p) F)
local notation "Hs" => Functor.obj (smallEtalePushforward p) G

set_option backward.isDefEq.respectTransparency.types false in

/-- Stalk components of a supported section vanish off the open -/
theorem _root_.solution
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : ToType ((Hs).obj.obj (op V))) :
    let α := (smallEtalePushforward p).map ((forgetSupport j p).app F)
    ∃ (V' : Y.Etale) (x' : (Scheme.pointSmallEtale s).fiber.obj V') (g : V' ⟶ V)
      (b : FibPt p s → ToType (F.obj.obj (op V'))),
      (Scheme.pointSmallEtale s).fiber.map g x' = x ∧
      (∀ t, germ F x' (b t) =
        traceComponent p s F t (germ H x (α.hom.app (op V) a))) ∧
      ∀ t, t.val default ∉ Set.range j → b t = 0 := by
  classical
  let pt := Scheme.pointSmallEtale s
  let α := (smallEtalePushforward p).map ((forgetSupport j p).app F)
  let a' := α.hom.app (op V) a
  obtain ⟨V', x', g, b, hg, hb⟩ := exists_component_sections p s F V x a'
  let b' (t : FibPt p s) := if t.val default ∈ Set.range j then b t else 0
  refine ⟨V', x', g, b', hg, ?_, ?_⟩
  · intro t
    by_cases ht : t.val default ∈ Set.range j
    · simpa only [b', if_pos ht] using hb t
    · have hn := CurveTrace.finiteStalkMap_naturality p s ((forgetSupport j p).app F) t
      have h : pt.sheafFiber.map α ≫ traceComponent p s F t =
          supportedStalkComponent j p s F t := by
        rw [traceComponent, ← Category.assoc, hn, Category.assoc]
        rfl
      have hzero := ConcreteCategory.congr_hom
        (h.trans (supportedStalkComponent_offOpen j p s F t ht)) (germ Hs x a)
      have hnat := pt.toPresheafFiber_naturality_apply α.hom V x a
      have heq : traceComponent p s F t (germ H x a') = 0 :=
        (congrArg (fun z ↦ traceComponent p s F t z) hnat.symm).trans hzero
      rw [show b' t = 0 from if_neg ht, heq]
      exact ((Scheme.pointSmallEtale s).toPresheafFiber V' x' F.obj).hom.map_zero
  · intro t ht
    exact if_neg ht

end WeilConjectures.Etale.TraceFlat
end

end
