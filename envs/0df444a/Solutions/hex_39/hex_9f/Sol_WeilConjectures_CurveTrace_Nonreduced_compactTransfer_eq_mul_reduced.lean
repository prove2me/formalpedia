-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.compactTransfer_eq_mul_reduced
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:29:26.608231+00:00
-- url     : https://prove2.me/submissions/5d0d4057-185d-403e-ab79-f7d360050bb3

import Mathlib
import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Theorems.hex_3c.hex_0f.Thm_WeilConjectures_CurveTrace_Nonreduced_reducedTransferCoeff_HFinite
import Theorems.hex_bb.hex_21.Thm_WeilConjectures_CurveTrace_Nonreduced_supportedTrace_eq_mul_reduced

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.compactTransfer_eq_mul_reduced`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK (compactH)
open WeilConjectures.CurveTrace (genericMultiplicity)

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem q4_H_map_nsmul {X : Scheme.{0}} {A B : SmallEtaleAbelianSheaf X} (φ : A ⟶ B) (d i : ℕ)
    (x : A.H i) : Sheaf.H.map (d • φ) i x = d • Sheaf.H.map φ i x := by
  induction d with
  | zero => rw [zero_smul, zero_smul, Sheaf.H.map_apply, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  | succ d ih => rw [succ_nsmul, Sheaf.H.map_add_apply, ih, succ_nsmul]

set_option backward.isDefEq.respectTransparency.types false in

/-- The transfer of a non-reduced curve is its generic multiplicity times the transfer of its reduction -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [IrreducibleSpace X] (d : ℕ) (hd : ∀ i, genericMultiplicity X i = d)
    [SmoothOfRelativeDimension 1 (reducedOpenMap j ≫ reductionInclusion Q ≫ p ≫ pY)]
    [Flat (reducedOpenMap j ≫ reductionInclusion Q ≫ p)]
    [LocallyOfFinitePresentation (reducedOpenMap j ≫ reductionInclusion Q ≫ p)]
    (n : ℕ) (hn : (n : k) ≠ 0)
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    compactTransfer j p ((shriek jY).obj (mu Y n)) z =
      d • compactTransfer (reducedOpenMap j) (reductionInclusion Q ≫ p) ((shriek jY).obj (mu Y n))
        ((compactH (reducedOpenMap j) 2).map (reducedModelCoeff j p ((shriek jY).obj (mu Y n)))
          (reductionRestrictionCoeff j _ z)) := by
  have hs := supportedTrace_eq_mul_reduced u jY pY j p h d hd n hn
  have hh := reducedTransferCoeff_HFinite j p ((shriek jY).obj (mu Y n)) z
  unfold compactTransfer
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [hh, hs, q4_H_map_nsmul, Sheaf.H.map_comp_apply]

end WeilConjectures.CurveTrace.Nonreduced
end

end
