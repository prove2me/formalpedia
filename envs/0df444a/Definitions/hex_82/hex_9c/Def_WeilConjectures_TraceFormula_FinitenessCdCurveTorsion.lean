-- Prove2me | Definitions.hex_82.hex_9c.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsion
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveTorsion
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:39.821157+00:00
-- url     : https://prove2.me/theorems/829c209d-8a88-5f28-b9fb-09eeeceb8f5c
-- title:
--   Kernels and cokernels of finite locally constant sheaves
-- statement:
--   If the pullbacks along $h$ of $F$ and $G$ are finite locally constant, so are those of the kernel and of the cokernel of any $F\to G$ (`lcc_pullback_kernel`, `lcc_pullback_cokernel`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Definitions.hex_50.hex_26.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Kernels and cokernels of finite locally constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Lcc

variable {X Y : Scheme.{0}} (h : Y ⟶ X)

lemma lcc_pullback_kernel {F G : SmallEtaleAbelianSheaf X} (f : F ⟶ G)
    (hF : IsFiniteLocallyConstant ((smallEtalePullback h).obj F))
    (hG : IsFiniteLocallyConstant ((smallEtalePullback h).obj G)) :
    IsFiniteLocallyConstant ((smallEtalePullback h).obj (kernel f)) :=
  (isFiniteLocallyConstant_iso (PreservesKernel.iso (smallEtalePullback h) f)).mpr
    (isFiniteLocallyConstant_kernel _ hF hG)

lemma lcc_pullback_cokernel {F G : SmallEtaleAbelianSheaf X} (f : F ⟶ G)
    (hF : IsFiniteLocallyConstant ((smallEtalePullback h).obj F))
    (hG : IsFiniteLocallyConstant ((smallEtalePullback h).obj G)) :
    IsFiniteLocallyConstant ((smallEtalePullback h).obj (cokernel f)) := by
  have : (smallEtalePullback h).IsLeftAdjoint :=
    (smallEtalePullbackPushforwardAdjunction h).isLeftAdjoint
  exact (isFiniteLocallyConstant_iso (PreservesCokernel.iso (smallEtalePullback h) f)).mpr
    (isFiniteLocallyConstant_cokernel _ hF hG)

end Lcc

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

end WeilConjectures.TraceFormula.Finiteness


