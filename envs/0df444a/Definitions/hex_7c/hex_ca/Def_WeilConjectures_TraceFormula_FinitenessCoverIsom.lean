-- Prove2me | Definitions.hex_7c.hex_ca.Def_WeilConjectures_TraceFormula_FinitenessCoverIsom
-- name    : WeilConjectures_TraceFormula_FinitenessCoverIsom
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:45.990923+00:00
-- url     : https://prove2.me/theorems/7ccaa793-ddfa-5a3b-ae91-1dc81ec0c099
-- title:
--   The locus where a sheaf is trivialized with a given group
-- statement:
--   - `exists_small_model`: a finite group in `Ab` one universe up is isomorphic to the lift of a group in the lower universe.
--   - `pullbackIso_of_frame`: a frame over $P$ identifies $L|_P$ with the constant sheaf.
--   - `Xg L M₀`: the set of points around which $L$ has a frame with values in $M_0$; it is open (`isOpen_Xg`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_fa.hex_fc.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivialization
import Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr
import Definitions.hex_24.hex_69.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr2
import Definitions.hex_7c.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr3
import Definitions.hex_a8.hex_0e.Def_WeilConjectures_TraceFormula_FinitenessCoverConv
import Definitions.hex_5f.hex_06.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue
import Definitions.hex_73.hex_22.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2
import Definitions.hex_f0.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCoverMono
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The locus where a sheaf is trivialized with a given group -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

lemma exists_small_model (M : Ab.{u + 1}) [Finite (ToType M)] :
    ∃ (M₀ : Type u) (_ : AddCommGroup M₀) (_ : Finite M₀), Nonempty (M ≅ abOf M₀) := by
  have : Small.{u} (ToType M) := Countable.toSmall _
  exact ⟨Shrink.{u} (ToType M), inferInstance, inferInstance,
    ⟨((Shrink.addEquiv (α := ToType M)).symm.trans AddEquiv.ulift.symm).toAddCommGrpIso⟩⟩

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

/-- The isomorphism of the pullback of `L` to `P` with the constant sheaf `M`, given by a frame. -/
def pullbackIso_of_frame {M₀ : Type u} [AddCommGroup M₀] {M : Ab.{u + 1}} (eM : M ≅ abOf M₀)
    {P : X.Etale} (f : M₀ →+ Γs L P) (hf : IsFrame f) :
    (smallEtalePullback P.hom).obj L ≅ cst P.left M :=
  ((restrIsoPullback P.hom).app L).symm ≪≫ (isoLC_of_isFrame f hf).symm ≪≫
    (constIsoLC _).symm ≪≫ (constantSheaf _ _).mapIso eM.symm

variable (L) in

/-- The points of `X` around which `L` has a frame with values in `M₀`. -/
def Xg (M₀ : Type u) [AddCommGroup M₀] : Set X :=
  {x | ∃ (W : X.Etale) (f : M₀ →+ Γs L W), IsFrame f ∧ x ∈ Set.range W.hom}

lemma isOpen_Xg (M₀ : Type u) [AddCommGroup M₀] : IsOpen (Xg L M₀) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨W, f, hf, hx⟩
  have : AlgebraicGeometry.Etale W.hom := W.prop
  exact ⟨Set.range W.hom, fun y hy ↦ ⟨W, f, hf, hy⟩, W.hom.isOpenMap.isOpen_range, hx⟩

end WeilConjectures.TraceFormula.Finiteness


