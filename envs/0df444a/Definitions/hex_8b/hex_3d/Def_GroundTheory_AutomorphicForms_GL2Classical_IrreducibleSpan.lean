-- Prove2me | Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
-- name    : GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:51:54.827776+00:00
-- url     : https://prove2.me/theorems/8b3de965-3065-5571-90fd-d357740b6594
-- title:
--   Irreducible Span
-- statement:
--   Definitions and structural lemmas for Irreducible Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
def IsGKFStable (W : Submodule ℂ (cuspForms ℚ 2)) : Prop :=
  (∀ X, ∀ v ∈ W, (gkModuleCusp ℚ 2).ρ X v ∈ W) ∧ (∀ x, ∀ v ∈ W, (gkModuleCusp ℚ 2).σ x v ∈ W) ∧
    ∀ g, ∀ v ∈ W, finRepCusp ℚ 2 g v ∈ W
def gkfSpan (φ : cuspForms ℚ 2) : Submodule ℂ (cuspForms ℚ 2) :=
  sInf {W | IsGKFStable W ∧ φ ∈ W}
def IsRot (x : archCompact ℚ 2) : Prop :=
  ∃ (w : ℂ) (hw : w ≠ 0), ‖w‖ = 1 ∧ kMat x = kGL w hw
def IsRefl (x : archCompact ℚ 2) : Prop :=
  ∃ (w : ℂ) (hw : w ≠ 0), ‖w‖ = 1 ∧ kMat x = toReal epsilon * kGL w hw
abbrev Rop : Module.End ℂ (cuspForms ℚ 2) := cuspOp raiseMat
abbrev Lop : Module.End ℂ (cuspForms ℚ 2) := cuspOp lowerMat
abbrev Jop : Module.End ℂ (cuspForms ℚ 2) := cuspOp rotMat
abbrev Zop : Module.End ℂ (cuspForms ℚ 2) := cuspOp 1
abbrev σc (x : archCompact ℚ 2) : Module.End ℂ (cuspForms ℚ 2) := archCompactRepCusp ℚ 2 x
section Span
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
def reflSpan : Submodule ℂ (cuspForms ℚ 2) :=
  Submodule.span ℂ {v | ∃ x, IsRefl x ∧ ∃ t ∈ translateSpanCusp f, v = σc x t}
def weightPiece : ℕ ⊕ ℕ → Submodule ℂ (cuspForms ℚ 2)
  | Sum.inl j => (translateSpanCusp f).map (Rop ^ j)
  | Sum.inr j => (reflSpan f).map (Lop ^ j)
def weightSpan : Submodule ℂ (cuspForms ℚ 2) := ⨆ i, weightPiece f i
variable (k) in

def weightEig : ℕ ⊕ ℕ → ℂ
  | Sum.inl j => I * k + 2 * I * j
  | Sum.inr j => -(I * k + 2 * I * j)
end Span
section Stable
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
end Stable
section Extract
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
end Extract
end GL2Classical
end
end GroundTheory.Automorphic


