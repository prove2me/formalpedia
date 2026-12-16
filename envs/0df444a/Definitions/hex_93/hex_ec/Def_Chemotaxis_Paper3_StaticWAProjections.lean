-- Prove2me | Definitions.hex_93.hex_ec.Def_Chemotaxis_Paper3_StaticWAProjections
-- name    : Chemotaxis_Paper3_StaticWAProjections
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:06:05.15037+00:00
-- url     : https://prove2.me/theorems/93ece386-f123-5543-b104-0e30462663fb
-- title:
--   First cosine amplitude and complementary branch coordinates
-- statement:
--   On the order-two mean-zero real even Wiener space, let $e(x)=\cos(\pi x)$ and let $F$ be the subspace with vanishing first coefficient. The physical amplitude is $A(u)=2\operatorname{Re}\widehat u_1$. The first-line projection is $A(u)e$, and the complementary projection is $Q(u)=u-A(u)e$. The inclusion of $F$ and the map $a\mapsto ae$ give the assembly map, with coordinate extraction as its inverse.
--   $$
--   (z,a)\longmapsto z+ae,\qquad u\longmapsto \bigl(Q(u),A(u)\bigr),\qquad z\in F,\quad a\in\mathbb R.
--   $$
--   The auxiliary identities give $A(e)=1$, $A(z)=0$ for $z\in F$, and $Q(u)+A(u)e=u$. Extracting the coordinates of $z+ae$ returns $(z,a)$.
--
--   These mutually inverse continuous real-linear maps separate the physical first cosine amplitude from the remaining mean-zero modes.
-- source:
--   Chemotaxis/Paper3/StaticWAProjections.lean, lines 24-161, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fc.hex_1c.Def_Chemotaxis_Paper3_StaticWANeumann
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
/-- Physical first-cosine amplitude: twice the bilateral coefficient at `1`. -/
def amplitudeCLM : BranchSpace →L[ℝ] ℝ :=
  (2 : ℝ) • meanZeroCoeffCLM 2 1
@[simp]
theorem amplitudeCLM_apply (x : BranchSpace) :
    amplitudeCLM x = 2 * (x.1.1.toFun 1).re := by
  rfl
@[simp]
theorem amplitude_firstMode :
    amplitudeCLM (firstModeMeanZero 2) = 1 := by
  norm_num [amplitudeCLM_apply, firstModeMeanZero_coeff_one_re]
/-- The first-mode line component of a mean-zero profile. -/
def firstLineCLM : BranchSpace →L[ℝ] BranchSpace :=
  amplitudeCLM.smulRight (firstModeMeanZero 2)
/-- Remove the first cosine mode, still viewed in the ambient mean-zero space. -/
def removeFirstCLM : BranchSpace →L[ℝ] BranchSpace :=
  ContinuousLinearMap.id ℝ BranchSpace - firstLineCLM
@[simp]
theorem removeFirstCLM_apply (x : BranchSpace) :
    removeFirstCLM x = x - amplitudeCLM x • firstModeMeanZero 2 := by
  rfl
theorem removeFirst_mem_complement (x : BranchSpace) :
    removeFirstCLM x ∈ firstComplementSubmodule 2 := by
  rw [mem_firstComplementSubmodule_iff]
  change
    (x.1.1.toFun 1 -
      ((amplitudeCLM x : ℂ) * (firstModeMeanZero 2).1.1.toFun 1)).re = 0
  rw [Complex.sub_re, Complex.mul_re]
  have him : ((amplitudeCLM x : ℂ)).im = 0 := by simp
  have hphiIm : ((firstModeMeanZero 2).1.1.toFun 1).im = 0 :=
    MeanZeroEvenRealWA.coeff_im_eq_zero (firstModeMeanZero 2) 1
  rw [him, hphiIm, zero_mul, sub_zero]
  rw [amplitudeCLM_apply, firstModeMeanZero_coeff_one_re]
  norm_num
  ring
/-- Continuous projection from the ambient mean-zero space to the first-mode
complement. -/
def complementProjectionCLM : BranchSpace →L[ℝ] BranchComplement :=
  removeFirstCLM.codRestrict (firstComplementSubmodule 2) removeFirst_mem_complement
@[simp]
theorem complementProjectionCLM_coe (x : BranchSpace) :
    (complementProjectionCLM x : BranchSpace) = removeFirstCLM x :=
  rfl
@[simp]
theorem amplitude_complement (z : BranchComplement) :
    amplitudeCLM z.1 = 0 := by
  rw [amplitudeCLM_apply]
  have hz := (mem_firstComplementSubmodule_iff 2 z.1).mp z.2
  rw [hz]
  ring
theorem branch_decomposition (x : BranchSpace) :
    (complementProjectionCLM x : BranchSpace) +
        amplitudeCLM x • firstModeMeanZero 2 = x := by
  rw [complementProjectionCLM_coe, removeFirstCLM_apply]
  abel
/-- Inclusion of the complement in the ambient branch space. -/
def complementSubtypeCLM : BranchComplement →L[ℝ] BranchSpace :=
  (firstComplementSubmodule 2).subtypeL
/-- The map `a ↦ a • cos (π x)`. -/
def scalarFirstModeCLM : ℝ →L[ℝ] BranchSpace :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (firstModeMeanZero 2)
/-- Assemble complement and amplitude coordinates. -/
def assembleBranchCLM : BranchComplement × ℝ →L[ℝ] BranchSpace :=
  complementSubtypeCLM.comp
      (ContinuousLinearMap.fst ℝ BranchComplement ℝ) +
    scalarFirstModeCLM.comp
      (ContinuousLinearMap.snd ℝ BranchComplement ℝ)
@[simp]
theorem assembleBranchCLM_apply (p : BranchComplement × ℝ) :
    assembleBranchCLM p = p.1.1 + p.2 • firstModeMeanZero 2 := by
  rfl
/-- Split an ambient profile into complement and physical amplitude. -/
def splitBranchCLM : BranchSpace →L[ℝ] BranchComplement × ℝ :=
  complementProjectionCLM.prod amplitudeCLM
@[simp]
theorem splitBranchCLM_apply (x : BranchSpace) :
    splitBranchCLM x = (complementProjectionCLM x, amplitudeCLM x) :=
  rfl
@[simp]
theorem amplitude_assemble (p : BranchComplement × ℝ) :
    amplitudeCLM (assembleBranchCLM p) = p.2 := by
  rw [assembleBranchCLM_apply, map_add, map_smul,
    amplitude_complement, amplitude_firstMode, smul_eq_mul]
  ring
@[simp]
theorem projection_assemble (p : BranchComplement × ℝ) :
    complementProjectionCLM (assembleBranchCLM p) = p.1 := by
  apply Subtype.ext
  rw [complementProjectionCLM_coe, removeFirstCLM_apply,
    amplitude_assemble, assembleBranchCLM_apply]
  abel
theorem split_assemble_leftInverse :
    Function.LeftInverse splitBranchCLM assembleBranchCLM := by
  intro p
  apply Prod.ext
  · exact projection_assemble p
  · exact amplitude_assemble p
theorem assemble_split_rightInverse :
    Function.RightInverse splitBranchCLM assembleBranchCLM := by
  intro x
  rw [splitBranchCLM_apply, assembleBranchCLM_apply]
  exact branch_decomposition x
/-- Explicit amplitude/complement coordinates on the branch space. -/
def branchCoordinates :
    (BranchComplement × ℝ) ≃L[ℝ] BranchSpace :=
  ContinuousLinearEquiv.equivOfInverse assembleBranchCLM splitBranchCLM
    split_assemble_leftInverse assemble_split_rightInverse
@[simp]
theorem branchCoordinates_apply (p : BranchComplement × ℝ) :
    branchCoordinates p = p.1.1 + p.2 • firstModeMeanZero 2 :=
  rfl
end Chemotaxis.M3Counterexample
end
end


