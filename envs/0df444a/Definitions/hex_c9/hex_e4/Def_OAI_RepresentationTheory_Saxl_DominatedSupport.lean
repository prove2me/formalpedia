-- Prove2me | Definitions.hex_c9.hex_e4.Def_OAI_RepresentationTheory_Saxl_DominatedSupport
-- name    : OAI_RepresentationTheory_Saxl_DominatedSupport
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T23:52:02.628753+00:00
-- url     : https://prove2.me/theorems/c9e43967-5dfb-47da-9ce0-5cffb2804c23
-- title:
--   Column truncation, self-conjugacy of the staircase and cancelling a sign twist
-- statement:
--   This file collects three small constructions used when comparing a Young diagram with its conjugate. A Young diagram $\mu$ is a finite set of cells $(i,j)\in\mathbb{N}^2$ (row $i$, column $j$) closed under moving up or left, and $\mu^{\mathsf T}=\{(j,i):(i,j)\in\mu\}$ is its conjugate (transpose).
--
--   1. **Column truncation.** For $k\in\mathbb{N}$,
--   $$\operatorname{col}_{<k}(\mu)=\bigl((\mu^{\mathsf T})_{<k}\bigr)^{\mathsf T}=\{(i,j)\in\mu : j<k\},$$
--   the diagram formed by the first $k$ columns of $\mu$, obtained by truncating the conjugate to its first $k$ rows and conjugating back.
--   2. **The staircase is self-conjugate.** For every $m\in\mathbb{N}$ the staircase $\delta_m=\{(i,j):i+j<m\}$ satisfies $\delta_m^{\mathsf T}=\delta_m$.
--   3. **Cancelling a sign twist.** For representations $\rho,\sigma$ of the symmetric group $S_n$ on complex vector spaces, write $\operatorname{sgn}\otimes\rho$ for the representation $g\mapsto\operatorname{sgn}(g)\rho(g)$ on the same space. Every intertwiner $f:\operatorname{sgn}\otimes\rho\to\sigma$ is, as the same linear map, an intertwiner $\rho\to\operatorname{sgn}\otimes\sigma$: from $f(\operatorname{sgn}(g)\rho(g)x)=\sigma(g)f(x)$ and $\operatorname{sgn}(g)^2=1$ one gets
--   $$f(\rho(g)x)=\operatorname{sgn}(g)\,\sigma(g)f(x)\qquad(g\in S_n).$$
--
--   Column truncation is used in the proof that conjugation reverses the dominance order, and together with the self-conjugacy of $\delta_m$ this turns "$\mu$ is dominated by $\delta_m$" into "$\mu^{\mathsf T}$ dominates $\delta_m$". The sign-cancelling map converts an intertwiner out of the sign-twisted staircase cyclic module into one out of the cyclic module itself. These steps are used to show that every Specht module whose shape is dominated by the staircase occurs in the cyclic staircase module.
--
--   **Formalization Note** The items are `colTruncate μ k`, the simp lemma `staircase_transpose` and `signCancelMap`; the conjugate is Mathlib's `YoungDiagram.transpose`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/DominatedSupport.lean

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/Saxl/DominatedSupport.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the Saxl mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit
import Definitions.hex_29.hex_e6.Def_OAI_RepresentationTheory_Saxl_BandGlue
import Definitions.hex_ac.hex_11.Def_OAI_RepresentationTheory_Saxl_SignEquivalence
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_f7.hex_61.Def_OAI_RepresentationTheory_Saxl_StripExtension
import Definitions.hex_4d.hex_95.Def_OAI_RepresentationTheory_Saxl_SizedStrips
import Definitions.hex_b2.hex_f0.Def_OAI_RepresentationTheory_Saxl_HorizontalRemoval
import Definitions.hex_46.hex_b3.Def_OAI_RepresentationTheory_Saxl_YoungRule
import Definitions.hex_7f.hex_2e.Def_OAI_RepresentationTheory_Saxl_CyclicTensor
import Definitions.hex_9a.hex_fe.Def_OAI_RepresentationTheory_Saxl_RepeatedProjection
import Definitions.hex_9f.hex_05.Def_OAI_RepresentationTheory_Saxl_StaircaseSign
import Definitions.hex_f1.hex_aa.Def_OAI_RepresentationTheory_Saxl_DominatedQuotient

namespace OAI

noncomputable section

open scoped TensorProduct

universe uX uY

namespace Saxl

def colTruncate (μ : YoungDiagram) (k : ℕ) := (rowTruncate μ.transpose k).transpose

/- Ordinary conjugation reverses dominance, including empty diagrams. -/
open scoped MonoidAlgebra

end Saxl

namespace Saxl

@[simp] lemma staircase_transpose (m : ℕ) : (staircase m).transpose = staircase m := by
  apply YoungDiagram.ext
  apply Finset.ext
  intro x
  rcases x with ⟨i,j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_staircase]
  omega

def signCancelMap {n : ℕ} {X : Type uX} {Y : Type uY} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ (Equiv.Perm (Fin n)) X} {σ : Representation ℂ (Equiv.Perm (Fin n)) Y}
    (f : Representation.IntertwiningMap (signTwist ρ) σ) :
    Representation.IntertwiningMap ρ (signTwist σ) where
  toLinearMap := f.toLinearMap
  isIntertwining' g := by
    ext x
    change f (ρ g x) = signC g • σ g (f x)
    have hh := LinearMap.congr_fun (f.isIntertwining' g) x
    change f (signC g • ρ g x) = σ g (f x) at hh
    have he := congrArg (fun y => signC g • y) hh
    rw [map_smul, smul_smul, signC_mul_self, one_smul] at he
    exact he

end Saxl

end

end OAI


