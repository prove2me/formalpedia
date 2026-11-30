-- Prove2me | Definitions.hex_cd.hex_c5.Def_OAI_RepresentationTheory_FoulkesHowe_PolynomialShift
-- name    : OAI_RepresentationTheory_FoulkesHowe_PolynomialShift
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T16:03:23.784099+00:00
-- url     : https://prove2.me/theorems/cdc5f0e5-26d9-40c4-aba3-2a85be119a1e
-- title:
--   Polarization derivation moving degree from one block of variables to another
-- statement:
--   Let $K$ be a commutative ring, $B$ a set of block labels and $I$ an index set, and consider the polynomial ring $K[X_{(c,i)} : c\in B,\ i\in I]$ whose variables are indexed by pairs of a block and an index. For blocks $\mathrm{src},\mathrm{dst}\in B$ the module defines:
--
--   1. **Transfer derivation.** The unique $K$-derivation $D_{\mathrm{src}\to\mathrm{dst}}$ of this polynomial ring with
--   $$
--   D_{\mathrm{src}\to\mathrm{dst}}\bigl(X_{(c,i)}\bigr)=\begin{cases}X_{(\mathrm{dst},i)}&\text{if } c=\mathrm{src},\\ 0&\text{otherwise,}\end{cases}
--   $$
--   that is, $D_{\mathrm{src}\to\mathrm{dst}}=\sum_{i\in I}X_{(\mathrm{dst},i)}\,\partial/\partial X_{(\mathrm{src},i)}$, where on each polynomial only finitely many terms are nonzero. It replaces one variable of block $\mathrm{src}$ by the corresponding variable of block $\mathrm{dst}$ in all possible ways, so for $\mathrm{src}\ne\mathrm{dst}$ it lowers the degree in $\mathrm{src}$ by one and raises the degree in $\mathrm{dst}$ by one; variables of all other blocks are spectators. A lemma records the displayed values on variables.
--   2. **Shift operator.** The same map regarded as a $K$-linear endomorphism of the polynomial ring.
--
--   These are polarization operators. For $\mathrm{src}=\mathrm{dst}=u$ the derivation is the Euler operator $\sum_iX_{(u,i)}\,\partial/\partial X_{(u,i)}$ counting the degree in block $u$. The operators $D_{\mathrm{src}\to\mathrm{dst}}$, $D_{\mathrm{dst}\to\mathrm{src}}$ and the difference of the two Euler operators satisfy the commutation relations of an $\mathfrak{sl}_2$-triple, which is used to show that, for $\mathrm{src}\ne\mathrm{dst}$, the shift kills no nonzero polynomial that is block-homogeneous in both blocks with strictly larger degree in $\mathrm{src}$ than in $\mathrm{dst}$.
--
--   **Formalization Note** The derivation is built with `MvPolynomial.mkDerivation` from its values on the variables, using classical decidability of equality of blocks; `shift src dst` is its underlying linear map.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/FoulkesHowe/PolynomialShift.lean

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/PolynomialShift.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the FoulkesHowe mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_54.hex_e1.Def_FoulkesHowe
import Definitions.hex_b5.hex_6f.Def_OAI_RepresentationTheory_FoulkesHowe_Model
import Definitions.hex_a4.hex_38.Def_OAI_RepresentationTheory_FoulkesHowe_DegreeOne
import Definitions.hex_ee.hex_a2.Def_OAI_RepresentationTheory_FoulkesHowe_Functoriality
import Definitions.hex_01.hex_76.Def_OAI_RepresentationTheory_FoulkesHowe_LinearCase
import Definitions.hex_05.hex_48.Def_OAI_RepresentationTheory_FoulkesHowe_PermanentPairing
import Definitions.hex_d3.hex_9a.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricLift
import Definitions.hex_51.hex_30.Def_OAI_RepresentationTheory_FoulkesHowe_AlgebraEvaluation
import Definitions.hex_20.hex_be.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricDual
import Definitions.hex_42.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_TensorPresentation
import Definitions.hex_04.hex_d9.Def_OAI_RepresentationTheory_FoulkesHowe_FiniteDimension
import Definitions.hex_66.hex_4a.Def_OAI_RepresentationTheory_FoulkesHowe_MonomialMultilinear
import Definitions.hex_4c.hex_0e.Def_OAI_RepresentationTheory_FoulkesHowe_Spanning
import Definitions.hex_f9.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Actions
import Definitions.hex_e5.hex_3e.Def_OAI_RepresentationTheory_FoulkesHowe_Naturality
import Definitions.hex_9a.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_DualEmbedding
import Definitions.hex_21.hex_9c.Def_OAI_RepresentationTheory_FoulkesHowe_PairingConstruction
import Definitions.hex_53.hex_67.Def_OAI_RepresentationTheory_FoulkesHowe_FoulkesMultilinear
import Definitions.hex_a7.hex_a8.Def_OAI_RepresentationTheory_FoulkesHowe_CanonicalMap
import Definitions.hex_21.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Multiplication
import Definitions.hex_b0.hex_26.Def_OAI_RepresentationTheory_FoulkesHowe_VanishingInduction
import Definitions.hex_b5.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_DiagonalCoefficient
import Definitions.hex_cc.hex_74.Def_OAI_RepresentationTheory_FoulkesHowe_FirstLabels
import Definitions.hex_a4.hex_82.Def_OAI_RepresentationTheory_FoulkesHowe_FlattenedForm
import Definitions.hex_e2.hex_d4.Def_OAI_RepresentationTheory_FoulkesHowe_MultilinearPolynomial
import Definitions.hex_d0.hex_5a.Def_OAI_RepresentationTheory_FoulkesHowe_BlockWeight
import Definitions.hex_c9.hex_f1.Def_OAI_RepresentationTheory_FoulkesHowe_FirstPolynomial

namespace OAI

noncomputable section

open scoped BigOperators

namespace Problem346
namespace PolynomialShift

variable {K B I : Type*} [CommRing K]

attribute [local instance] Classical.propDecidable

/-- Transfer one unit of polynomial degree from `src` to `dst`. Other blocks
are spectator variables. -/
def derivation (src dst : B) :
    Derivation K (MvPolynomial (B × I) K) (MvPolynomial (B × I) K) := by
  classical
  exact MvPolynomial.mkDerivation K
    (fun v => if v.1 = src then MvPolynomial.X (dst, v.2) else 0)

@[simp]
theorem derivation_X (src dst block : B) (i : I) :
    derivation (K := K) src dst (MvPolynomial.X (block, i)) =
      if block = src then MvPolynomial.X (dst, i) else 0 := by
  classical
  simp [derivation]

/-- The directional shift as a linear endomorphism. -/
def shift (src dst : B) : Module.End K (MvPolynomial (B × I) K) :=
  (derivation src dst).toLinearMap

@[simp]
theorem shift_apply (src dst : B) (p : MvPolynomial (B × I) K) :
    shift src dst p = derivation src dst p := rfl

end PolynomialShift
end Problem346

end

end OAI


