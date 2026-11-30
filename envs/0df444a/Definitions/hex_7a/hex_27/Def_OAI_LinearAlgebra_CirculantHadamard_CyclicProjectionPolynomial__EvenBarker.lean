-- Prove2me | Definitions.hex_7a.hex_27.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjectionPolynomial__EvenBarker
-- name    : OAI_LinearAlgebra_CirculantHadamard_CyclicProjectionPolynomial__EvenBarker
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T14:58:06.63858+00:00
-- url     : https://prove2.me/theorems/7a27b255-1a36-49d0-a5aa-4c4d6042d6ae
-- title:
--   Cyclic projection as an algebra homomorphism
-- statement:
--   These notions belong to a formal proof that a real circulant Hadamard matrix of positive order $n$ exists only for $n=1$ and $n=4$. Such a matrix has entries $\pm1$, satisfies $HH^{\mathsf T}=nI$, and has the form $H_{ij}=h(j-i)$ with indices in $\mathbb Z/n$. Its first row becomes an element $f$ of the integer group ring $\mathbb Z[\mathbb Z/n]$ with $f f^{*}=n$, where $f^{*}$ reverses the indices. Two-adic descent reduces every order $n>1$ to $n=4u^2$ with $u$ odd; for $u>1$, evaluation at characters with values in cyclotomic rings and a local argument at a prime above $2$ give a contradiction. Write $R[\mathbb Z/n]$ for the cyclic group ring (finitely supported coefficient functions on $\mathbb Z/n$ with convolution), $e_a$ for its basis element at $a$, and $f^{*}(a)=\overline{f(-a)}$ for its involution, which reverses indices and applies the coefficient star.
--
--   1. **Projection as algebra map.** For a commutative ring $R$ and $m\mid n$, the cyclic projection $R[\mathbb Z/n]\to R[\mathbb Z/m]$, which reduces indices modulo $m$, is an $R$-algebra homomorphism, since it fixes the scalars $r\,e_0$:
--   $$
--   \pi_{n\to m}(r\,e_0)=r\,e_0 .
--   $$
--   As a result it commutes with evaluating polynomials at the generator $e_1$, which is used to compare polynomial evaluation before and after projection.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/CyclicProjectionPolynomial.lean

-- Generated from openai/math@1581d4c lean/OAI/LinearAlgebra/CirculantHadamard/CyclicProjectionPolynomial.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the EvenBarker mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_96.hex_cd.Def_EvenBarker
import Definitions.hex_c8.hex_67.Def_OAI_LinearAlgebra_CirculantHadamard_Model
import Definitions.hex_bb.hex_0f.Def_OAI_LinearAlgebra_Barker_Model
import Definitions.hex_fe.hex_af.Def_OAI_LinearAlgebra_Barker_PeriodicModFour
import Definitions.hex_37.hex_40.Def_OAI_LinearAlgebra_CirculantHadamard_Basic__EvenBarker
import Definitions.hex_81.hex_f1.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses__EvenBarker
import Definitions.hex_74.hex_ab.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge__EvenBarker
import Definitions.hex_78.hex_22.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing__EvenBarker
import Definitions.hex_8e.hex_f0.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm__EvenBarker
import Definitions.hex_86.hex_12.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection__EvenBarker
import Definitions.hex_74.hex_4b.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR__EvenBarker
import Definitions.hex_05.hex_57.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal__EvenBarker
import Definitions.hex_85.hex_af.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation__EvenBarker
import Definitions.hex_47.hex_60.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial__EvenBarker
import Definitions.hex_69.hex_d5.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation__EvenBarker
import Definitions.hex_05.hex_a6.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation__EvenBarker
import Definitions.hex_87.hex_b4.Def_OAI_LinearAlgebra_CirculantHadamard_DyadicRemainder__EvenBarker
import Definitions.hex_78.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedEisenstein__EvenBarker
import Definitions.hex_19.hex_89.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedLocal__EvenBarker
import Definitions.hex_50.hex_04.Def_OAI_LinearAlgebra_CirculantHadamard_OrderHalving__EvenBarker
import Definitions.hex_08.hex_9e.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryBlocks__EvenBarker
import Definitions.hex_92.hex_0a.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryCoefficients__EvenBarker
import Definitions.hex_ed.hex_4b.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicRings__EvenBarker
import Definitions.hex_e2.hex_34.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeComponents__EvenBarker
import Definitions.hex_31.hex_c8.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeCharacterEvaluations__EvenBarker
import Definitions.hex_a0.hex_d7.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryEvaluation__EvenBarker
import Definitions.hex_9c.hex_af.Def_OAI_LinearAlgebra_CirculantHadamard_LocalizationMaps__EvenBarker
import Definitions.hex_b1.hex_f9.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalization__EvenBarker
import Definitions.hex_17.hex_db.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalRing__EvenBarker
import Definitions.hex_f5.hex_bc.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingProducts__EvenBarker
import Definitions.hex_e1.hex_4c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryProductTransport__EvenBarker
import Definitions.hex_3a.hex_01.Def_OAI_LinearAlgebra_CirculantHadamard_FirstOrderResidue__EvenBarker
import Definitions.hex_66.hex_2b.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryResidue__EvenBarker
import Definitions.hex_1f.hex_dd.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalFamily__EvenBarker
import Definitions.hex_b9.hex_f1.Def_OAI_LinearAlgebra_CirculantHadamard_ResidueOneAssociation__EvenBarker
import Definitions.hex_56.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicLocalBase__EvenBarker
import Definitions.hex_1f.hex_71.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAwayLocal__EvenBarker

namespace OAI

universe uR

/-! Polynomial evaluation commutes with the concrete cyclic quotient map. -/

noncomputable section

namespace CirculantHadamard

open CyclicRing

variable (R : Type uR) [CommRing R] {m n : ℕ}

/-- The cyclic quotient also preserves the coefficient algebra structure. -/
def cyclicProjectionAlgHom (h : m ∣ n) : Elem R n →ₐ[R] Elem R m :=
  { cyclicProjection R h with
    commutes' := fun r => cyclicProjection_scalar h r }

@[simp] theorem cyclicProjectionAlgHom_apply (h : m ∣ n) (F : Elem R n) :
    cyclicProjectionAlgHom R h F = cyclicProjection R h F := rfl

end CirculantHadamard

end

end OAI


