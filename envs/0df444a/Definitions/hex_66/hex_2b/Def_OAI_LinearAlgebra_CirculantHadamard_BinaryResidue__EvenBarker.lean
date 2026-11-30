-- Prove2me | Definitions.hex_66.hex_2b.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryResidue__EvenBarker
-- name    : OAI_LinearAlgebra_CirculantHadamard_BinaryResidue__EvenBarker
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T14:42:09.690086+00:00
-- url     : https://prove2.me/theorems/662bd403-10d5-4690-a54a-c437030afae5
-- title:
--   First-order coefficients of the binary ratios
-- statement:
--   These notions belong to a formal proof that a real circulant Hadamard matrix of positive order $n$ exists only for $n=1$ and $n=4$. Such a matrix has entries $\pm1$, satisfies $HH^{\mathsf T}=nI$, and has the form $H_{ij}=h(j-i)$ with indices in $\mathbb Z/n$. Its first row becomes an element $f$ of the integer group ring $\mathbb Z[\mathbb Z/n]$ with $f f^{*}=n$, where $f^{*}$ reverses the indices. Two-adic descent reduces every order $n>1$ to $n=4u^2$ with $u$ odd; for $u>1$, evaluation at characters with values in cyclotomic rings and a local argument at a prime above $2$ give a contradiction.
--
--   Let $O$ be a commutative ring with units $c$ and elements $b,J,U$ and $i$.
--
--   1. **Coefficient along $2$.** $L_r=-b\,c^{-1}$; when $c=a+b$ and $d=a-b$ it satisfies
--   $$
--   \frac dc=1+2L_r .
--   $$
--   2. **Coefficient along $1+i$.** $L_w=i\,b\,c^{-1}-J\,c^{-1}-(1-i)\,U\,c^{-1}$; when $g=a+ib-\bigl((1+i)J+2U\bigr)$ and $i^2=-1$ it gives $g/c=1+(1+i)L_w$.
--
--   These are the first-order residues of $d/c$ and $g/c$ used in characteristic two.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/BinaryResidue.lean

-- Generated from openai/math@1581d4c lean/OAI/LinearAlgebra/CirculantHadamard/BinaryResidue.lean by skeleton subtraction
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

namespace OAI

universe uO uk uIota

namespace CirculantHadamard

open scoped BigOperators

variable {O : Type uO} [CommRing O]

/-- The coefficient of the ratio `d / c` along `2`. Division by `c` means
multiplication by the inverse of the supplied unit. -/
def binaryLr (c : Oˣ) (b : O) : O :=
  -b * (↑(c⁻¹) : O)

/-- The coefficient of the ratio `g / c` along `1 + i`. -/
def binaryLw (c : Oˣ) (i b J U : O) : O :=
  i * b * (↑(c⁻¹) : O) - J * (↑(c⁻¹) : O) -
    (1 - i) * U * (↑(c⁻¹) : O)

section Domain

variable [IsDomain O]

end Domain

section Residue

variable {k : Type uk} [Field k] [charTwo : CharP k 2]

variable [IsDomain O]

end Residue

end CirculantHadamard

end OAI


