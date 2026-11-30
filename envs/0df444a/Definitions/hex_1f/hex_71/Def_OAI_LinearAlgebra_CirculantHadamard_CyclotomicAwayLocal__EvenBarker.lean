-- Prove2me | Definitions.hex_1f.hex_71.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAwayLocal__EvenBarker
-- name    : OAI_LinearAlgebra_CirculantHadamard_CyclotomicAwayLocal__EvenBarker
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T14:51:30.074587+00:00
-- url     : https://prove2.me/theorems/1f71820d-89f6-4f5b-bd20-8f3cac3a2822
-- title:
--   Localizing the away coefficient ring at a contracted prime
-- statement:
--   These notions belong to a formal proof that a real circulant Hadamard matrix of positive order $n$ exists only for $n=1$ and $n=4$. Such a matrix has entries $\pm1$, satisfies $HH^{\mathsf T}=nI$, and has the form $H_{ij}=h(j-i)$ with indices in $\mathbb Z/n$. Its first row becomes an element $f$ of the integer group ring $\mathbb Z[\mathbb Z/n]$ with $f f^{*}=n$, where $f^{*}$ reverses the indices. Two-adic descent reduces every order $n>1$ to $n=4u^2$ with $u$ odd; for $u>1$, evaluation at characters with values in cyclotomic rings and a local argument at a prime above $2$ give a contradiction.
--
--   Fix $u$, a prime $p\mid u$, and a prime ideal $\mathfrak m$ of $B_u=\mathbb Z[i,\rho_q:q\mid u]$.
--
--   1. **Away prime.** The contraction $\mathfrak m\cap B_{u,\hat p}$ of $\mathfrak m$ to the away ring $B_{u,\hat p}$, which omits $\rho_p$.
--   2. **Away localization.** The localization
--   $$
--   \bigl(B_{u,\hat p}\bigr)_{\mathfrak m\cap B_{u,\hat p}},
--   $$
--   an algebra over $B_{u,\hat p}$ that has characteristic zero and is Noetherian, since $B_{u,\hat p}$ is a finitely generated $\mathbb Z$-module. When $\mathfrak m$ is maximal, integrality makes the contraction maximal, and the single-generator description identifies this ring with an unramified cyclotomic localization.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/CyclotomicAwayLocal.lean

-- Generated from openai/math@1581d4c lean/OAI/LinearAlgebra/CirculantHadamard/CyclotomicAwayLocal.lean by skeleton subtraction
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

namespace OAI

universe uR uS

/-!
# The actual away coefficient localization

The prime ideal is the contraction of a maximal ideal of the actual global
root ring. Its maximality follows from integrality of the coefficient
inclusion, and the single-generator theorem identifies its localization
with the unramified cyclotomic construction.
-/

noncomputable section

namespace CirculantHadamard.CyclotomicAwayLocal

open CyclotomicRings IsLocalRing

/-- The actual prime ideal on the coefficient ring with one direction omitted. -/
abbrev awayPrime (u p : ℕ) (m : Ideal (B u)) : Ideal (awayRing u p) :=
  m.comap (awayInclusion u p).toRingHom

/-- The coefficient localization used in the prime-direction comparison. -/
abbrev AwayLocal (u p : ℕ) (m : Ideal (B u)) [m.IsPrime] :=
  Localization.AtPrime (awayPrime u p m)

instance awayLocal_algebra (u p : ℕ) (m : Ideal (B u)) [m.IsPrime] :
    Algebra (awayRing u p) (AwayLocal u p m) :=
  OreLocalization.instAlgebra (R := awayRing u p) (R₀ := awayRing u p)
    (S := (awayPrime u p m).primeCompl)

instance awayLocal_charZero (u p : ℕ) (m : Ideal (B u)) [m.IsPrime] :
    CharZero (AwayLocal u p m) :=
  charZero_of_injective_algebraMap
    (IsLocalization.injective (AwayLocal u p m)
      (awayPrime u p m).primeCompl_le_nonZeroDivisors)

instance awayLocal_noetherian (u p : ℕ) (m : Ideal (B u)) [m.IsPrime] :
    IsNoetherianRing (AwayLocal u p m) :=
  IsLocalization.isNoetherianRing (awayPrime u p m).primeCompl (AwayLocal u p m)
    (IsNoetherianRing.of_finite ℤ (awayRing u p))

end CirculantHadamard.CyclotomicAwayLocal

end

end OAI


