-- Prove2me | Definitions.hex_7b.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_CoefficientEvaluation
-- name    : OAI_LinearAlgebra_CirculantHadamard_CoefficientEvaluation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T09:04:09.097587+00:00
-- url     : https://prove2.me/theorems/7b0846cf-93a3-473f-8538-0b4c1f8102c8
-- title:
--   Changing coefficients in a cyclic group ring
-- statement:
--   These notions belong to a formal proof that a real circulant Hadamard matrix of positive order $n$ exists only for $n=1$ and $n=4$. Such a matrix has entries $\pm1$, satisfies $HH^{\mathsf T}=nI$, and has the form $H_{ij}=h(j-i)$ with indices in $\mathbb Z/n$. Its first row becomes an element $f$ of the integer group ring $\mathbb Z[\mathbb Z/n]$ with $f f^{*}=n$, where $f^{*}$ reverses the indices. Two-adic descent reduces every order $n>1$ to $n=4u^2$ with $u$ odd; for $u>1$, evaluation at characters with values in cyclotomic rings and a local argument at a prime above $2$ give a contradiction. Write $R[\mathbb Z/n]$ for the cyclic group ring (finitely supported coefficient functions on $\mathbb Z/n$ with convolution), $e_a$ for its basis element at $a$, and $f^{*}(a)=\overline{f(-a)}$ for its involution, which reverses indices and applies the coefficient star.
--
--   1. **Coefficient map.** For a ring homomorphism $\varphi:R\to S$, the ring homomorphism $R[\mathbb Z/n]\to S[\mathbb Z/n]$ that applies $\varphi$ to every coefficient and keeps the index:
--   $$
--   r\,e_a\longmapsto\varphi(r)\,e_a .
--   $$
--   It sends scalars to scalars, and it is natural for character evaluation: evaluating the image at $(\psi,\chi)$ equals evaluating the original at $(\psi\circ\varphi,\chi)$. It also commutes with augmentation, $\varepsilon(\varphi_*F)=\varphi(\varepsilon(F))$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/CoefficientEvaluation.lean

-- Generated from openai/math@1581d4c lean/OAI/LinearAlgebra/CirculantHadamard/CoefficientEvaluation.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the CirculantHadamard mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_ba.hex_8a.Def_CirculantHadamard
import Definitions.hex_05.hex_b1.Def_OAI_LinearAlgebra_CirculantHadamard_Basic
import Definitions.hex_2b.hex_35.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses
import Definitions.hex_d4.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge
import Definitions.hex_ef.hex_0d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing
import Definitions.hex_1d.hex_30.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm
import Definitions.hex_c9.hex_96.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection
import Definitions.hex_bd.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR
import Definitions.hex_9a.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal
import Definitions.hex_41.hex_e2.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation
import Definitions.hex_62.hex_51.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial
import Definitions.hex_8b.hex_3c.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation
import Definitions.hex_16.hex_50.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation
import Definitions.hex_50.hex_53.Def_OAI_LinearAlgebra_CirculantHadamard_DyadicRemainder
import Definitions.hex_b8.hex_11.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedEisenstein
import Definitions.hex_9c.hex_b3.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedLocal
import Definitions.hex_ea.hex_84.Def_OAI_LinearAlgebra_CirculantHadamard_OrderHalving
import Definitions.hex_7b.hex_37.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryBlocks
import Definitions.hex_ed.hex_7f.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryCoefficients
import Definitions.hex_01.hex_5e.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicRings
import Definitions.hex_79.hex_77.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeComponents
import Definitions.hex_e9.hex_ea.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeCharacterEvaluations
import Definitions.hex_4e.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryEvaluation
import Definitions.hex_a1.hex_f9.Def_OAI_LinearAlgebra_CirculantHadamard_LocalizationMaps
import Definitions.hex_7e.hex_a2.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalization
import Definitions.hex_0f.hex_b0.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalRing
import Definitions.hex_c4.hex_c9.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingProducts
import Definitions.hex_0a.hex_6a.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryProductTransport
import Definitions.hex_fc.hex_46.Def_OAI_LinearAlgebra_CirculantHadamard_FirstOrderResidue
import Definitions.hex_53.hex_b8.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryResidue
import Definitions.hex_4c.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalFamily
import Definitions.hex_38.hex_0b.Def_OAI_LinearAlgebra_CirculantHadamard_ResidueOneAssociation
import Definitions.hex_dc.hex_ec.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicLocalBase
import Definitions.hex_4a.hex_01.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAwayLocal
import Definitions.hex_3a.hex_09.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjectionPolynomial
import Definitions.hex_d2.hex_2d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluationAt
import Definitions.hex_55.hex_83.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicProjection
import Definitions.hex_4f.hex_40.Def_OAI_LinearAlgebra_CirculantHadamard_LocalComparison

namespace OAI

universe uR uS uT

/-!
# Changing coefficients in an actual cyclic group ring

The group coordinate is retained unchanged. Character evaluation and augmentation
commute with this coefficient map, including localization of the away ring.
-/

noncomputable section

namespace CirculantHadamard.CyclicRing

open PrimeCharacterEvaluations

variable {R : Type uR} {S : Type uS} {T : Type uT} [Semiring R] [CommSemiring S] [CommSemiring T]

/-- Map coefficients and retain the same cyclic basis. -/
def coefficientMap (φ : R →+* S) (n : ℕ) : Elem R n →+* Elem S n :=
  weightedProjection φ (AddMonoidHom.id (ZMod n)) 1

@[simp] theorem coefficientMap_single (φ : R →+* S) (n : ℕ)
    (a : ZMod n) (r : R) :
    coefficientMap φ n (AddMonoidAlgebra.single a r) =
      AddMonoidAlgebra.single a (φ r) := by
  simp [coefficientMap, weightedProjection_single]

@[simp] theorem coefficientMap_scalar (φ : R →+* S) (n : ℕ) (r : R) :
    coefficientMap φ n (scalar n r) = scalar n (φ r) :=
  weightedProjection_scalar φ (AddMonoidHom.id (ZMod n)) 1 r

/-- Bundled naturality; no root-of-unity or nonzero-modulus premise is needed. -/
theorem evaluate_coefficientMap_hom (φ : R →+* S) (ψ : S →+* T) (n : ℕ)
    (χ : Multiplicative (ZMod n) →* T) :
    (evaluate ψ χ).comp (coefficientMap φ n) = evaluate (ψ.comp φ) χ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, coefficientMap_single, evaluate_single]
  · intro a
    simp only [RingHom.comp_apply, coefficientMap_single, evaluate_single]

theorem evaluate_coefficientMap (φ : R →+* S) (ψ : S →+* T) {n : ℕ}
    (χ : Multiplicative (ZMod n) →* T) (F : Elem R n) :
    evaluate ψ χ (coefficientMap φ n F) = evaluate (ψ.comp φ) χ F :=
  congrArg (fun f : Elem R n →+* T => f F) (evaluate_coefficientMap_hom φ ψ n χ)

@[simp] theorem augmentation_coefficientMap (φ : R →+* S) (n : ℕ) [NeZero n]
    (F : Elem R n) :
    augmentation n (coefficientMap φ n F) = φ (augmentation n F) := by
  calc
    augmentation n (coefficientMap φ n F) =
        evaluate (RingHom.id S) (1 : Multiplicative (ZMod n) →* S)
          (coefficientMap φ n F) := by
            simpa only [RingHom.id_apply] using
              (evaluate_trivial_eq_augmentation (R := S) (S := S) (n := n)
                (RingHom.id S) (coefficientMap φ n F)).symm
    _ = evaluate ((RingHom.id S).comp φ) (1 : Multiplicative (ZMod n) →* S) F :=
      evaluate_coefficientMap φ (RingHom.id S) 1 F
    _ = φ (augmentation n F) := by
      simpa only [RingHom.id_comp] using evaluate_trivial_eq_augmentation φ F

end CirculantHadamard.CyclicRing

end

end OAI


