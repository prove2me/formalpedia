-- Prove2me | Definitions.hex_01.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorRepresentationUnitaryCover
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorRepresentationUnitaryCover
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T02:32:43.581283+00:00
-- url     : https://prove2.me/theorems/01554657-10b9-5b57-8d69-ec057de57a0d
-- title:
--   Exists Oscillator Representation Unitary Cover
-- statement:
--   Definitions and structural lemmas for Exists Oscillator Representation Unitary Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOscillatorRepresentationUnitaryCover.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVectorStatement
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerGaussianVectorsFockSpaceStatement
import Definitions.hex_94.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractionsStatement
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianInnerEqInvariantKernelStatement
import Definitions.hex_26.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRepOfActionOnTotalFamilyStatement
import Definitions.hex_ab.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseSpanCoherentVectorsFockStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOfWeakDerivOnInvariantTotalSetStatement
import Definitions.hex_1e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOscillatorGaussianKernelRightStatement
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquationsStatement
import Definitions.hex_ad.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtInnerPolynomialMovingGaussianStatement
import Definitions.hex_04.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerLieActionAdjointGaussianPolynomialStatement
import Definitions.hex_3b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtGaussianParametersAtIdentityStatement
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_OscGauss_IsNeg_mul
import Theorems.hex_e6.hex_e1.Thm_GlobalTheory_OscGauss_IsNeg_posDef
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_OscGauss_isNeg_baseY
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_RealPar_BlockOrd_cov_mem
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_T_fock_existsUnique_gaussian_vector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
namespace GlobalTheory.OscGauss
variable {P Q : ℕ}
def gauss (F : Fock (Ix P Q)) {A : Matrix (Fin P) (Fin Q) ℂ} (h : (1 - Aᴴ * A).PosDef) (x : Ix P Q → ℂ) : F.H :=
  (GlobalTheory.T.fock_existsUnique_gaussian_vector P Q F A x h).exists.choose
abbrev Par (P Q : ℕ) : Type :=
  ℂ × {Y : Matrix (Ix P Q) (Fin Q) ℂ // IsNeg Y} × (Ix P Q → ℂ) × (Ix P Q → ℂ)
def vec (F : Fock (Ix P Q)) (p : Par P Q) : F.H :=
  (p.1 * scal p.2.1.1 p.2.2.1 p.2.2.2) • gauss F p.2.1.2.posDef (linX p.2.1.1 p.2.2.1 p.2.2.2)
def act (T0 : GrpData P Q) (g : T0.G) (p : Par P Q) : Par P Q :=
  ((T0.sq g : ℂˣ) * p.1, ⟨(T0.cov g : Mat P Q) * p.2.1.1, p.2.1.2.mul (T0.cov_mem g)⟩,
    (T0.cov g : Mat P Q) *ᵥ p.2.2.1, p.2.2.2 ᵥ* (T0.cov g⁻¹ : Mat P Q))
def base (c : ℂ) {A : Matrix (Fin P) (Fin Q) ℂ} (h : (1 - Aᴴ * A).PosDef) (x : Ix P Q → ℂ) : Par P Q :=
  (c, ⟨baseY A, isNeg_baseY h⟩, baseV x, baseF x)
end GlobalTheory.OscGauss
end


