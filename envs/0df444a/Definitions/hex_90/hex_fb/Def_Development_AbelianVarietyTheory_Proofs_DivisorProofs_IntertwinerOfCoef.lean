-- Prove2me | Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:46.088411+00:00
-- url     : https://prove2.me/theorems/90fb315c-a376-535f-b6ad-5ccf0e314835
-- title:
--   Intertwiner Of Coef
-- statement:
--   Definitions and structural lemmas for Intertwiner Of Coef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerOfCoef.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLiftCompatible
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLocalFactorStatement
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleEquivStatement
import Definitions.hex_33.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLiftMaximalCompact
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_bb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompaStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.HwCoef
open GlobalTheory.ThK.RealK Formalism.BasicNotions.TH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def leadMinor {R S : ℕ} (A : ℕ) (g : Matrix (Ix R S) (Ix R S) ℂ) : ℂ :=
  ((Matrix.toBlocks₁₁ g).submatrix (fun i : {i : Fin R // (i : ℕ) < A} => i.1) (fun i => i.1)).det
def coef {R S : ℕ} (A : ℕ) (e₁ e₂ e₃ : ℤ) (g : Matrix (Ix R S) (Ix R S) ℂ) : ℂ :=
  leadMinor A g ^ e₁ * (Matrix.toBlocks₁₁ g).det ^ e₂ * (Matrix.toBlocks₂₂ g).det ^ e₃
def hwCoef (B : Base F E) {R S : ℕ} (a a' p : ℕ) (g : InfinitePlace F → Matrix (Ix R S) (Ix R S) ℂ) : ℂ :=
  ∏ w, coef (a - p) ((B.mα w - B.mβ w - ((a + a' : ℕ) : ℤ) + 2 * (p : ℤ)) / 2) (((a : ℤ) - 2 * (p : ℤ) + B.mβ w) / 2)
    ((B.mα w + (a' : ℤ)) / 2) (g w)
def IsReading (τ : ∀ w : InfinitePlace F, EmbOver E w) {n R S : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (C : InfinitePlace F → Matrix (Fin n) (Ix R S) ℂ) (k : UA σ J) (g : InfinitePlace F → Matrix (Ix R S) (Ix R S) ℂ) :
    Prop :=
  ∀ w, (mat k).map (piInf (τ w)) * C w = C w * g w
end GlobalTheory.HwCoef
namespace GlobalTheory.HwCoef
end GlobalTheory.HwCoef


