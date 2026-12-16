-- Prove2me | Definitions.hex_be.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocMInvMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocMInvMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:31:08.838243+00:00
-- url     : https://prove2.me/theorems/beebf869-9054-5edb-9d18-c45d52390315
-- title:
--   Loc MInv Mul
-- statement:
--   Definitions and structural lemmas for Loc MInv Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocMInvMul.lean

import Mathlib
import Definitions.hex_0a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAnisoAt
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_a4.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_scal
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c2.hex_f9.Thm_GlobalTheory_SourceUnip_scal
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_10.hex_e6.Thm_PI_QnCovHatW_scal
import Theorems.hex_3e.hex_11.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_scal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit GlobalTheory.SWWeil GlobalTheory.SWACase GlobalTheory.SWLow GlobalTheory.SWMidF GlobalTheory.SWOpCase
namespace GlobalTheory.SWOpFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
def locM {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E} (T : GL (Fin (n + n)) E) (v₀ : HeightOneSpectrum (𝓞 F))
    (g : UA σ J₂) : Matrix (Fin (n + n)) (Fin (n + n)) (Fv F v₀ ⊗[F] E) :=
  (inBasis σ T g).map (compFin F E v₀)
def scal {v : HeightOneSpectrum (𝓞 F)} (a : Fv F v) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) :=
  (a ⊗ₜ[F] (1 : E)) • 1
def upAt (J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E) (T : GL (Fin (n + n)) E) (v₀ : HeightOneSpectrum (𝓞 F)) (N : ℕ) :
    Set (UA σ J₂) :=
  {g | g ∈ GlobalTheory.SWOpIndef.supAt σ J₂ v₀ ∧ ∃ b : Fv F v₀, Valued.v b ≤ WithZero.exp (-(N : ℤ)) ∧
    locM σ T v₀ g = blk 1 (scal b) 0 1}
variable {σ} {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
end GlobalTheory.SWOpFin


