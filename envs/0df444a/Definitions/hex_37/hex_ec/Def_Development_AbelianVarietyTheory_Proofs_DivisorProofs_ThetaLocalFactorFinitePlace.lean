-- Prove2me | Definitions.hex_37.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLocalFactorFinitePlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLocalFactorFinitePlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T17:49:25.398581+00:00
-- url     : https://prove2.me/theorems/37ecd215-3fc6-5ecc-b47d-00cb05dcd500
-- title:
--   Theta Local Factor Finite Place
-- statement:
--   Definitions and structural lemmas for Theta Local Factor Finite Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLocalFactorFinitePlace.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_da.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesLeftStatement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRightStatement
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_8f.hex_e6.Thm_GlobalTheory_UnitaryPlaceSplit_mix_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
namespace GlobalTheory.UnitaryTriSplit
open Matrix GlobalTheory.UnitaryPlaceSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F) in

def idemInf : AF F := LinearMap.inl F (Ainf F) (Af F) 1
def idemSet (S : Finset (Pl F)) : AF F := ∑ w ∈ S, idemAt w
end GlobalTheory.UnitaryTriSplit
noncomputable section
namespace GlobalTheory.UnitaryTriSplit
open Matrix GlobalTheory.UnitaryPlaceSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def mixM {n : ℕ} (e : AF F) (G : Matrix (Fin n) (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E) :=
  e • G + (1 - e) • 1
theorem mixM_one_right {n : ℕ} (e : AF F) : mixM e (1 : Matrix (Fin n) (Fin n) (AE F E)) = 1 := by
  rw [mixM, ← add_smul, add_sub_cancel, one_smul]
theorem mixM_mul_same {n : ℕ} {e : AF F} (he : e * e = e) (G G' : Matrix (Fin n) (Fin n) (AE F E)) :
    mixM e G * mixM e G' = mixM e (G * G') := by
  rw [mixM, mixM, mixM, mix_mul he, mul_one]
variable {σ : E →ₐ[F] E}
theorem mixM_mem {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {e : AF F} (he : e * e = e) (g : UA σ J) :
    (mixM e (mat g))ᵀ * incM F J * (mixM e (mat g)).map (cA σ) = incM F J := by
  have hg : (mat g)ᵀ * incM F J * (mat g).map (cA σ) = incM F J := g.2
  have split : ∀ X : Matrix (Fin n) (Fin n) (AE F E), X = e • X + (1 - e) • X := fun X => by
    rw [← add_smul, add_sub_cancel, one_smul]
  have hT : (mixM e (mat g))ᵀ = e • (mat g)ᵀ + (1 - e) • (1 : Matrix (Fin n) (Fin n) (AE F E)) := by
    rw [mixM, transpose_add, transpose_smul, transpose_smul, transpose_one]
  have hc : (mixM e (mat g)).map (cA σ) = e • (mat g).map (cA σ) + (1 - e) • (1 : Matrix (Fin n) (Fin n) (AE F E)) := by
    rw [← AlgHom.mapMatrix_apply, mixM, map_add, map_smul, map_smul, map_one, AlgHom.mapMatrix_apply]
  rw [hT, hc, split (incM F J), mix_mul he, mix_mul he, hg, one_mul, mul_one]
def mixU {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (e : AF F) (he : e * e = e) (g : UA σ J) : UA σ J :=
  ⟨⟨mixM e (mat g), mixM e (mat g⁻¹),
    by rw [mixM_mul_same he]; exact (congrArg (mixM e) (Units.mul_inv g.1)).trans (mixM_one_right e),
    by rw [mixM_mul_same he]; exact (congrArg (mixM e) (Units.inv_mul g.1)).trans (mixM_one_right e)⟩,
    mixM_mem he g⟩
end GlobalTheory.UnitaryTriSplit
namespace GlobalTheory.UnitaryTriSplit
end GlobalTheory.UnitaryTriSplit
noncomputable section
namespace GlobalTheory.UnitaryTriSplit
open Matrix GlobalTheory.UnitaryPlaceSplit
end GlobalTheory.UnitaryTriSplit


