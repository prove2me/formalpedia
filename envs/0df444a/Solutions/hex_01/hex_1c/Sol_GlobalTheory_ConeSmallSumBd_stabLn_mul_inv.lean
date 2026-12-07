-- Prove2me | solution 1 for GlobalTheory.ConeSmallSumBd.stabLn_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:35:10.780714+00:00
-- url     : https://prove2.me/submissions/6f9a6a2c-a23f-4f71-bb50-59e0fbd74ac6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_98.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesLocallyUniform
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallSumBd
open GlobalTheory.ConeSmallSer GlobalTheory.ConeSmallCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ConeSmallSumBd
theorem _root_.solution {x : Fin n → E} {p q : UA σ J} (hp : StabLn x p) (hq : StabLn x q) : StabLn x (p * q⁻¹) := by
  obtain ⟨l, hl⟩ := hp
  obtain ⟨m, hm⟩ := hq
  have e : ∀ a b : UA σ J, mat (a * b) = mat a * mat b := fun _ _ => rfl
  have e1 : mat (1 : UA σ J) = 1 := rfl
  have key : mat q⁻¹ *ᵥ (mat q *ᵥ incV F x) = incV F x := by
    rw [Matrix.mulVec_mulVec, ← e, inv_mul_cancel, e1, Matrix.one_mulVec]
  rw [hm, Matrix.mulVec_smul] at key
  have h2 : mat q⁻¹ *ᵥ incV F x = (m⁻¹).1 • incV F x :=
    calc mat q⁻¹ *ᵥ incV F x = (m⁻¹).1 • (m.1 • mat q⁻¹ *ᵥ incV F x) := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = (m⁻¹).1 • incV F x := by rw [key]
  refine ⟨l * m⁻¹, ?_⟩
  rw [e, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, hl, smul_smul, Units.val_mul, mul_comm]
end GlobalTheory.ConeSmallSumBd
