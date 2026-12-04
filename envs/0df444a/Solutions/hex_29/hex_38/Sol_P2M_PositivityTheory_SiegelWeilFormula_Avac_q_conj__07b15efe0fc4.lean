-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Avac_q_conj__07b15efe0fc4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:52:36.012223+00:00
-- url     : https://prove2.me/submissions/89d34253-b1ba-44dc-bcdb-410295f41185

import Definitions.hex_e6.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaCut
import Definitions.hex_71.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IdentityOnLastEmbedding
import Theorems.hex_e8.hex_f3.Thm_PositivityTheory_SiegelWeilFormula_Avac_isQ_conj
import Theorems.hex_95.hex_1c.Thm_PositivityTheory_SiegelWeilFormula_Avac_inFrame_one
import Theorems.hex_c7.hex_10.Thm_PositivityTheory_SiegelWeilFormula_Avac_identityOnLast_embedding
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_31.hex_e9.Thm_PositivityTheory_SiegelWeilFormula_KWhit_inFrame_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
local notation:70 X:70 " ⬝ " Y:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid X Y
namespace PositivityTheory.SiegelWeilFormula.Avac
theorem _root_.solution {d : SD σ} (L : LD d) {q : d.G} {lam : (AE F E)ˣ} (hq : IsQ F E L.i₀ (inFrame d.b q) lam) (g : L.sd.G) :
    IsQ F E L.i₀ (inFrame d.b (L.j g * q * (L.j g)⁻¹)) lam := by
  have hH : inFrame d.b (L.j g) * inFrame d.b (L.j g)⁻¹ = 1 := by
    rw [← KWhit.inFrame_mul, mul_inv_cancel, inFrame_one]
  rw [KWhit.inFrame_mul, KWhit.inFrame_mul]
  refine isQ_conj hq hH (identityOnLast_embedding L g) ?_
  rw [← map_inv]
  exact identityOnLast_embedding L g⁻¹
end PositivityTheory.SiegelWeilFormula.Avac
