-- Prove2me | solution 1 for GlobalTheory.ConeSmallMidJB.jrel_both_of_hasLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:09:59.275296+00:00
-- url     : https://prove2.me/submissions/2477857b-bd53-45f2-94a8-9c9b803afd4c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTriplePlaneIntegralStatement
import Definitions.hex_5d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedTripleIsotropicPlane
import Theorems.hex_c4.hex_ce.Thm_GlobalTheory_ConeSmallMidJB_jrel_of_hasLaw
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeSmallMidJB
theorem _root_.solution {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {χ χ' : Chr F E} {z z' : ℝ}
    {fa fb : UA σ W.J → ℂ} (ha : HasLaw W₁ H' χ z fa) (hb : HasLaw W₁ H' χ' z' fb) :
    GlobalTheory.ConeSmallMid.JRel W₁ H' χ (z : ℂ) χ' (z' : ℂ) (fa + fb) ∧
      GlobalTheory.ConeSmallMid.JRel W₁ H' χ' (z' : ℂ) χ (z : ℂ) (fa + fb) :=
  ⟨jrel_of_hasLaw ha hb, add_comm fb fa ▸ jrel_of_hasLaw hb ha⟩
end GlobalTheory.ConeSmallMidJB
