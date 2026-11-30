-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartDenominatorAlt_equiv_1de080f13121
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:22.891946+00:00
-- url     : https://prove2.me/submissions/dd546435-ad88-4169-9173-67c28f4c77a2

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_97.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ImportsTer
import Theorems.hex_89.hex_58.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_eq_d68885a90635
import Theorems.hex_bf.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_ofFormSystem_be27cbdd9aa1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace ChartDenominatorAlt
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.ChartDenominatorAlt.Statement ↔ GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartDenominatorAlt.Statement := by
  constructor
  · intro hA ι _ _ n P D G Γ
    obtain ⟨hpos, hsmooth⟩ :=
      hA ι n P (AddBlockData.toObjects D) G.d G.g G.isFormSystem Γ.r Γ.f Γ.δ Γ.isHomogGenerators
    rw [den_eq G Γ]
    exact ⟨hsmooth, hpos⟩
  · intro hB ι _ _ n P D d g h r f δ hf
    obtain ⟨hsmooth, hpos⟩ :=
      hB ι n P (AddBlockData.ofObjects D) (ChartForms.ofFormSystem h)
        (GenSystem.ofIsHomogGenerators hf)
    rw [den_ofFormSystem h hf]
    exact ⟨hpos, hsmooth⟩
end ChartDenominatorAlt
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
