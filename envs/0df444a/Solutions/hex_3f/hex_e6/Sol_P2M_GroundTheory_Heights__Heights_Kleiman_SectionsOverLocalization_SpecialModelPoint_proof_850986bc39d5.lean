-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialModelPoint_proof_850986bc39d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:44:00.757423+00:00
-- url     : https://prove2.me/submissions/847360be-442a-4dff-9d9b-77b88dafcff5

import Mathlib
import Definitions.hex_da.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastBis
import Definitions.hex_11.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisSide
import Definitions.hex_1e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
import Definitions.hex_27.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
import Definitions.hex_d9.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialModelPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SpecialModelPoint
theorem _root_.solution (hgen : BlockGenOfModel.Statement) (htr : BlockGenTransfer.Statement)
    (hmod : ModelOfBlockGen.Statement) : SpecialModelPoint.Statement := by
  intro O _ _ _ Ω _ _ _ _ K _ _ ι _ y k₀ hy Ω' _ _ y' hy' hle
  let _ : Algebra O Ω' :=
    ((algebraMap (IsLocalRing.ResidueField O) Ω').comp (IsLocalRing.residue O)).toAlgebra
  have : IsScalarTower O (IsLocalRing.ResidueField O) Ω' :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hle' : mIdealOver O y ≤ mIdealOver O y' := by
    intro f hf
    have h1 := hle (Ideal.mem_map_of_mem (MvPolynomial.map (IsLocalRing.residue O)) hf)
    rw [mIdealOver, RingHom.mem_ker] at h1 ⊢
    rw [← h1, mConeMapOver, mConeMapOver]
    exact (MvPolynomial.aeval_map_algebraMap (IsLocalRing.ResidueField O) _ f).symm
  have hb : BlockGen O y' k₀ := htr O K ι Ω y k₀ (hgen O K ι Ω y k₀ hy) Ω' y' hy' hle'
  refine hmod _ K ι Ω' y' k₀ hy' ?_
  intro j hj k
  obtain ⟨w, hw, hsum⟩ := hb j hj k
  refine ⟨w, fun a b => ?_, hsum⟩
  have hsub : chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y' k₀)) (fun _ => j) ≤
      (chartRingOver (IsLocalRing.ResidueField O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y' k₀))
        (fun _ => j)).restrictScalars O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  exact hsub (hw a b)
end SpecialModelPoint
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
