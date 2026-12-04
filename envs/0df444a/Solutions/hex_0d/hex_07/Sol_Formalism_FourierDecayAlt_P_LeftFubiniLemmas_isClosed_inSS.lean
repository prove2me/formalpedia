-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.isClosed_inSS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:22:26.264395+00:00
-- url     : https://prove2.me/submissions/e90f9fdf-21bc-4212-a11e-17e09c7b90db

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (Bs : B.RealPlaceData k ρ Wp Wq) : IsClosed {P : B.SS k ρ | Bs.inSS P} := by
  have hWc := (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k ρ Bs.z).closed
  have hWc' := (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k ρ Bs.z').closed
  have hNc := (Formalism.FourierDecayAlt.P.unipotent_radical_closed k ρ).closed
  have e : {P : B.SS k ρ | Bs.inSS P} = (fun p : B.SS k ρ => (p.1.1 : B.Mat k ρ)) ⁻¹' (UWset k ρ Bs.z) ∩
      ((fun p : B.SS k ρ => (p.1.2 : B.Mat k ρ)) ⁻¹' (Nset k ρ) ∩
        ((fun p : B.SS k ρ => (p.2.1 : B.Mat k ρ)) ⁻¹' (UWset k ρ Bs.z') ∩
          (fun p : B.SS k ρ => (p.2.2 : B.Mat k ρ)) ⁻¹' (Nset k ρ))) := by
    ext p; rfl
  rw [e]
  exact (hWc.preimage continuous_fst.fst).inter ((hNc.preimage continuous_fst.snd).inter
    ((hWc'.preimage continuous_snd.fst).inter (hNc.preimage continuous_snd.snd)))
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
