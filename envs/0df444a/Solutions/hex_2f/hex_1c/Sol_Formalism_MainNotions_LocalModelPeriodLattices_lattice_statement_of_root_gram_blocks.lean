-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.lattice_statement_of_root_gram_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:03:27.96385+00:00
-- url     : https://prove2.me/submissions/e42886da-5e23-43a1-862a-a50c6ee2b6b0

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_d1.hex_2a.Thm_Formalism_MainNotions_LocalModelPeriodLattices_period_lattice_of_unit_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open NumberField NumberField.IsCMField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum
open scoped BigOperators nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution {Y : TermTie D} (X : TermLocs D Y) (cN : D.what₂.Word → D.what₂.Word → ℝ)
    (h : 4 * D.R.rS + 8 ≤ D.R.k →
      ∃ (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
        (hA : ∀ p, Agree δ M p), G1root δ M ∧ G2 δ M (X δ M hA) cN ∧
        (∀ m s, 1 ≤ s → m + s ≤ D.R.rS + 1 → G3blk δ M m s)) : aux₃ D X cN := by
  intro hk
  obtain ⟨δ, M, hA, h1, h2, h3⟩ := h hk
  refine ⟨δ, M, hA, h1, h2, h3, fun i hi1 hi2 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  exact period_lattice_of_unit_block δ M m hi2 (h3 m 1 le_rfl hi2)
end Formalism.MainNotions.LocalModelPeriodLattices
