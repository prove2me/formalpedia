-- Prove2me | solution 1 for GlobalTheory.T.heckeEigenspaceSum_disjoint_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:34.553487+00:00
-- url     : https://prove2.me/submissions/e968b5b8-a19c-44bf-8675-c0767c6d0215

import Mathlib
import Definitions.hex_98.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenspaceSumDisjointCompl
import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenspaceSumDisjointComplStatement
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_EtaJoin_eigSum_disjoint_compl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (Y : Set (D.nd.X i)), Disjoint (D.nd.eigSum i Y) (D.nd.eigSum i Yᶜ) := by
  first | exact @GlobalTheory.EtaJoin.eigSum_disjoint_compl | exact GlobalTheory.EtaJoin.eigSum_disjoint_compl | (intros; apply GlobalTheory.EtaJoin.eigSum_disjoint_compl <;> assumption)
end _root_.GlobalTheory.T
