-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__family_gluing_bounds_of_beta_bea9da596f46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:55:55.234136+00:00
-- url     : https://prove2.me/submissions/118b5e62-c1e1-4c5a-87b7-d5886526ffc3

import Definitions.hex_17.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTie
import Definitions.hex_ae.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneF
import Definitions.hex_a5.hex_50.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFinal
import Theorems.hex_a9.hex_f4.Thm_P2M_Formalism_MainNotions_BridgeLemma__family_gram_facts_of_hypotheses_94a585ee9c84
import Theorems.hex_59.hex_32.Thm_P2M_Formalism_MainNotions_BridgeLemma__amplitude_bounds_of_family_amplitude_bounds_bf85afb49924
import Theorems.hex_9e.hex_73.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_OneF_of_d7c93b596edb
import Theorems.hex_6f.hex_2e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_one_b3f4254b57ad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hAmp : FamilyAmplitudeBounds Fm C1) (hT : FamilyGramHypotheses Fm C1 X Y)
    (hBL : ∀ x (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairBetaLattice (Fm.D x i) u u') : RowsF Fm C1 X Y :=
  rows_RowsF_of_one Fm C1 X Y hAdm (amplitude_bounds_of_family_amplitude_bounds Fm C1 hAmp) (family_gram_facts_of_hypotheses Fm C1 X Y hT)
    (rows_OneF_of Fm C1 X Y hAdm hAmp (family_gram_facts_of_hypotheses Fm C1 X Y hT) (fun x hx i u u' => (hT x hx i u u').2.2.2) hBL)
end Formalism.MainNotions.BridgeLemma₂
