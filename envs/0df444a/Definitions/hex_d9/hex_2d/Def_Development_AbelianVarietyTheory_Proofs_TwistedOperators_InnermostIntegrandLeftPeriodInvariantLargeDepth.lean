-- Prove2me | Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnermostIntegrandLeftPeriodInvariantLargeDepth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnermostIntegrandLeftPeriodInvariantLargeDepth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T22:51:05.131183+00:00
-- url     : https://prove2.me/theorems/d92d66e9-aaaf-5010-97a6-063bd69d7efd
-- title:
--   Innermost Integrand Left Period Invariant Large Depth
-- statement:
--   Definitions and structural lemmas for Innermost Integrand Left Period Invariant Large Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InnermostIntegrandLeftPeriodInvariantLargeDepth.lean

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_40.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QEqColPer
import Definitions.hex_45.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatBFSource
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_34.hex_55.Thm_GlobalTheory_Unf_Inhab_nonempty_volM
import Theorems.hex_f6.hex_88.Thm_GlobalTheory_Unf_VolExist_nonempty_volM
import Theorems.hex_af.hex_98.Thm_GlobalTheory_Unf_VolExist_nonempty_volN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowLeftInv
section Steps
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) {t : T} {M : GlobalTheory.FunObj.Vol G} (hM : M.Is t)
abbrev handAt (j σ : ℕ) (hj : j + 2 * (σ + 1) + 2 = D.R.m) (Φ : SchDown G t) (φ : GA D (G.V (.top j)) → ℂ)
    (g : GA D (G.V (.grid D.R.m j))) (h₁ : GA D (G.V (.grid D.R.m (j + 1)))) (h₂ : GA D (G.V (.grid D.R.m (j + 1 + 1)))) :
    GA D (G.V (.top (j + 1 + 1))) → ℂ :=
  GlobalTheory.Unf.Chain.hand (stepAt G W t hM j (by omega) (besDecAt G j (σ + 1) hj) (rowJac G (j + 1) (by omega) (σ + 1) (by omega)))
    (stepAt G W t hM (j + 1) (by omega) (rowJac G (j + 1) (by omega) (σ + 1) (by omega)) (besDecAt G (j + 1 + 1) σ (by omega)))
    (linkAt hM j σ hj (GlobalTheory.Unf.Inhab.nonempty_volN _).some (by omega) (GlobalTheory.Unf.Inhab.nonempty_volN _).some)
    ((GlobalTheory.Unf.Inhab.nonempty_volM D _ _).some)
    (B := besAt G hM j (σ + 1) hj (GlobalTheory.Unf.Inhab.nonempty_volN _).some) (J := jacAt G hM (j + 1) (σ + 1) (by omega))
    (B' := besAt G hM (j + 1 + 1) σ (by omega) (GlobalTheory.Unf.Inhab.nonempty_volN _).some)
    (Φ ⟨j, by omega⟩) (Φ ⟨j + 1, by omega⟩) φ g h₁ h₂
end Steps
end GlobalTheory.RowLeftInv
end


