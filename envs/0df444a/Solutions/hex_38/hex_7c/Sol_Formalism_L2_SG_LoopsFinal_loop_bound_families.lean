-- Prove2me | solution 1 for Formalism.L2.SG.LoopsFinal.loop_bound_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:32:38.866881+00:00
-- url     : https://prove2.me/submissions/358ed5e2-81f3-46bb-9daa-c0dc61b3f1bd

import Mathlib
import Definitions.hex_f6.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOfInhab
import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WRowPinHolds
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_a5.hex_50.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFinal
import Definitions.hex_f3.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LocalFormOfHypotheses
import Definitions.hex_60.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaLUniq
import Definitions.hex_02.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinal
import Theorems.hex_60.hex_01.Thm_Formalism_L2_SG_LoopsFinal_family_admitted_of_parts
import Theorems.hex_03.hex_90.Thm_Formalism_L2_SG_LoopsFinal_rowLoopsF_of_ev
import Theorems.hex_94.hex_b4.Thm_Formalism_L2_SG_LoopsFinal_termInjF
import Theorems.hex_83.hex_22.Thm_Formalism_MainNotions_BridgeLemma_formAt_family
import Theorems.hex_11.hex_a9.Thm_P2M_Formalism_MainNotions_BridgeLemma__family_gluing_bounds_of_beta_bea9da596f46
import Theorems.hex_c4.hex_fe.Thm_beta_l_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsFinal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ)
  (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, HidaSetting (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Full (X x hx i))
  (hF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), FinX (Y x hx i))
  (hI : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), SIso (Fm.D x i).s (sOf (hF x hx i)))
  (W : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), WittDat (X x hx i))
  (H : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), TieHyp (W x hx i) (hI x hx i))
  (A : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), AmpDat (X x hx i))
  (hV : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), PvalForm (W x hx i) (hI x hx i) (A x hx i))
variable (hFC : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), FrameChangeAt (W x hx i) (hI x hx i))
  (B : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), LoopLocDat (Fm.D x i) (Fm.L x i) u u' C1)
  (M : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTermDat (Fm.D x i) (Fm.L x i) (AtF Fm X Y hF hI W H A hV x hx i) u u' C1 (B x hx i u u'))
variable (hAF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), AmpFibreConst (Y x hx i))
  (hRF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.L2.SG.Pf.FibreCounting.RowFree (Y x hx i))
  (gam : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), GamPin (Y x hx i))
namespace Formalism.L2.SG.LoopsFinal
theorem _root_.solution
    (hRk : ∀ Cg cb Cu cT CT C0 : ℝ, PX.RanksF Fm C0 Cg cb Cu cT CT) (hL3 : VanishingOnXAndXPlusMass.Conclusion3Family Fm)
    (hAdm : AdmRec Fm C1)
    (hVol : ∀ Cg cb Cu cT CT C0 Aa : ℝ, VanishingOnXAndXPlus.FamilyTermVolumeSmallCellBound Fm C1 (AtF Fm X Y hF hI W H A hV)
      (YtF Fm C1 X Y hF hI W H A hV hFC B M) Cg cb Cu cT CT C0 Aa)
    (hAmp : BridgeLemma₂.FamilyAmplitudeBounds Fm C1)
    (hN : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
      BridgeLemma₂.wordPairNormRelation (AtF Fm X Y hF hI W H A hV x hx i) u u')
    (hG0 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
      @Formalism.MainNotions.BridgeLemma.LatticeDeterminantFactorization (Fm.D x i) (AtF Fm X Y hF hI W H A hV x hx i) u u')
    (hEL : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
      BridgeLemma₂.wordPairEntriesInLattice (AtF Fm X Y hF hI W H A hV x hx i) u u') :
    RowLoopsF Fm (AtF Fm X Y hF hI W H A hV) (CcF Fm X Y hF hI W H A hV hAF hRF gam) :=
  rowLoopsF_of_ev Fm C1 (AtF Fm X Y hF hI W H A hV) (YtF Fm C1 X Y hF hI W H A hV hFC B M)
    (CcF Fm X Y hF hI W H A hV hAF hRF gam)
    (fun Cg cb Cu cT CT C0 => Formalism.MainNotions.BridgeLemma.formAt_family Fm Cg cb Cu cT CT C0 (hRk Cg cb Cu cT CT C0) hL3
      (hAdm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Cg cb Cu cT CT C0 0).2.2.2.2.2.2.2.2.2.2.2.2.1)
    (BridgeLemma₂.family_gluing_bounds_of_beta Fm C1 (AtF Fm X Y hF hI W H A hV) (YtF Fm C1 X Y hF hI W H A hV hFC B M)
      (family_admitted_of_parts Fm C1 _ _ hAdm hVol) hAmp
      (fun x hx i u u' => ⟨hN x hx i u u', hG0 x hx i u u', hEL x hx i u u',
        termInjF Fm C1 X Y hF hI W H A hV hFC B M x hx i u u'⟩)
      (fun x i => beta_l_unique (Fm.D x i)))
end Formalism.L2.SG.LoopsFinal
