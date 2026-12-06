-- Prove2me | Definitions.hex_ba.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopRowSOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopRowSOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:47:34.298756+00:00
-- url     : https://prove2.me/theorems/bafa5bea-cb1f-5431-ba03-1397b70c2ba4
-- title:
--   Loop Row SOf
-- statement:
--   Definitions and structural lemmas for Loop Row SOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopRowSOf.lean

import Mathlib
import Definitions.hex_20.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinalS
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_2b.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FamRaise
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_60.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaLUniq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_be.hex_b5.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_raise
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_50.hex_06.Thm_Formalism_L2_SG_Pf_WittFlags_RowRepsIso_holds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsFinal Formalism.FourierDecayAlt
  Formalism.L2.SG.ThmSOwn
namespace Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section SelQ
variable {𝒞 : FamClass} (sel : SSel 𝒞)
def QS {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) : Prop :=
  ∃ h0 : (sel Fm hc).1 ≤ x, ∃ _ : FinX ((sel Fm hc).2 x hx h0 i).Y,
    ConcTie ((sel Fm hc).2 x hx h0 i).X ((sel Fm hc).2 x hx h0 i).Y
variable {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm)
def atS (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) (hq : QS sel Fm hc x hx i) : TermTie (Fm.D x i) :=
  atOf ((sel Fm hc).2 x hx hq.fst i).X ((sel Fm hc).2 x hx hq.fst i).Y hq.snd.fst
    (((sel Fm hc).2 x hx hq.fst i).hI hq.snd.fst) hq.snd.snd
def ccS (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) (hq : QS sel Fm hc x hx i) :
    ConcAt0 (Fm.D x i) (atS sel Fm hc x hx i hq) :=
  ccOf ((sel Fm hc).2 x hx hq.fst i).X ((sel Fm hc).2 x hx hq.fst i).Y hq.snd.fst
    (((sel Fm hc).2 x hx hq.fst i).hI hq.snd.fst) hq.snd.snd
def YtS (hFC : FrameChangeC) (C1 : ℝ)
    (B : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), QS sel Fm hc x hx i → ∀ (u u' : (Fm.D x i).what₂.Word),
      LoopLocDat (Fm.D x i) (Fm.L x i) u u' C1)
    (M : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (hq : QS sel Fm hc x hx i) (u u' : (Fm.D x i).what₂.Word),
      LoopTermDat (Fm.D x i) (Fm.L x i) (atS sel Fm hc x hx i hq) u u' C1 (B x hx i hq u u'))
    (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) (hq : QS sel Fm hc x hx i) (u u' : (Fm.D x i).what₂.Word) :
    LoopTie (Fm.D x i) (Fm.L x i) (atS sel Fm hc x hx i hq) u u' C1 :=
  loopTieOfParts
    (loopRowsOf (wOf ((sel Fm hc).2 x hx hq.fst i).X) (((sel Fm hc).2 x hx hq.fst i).hI hq.snd.fst)
      (hOf _ ((sel Fm hc).2 x hx hq.fst i).Y hq.snd.fst _)
      (aOf _ ((sel Fm hc).2 x hx hq.fst i).Y hq.snd.fst _ hq.snd.snd)
      (hvOf _ ((sel Fm hc).2 x hx hq.fst i).Y hq.snd.fst _ hq.snd.snd)
      (Formalism.L2.SG.Pf.WittFlags.RowRepsIso_holds (Fm.D x i)) u u'
      (frameEqvInj_of (wOf ((sel Fm hc).2 x hx hq.fst i).X) (((sel Fm hc).2 x hx hq.fst i).hI hq.snd.fst)
        (hOf _ ((sel Fm hc).2 x hx hq.fst i).Y hq.snd.fst _)
        (aOf _ ((sel Fm hc).2 x hx hq.fst i).Y hq.snd.fst _ hq.snd.snd)
        (hvOf _ ((sel Fm hc).2 x hx hq.fst i).Y hq.snd.fst _ hq.snd.snd)
        (hFC _ _ _ hq.snd.fst (((sel Fm hc).2 x hx hq.fst i).hI hq.snd.fst) _) u u'))
    (B x hx i hq u u') (M x hx i hq u u')
end SelQ
section Closed
variable (C0 : ℝ) {𝒞 : FamClass} (sel : SSel 𝒞)
def RowsFQ (hFC : FrameChangeC) (C1f C₀f : List ℝ → ℝ)
    (B : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (i : Fm.Ix x), QS sel Fm hc x hx i →
      ∀ (u u' : (Fm.D x i).what₂.Word), LoopLocDat (Fm.D x i) (Fm.L x i) u u' (C1f Fm.cOut))
    (M : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (i : Fm.Ix x) (hq : QS sel Fm hc x hx i)
      (u u' : (Fm.D x i).what₂.Word),
      LoopTermDat (Fm.D x i) (Fm.L x i) (atS sel Fm hc x hx i hq) u u' (C1f Fm.cOut) (B Fm hc x hx i hq u u')) : Prop :=
  ∀ aF : List ℝ → ℝ, Closed 𝒞 fun Fm _ => ∀ hc : 𝒞 Fm, ∀ C : ℝ, C₀f Fm.cOut ≤ C →
    OwnEv Fm fun C' Cl x i => ∀ (hx : Fm.x1 < x) (hq : QS sel Fm hc x hx i) (u u' : (Fm.D x i).what₂.Word),
      Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 (aF Fm.cOut) →
        Formalism.MainNotions.BridgeLemma.RowsND (atS sel Fm hc x hx i hq)
                  (YtS sel Fm hc hFC (C1f Fm.cOut) (B Fm hc) (M Fm hc) x hx i hq u u') C ∧
          Formalism.MainNotions.BridgeLemma.RowsDeg (atS sel Fm hc x hx i hq)
            (YtS sel Fm hc hFC (C1f Fm.cOut) (B Fm hc) (M Fm hc) x hx i hq u u') C ∧
          Formalism.MainNotions.BridgeLemma.RowsOne (atS sel Fm hc x hx i hq)
            (YtS sel Fm hc hFC (C1f Fm.cOut) (B Fm hc) (M Fm hc) x hx i hq u u') C
end Closed
section Raised
variable (C0 : ℝ) {𝒞 : FamClass} (sel : SSel 𝒞)
  (yF : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → ℝ)
def YFOK : Prop :=
  ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x), yF Fm hc ≤ x →
    ∀ i : Fm.Ix x, FinX ((sel Fm hc).2 x hx h0 i).Y ∧ Formalism.L2.SG.WuDecay.WuDecay ((sel Fm hc).2 x hx h0 i).X
def yR {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) : ℝ := max (sel Fm hc).1 (yF Fm hc)
theorem h0R {eps : ℝ} {Fm : FamP eps} {hc : 𝒞 Fm} {x : ℝ} (hx : (Fm.raise (yR sel yF Fm hc)).x1 < x) :
    (sel Fm hc).1 ≤ x :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans hx.le
theorem hyR {eps : ℝ} {Fm : FamP eps} {hc : 𝒞 Fm} {x : ℝ} (hx : (Fm.raise (yR sel yF Fm hc)).x1 < x) :
    yF Fm hc ≤ x :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans hx.le
def AtR (hyF : YFOK sel yF) {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) (x : ℝ) (hx : (Fm.raise (yR sel yF Fm hc)).x1 < x)
    (i : Fm.Ix x) : TermTie (Fm.D x i) :=
  atOfW ((sel Fm hc).2 x (raise_lt hx) (h0R sel yF hx) i).X ((sel Fm hc).2 x (raise_lt hx) (h0R sel yF hx) i).Y
    (hyF Fm hc x (raise_lt hx) (h0R sel yF hx) (hyR sel yF hx) i).1
    (((sel Fm hc).2 x (raise_lt hx) (h0R sel yF hx) i).hI (hyF Fm hc x (raise_lt hx) (h0R sel yF hx) (hyR sel yF hx) i).1)
    (hyF Fm hc x (raise_lt hx) (h0R sel yF hx) (hyR sel yF hx) i).2
def CcR (hyF : YFOK sel yF) {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) (x : ℝ) (hx : (Fm.raise (yR sel yF Fm hc)).x1 < x)
    (i : Fm.Ix x) : ConcAt0 (Fm.D x i) (AtR sel yF hyF Fm hc x hx i) :=
  ccOfW ((sel Fm hc).2 x (raise_lt hx) (h0R sel yF hx) i).X ((sel Fm hc).2 x (raise_lt hx) (h0R sel yF hx) i).Y
    (hyF Fm hc x (raise_lt hx) (h0R sel yF hx) (hyR sel yF hx) i).1
    (((sel Fm hc).2 x (raise_lt hx) (h0R sel yF hx) i).hI (hyF Fm hc x (raise_lt hx) (h0R sel yF hx) (hyR sel yF hx) i).1)
    (hyF Fm hc x (raise_lt hx) (h0R sel yF hx) (hyR sel yF hx) i).2
end Raised
end Formalism.L2.SG.LoopsTies


