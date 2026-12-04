-- Prove2me | Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:39:43.588212+00:00
-- url     : https://prove2.me/theorems/94a77736-221a-5922-9214-6a07240342c1
-- title:
--   Loop Evaluation Threshold Zero
-- statement:
--   Definitions and structural lemmas for Loop Evaluation Threshold Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopEvaluationThresholdZero.lean

import Mathlib
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Definitions.hex_53.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpFibreConstHolds
import Definitions.hex_cd.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GammaFixedOfHypotheses
import Definitions.hex_ff.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCountHolds
import Definitions.hex_5f.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittExistsHolds
import Definitions.hex_70.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairAmpConstWd
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_9a.hex_df.Thm_Formalism_L2_SG_LeadingMinorsNonvanishing_atSomeAll_holds
import Theorems.hex_81.hex_76.Thm_Formalism_L2_SG_Pf_FibreCounting_AmpFibreConst_holds
import Theorems.hex_d0.hex_8f.Thm_Formalism_L2_SG_Pf_FibreCounting_FibreCount_holds
import Theorems.hex_37.hex_d4.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_pvalForm_holds
import Theorems.hex_68.hex_9b.Thm_Formalism_L2_SG_Pf_WittFlags_LatIso_holds
import Theorems.hex_50.hex_06.Thm_Formalism_L2_SG_Pf_WittFlags_RowRepsIso_holds
import Theorems.hex_45.hex_86.Thm_Formalism_L2_SG_Pf_WittFlags_WRowPin_holds
import Theorems.hex_7b.hex_f2.Thm_Formalism_L2_SG_Pf_WittFlags_WittExists_holds
import Theorems.hex_59.hex_b8.Thm_Formalism_L2_SG_Pf_autFin_of
import Theorems.hex_0b.hex_b1.Thm_Formalism_L2_SG_Pf_dimTie
import Theorems.hex_83.hex_b7.Thm_Formalism_L2_SG_Pf_pairTiesAll_holds
import Theorems.hex_3d.hex_1f.Thm_Formalism_L2_SG_TermTieOf_identityCell_vanishes
import Theorems.hex_7d.hex_55.Thm_Formalism_MainNotions_BridgeLemma_tie_Tu_pos
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_a6.hex_cb.Thm_automorphism_lattice_finite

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
  Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsCut
  Formalism.L2.SG.LoopsFinal Formalism.L2.SG.LoopsEv Formalism.FourierDecayAlt
namespace Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure ConcAt0 (D : D7) (T : TermTie D) where
  X : HidaSetting D
  Y : Full X
  hF : FinX Y
  hI : SIso D.s (sOf hF)
  jt : JtPin hF hI T
  wr : WRowPin hF hI T
  fc : FibreCount Y
section TransportedAlt
def RowLoopsEv0 {eps : ℝ} (Fm : FamP eps) (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
    (Cc : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConcAt0 (Fm.D x i) (At x hx i)) : Prop :=
  ∀ Cg cb Cw cT CT C0 A : ℝ, ∃ C'₀ Cl₀ : ℝ, OwnEv Fm fun C' Cl x i => C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (hx : Fm.x1 < x) (u u' : (Fm.D x i).what₂.Word),
      Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cw cT CT C0 A → ConcTie (Cc x hx i).X (Cc x hx i).Y →
      ((Cc x hx i).Y.tO u u').AbsConv →
      ((Cc x hx i).Y.tO u u').RowBig (epsL (Fm.D x i)) (ddC (Cc x hx i).X (Cc x hx i).Y u u') ∧
      ((Cc x hx i).Y.tO u u').RowNotScalar (epsL (Fm.D x i)) (ddC (Cc x hx i).X (Cc x hx i).Y u u')
end TransportedAlt
section Fam5
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ)
  (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, HidaSetting (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Full (X x hx i))
  (hF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), FinX (Y x hx i))
  (hI : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), SIso (Fm.D x i).s (sOf (hF x hx i)))
  (hCT : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConcTie (X x hx i) (Y x hx i))
def W5 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), WittDat (X x hx i) :=
  fun x hx i => Classical.choice (Formalism.L2.SG.Pf.WittFlags.WittExists_holds (Fm.D x i) (X x hx i))
theorem H5 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), TieHyp (W5 Fm X x hx i) (hI x hx i) := fun x hx i =>
  { lat := Formalism.L2.SG.Pf.WittFlags.LatIso_holds (Fm.D x i)
    idG := fun u u' => identityCell_vanishes u u'
    atSome := fun u u' => Formalism.L2.SG.LeadingMinorsNonvanishing.atSomeAll_holds _ _ (Y x hx i) u u'
    autFin := fun u => Formalism.L2.SG.Pf.autFin_of (automorphism_lattice_finite (Fm.D x i)) ((Fm.D x i).sp.Y_sig 0)
      (Formalism.MainNotions.BridgeLemma.tie_Tu_pos (Fm.D x i) u)
      (Formalism.L2.SG.Pf.WittFlags.RowRepsIso_holds (Fm.D x i) ((W5 Fm X x hx i).δ u) ((W5 Fm X x hx i).isom u)
        ((X x hx i).Fu u) ((Y x hx i).what₂ u) ((Y x hx i).rowsOK u))
    dim := fun u => Formalism.L2.SG.Pf.dimTie (X x hx i) u
    pairs := Formalism.L2.SG.Pf.pairTiesAll_holds _ _ (Y x hx i) (hF x hx i) (W5 Fm X x hx i) (hI x hx i) }
def A5 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), AmpDat (X x hx i) :=
  fun x hx i => Classical.choose (Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_holds (W5 Fm X x hx i) (hI x hx i) (hCT x hx i).2.2.2.2.1)
theorem hV5 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), PvalForm (W5 Fm X x hx i) (hI x hx i) (A5 Fm X Y hF hI hCT x hx i) :=
  fun x hx i => Classical.choose_spec (Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_holds (W5 Fm X x hx i) (hI x hx i) (hCT x hx i).2.2.2.2.1)
def termRelationsOfFamily : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i) :=
  AtF Fm X Y hF hI (W5 Fm X) (H5 Fm X Y hF hI) (A5 Fm X Y hF hI hCT) (hV5 Fm X Y hF hI hCT)
def termRelationsBaseData : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConcAt0 (Fm.D x i) (termRelationsOfFamily Fm X Y hF hI hCT x hx i) :=
  fun x hx i => ⟨X x hx i, Y x hx i, hF x hx i, hI x hx i,
    jtPin_of (W5 Fm X x hx i) (hI x hx i) (H5 Fm X Y hF hI x hx i) (A5 Fm X Y hF hI hCT x hx i)
      (hV5 Fm X Y hF hI hCT x hx i) (Formalism.L2.SG.Pf.FibreCounting.AmpFibreConst_holds (Y x hx i)),
    Formalism.L2.SG.Pf.WittFlags.WRowPin_holds (hF x hx i) (hI x hx i) (W5 Fm X x hx i) (H5 Fm X Y hF hI x hx i)
      (A5 Fm X Y hF hI hCT x hx i) (hV5 Fm X Y hF hI hCT x hx i),
    Formalism.L2.SG.Pf.FibreCounting.FibreCount_holds (Y x hx i)⟩
end Fam5
end Formalism.L2.SG.LoopsTies


