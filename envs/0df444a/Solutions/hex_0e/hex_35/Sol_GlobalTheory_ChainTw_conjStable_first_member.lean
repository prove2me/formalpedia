-- Prove2me | solution 1 for GlobalTheory.ChainTw.conjStable_first_member
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:24:01.835582+00:00
-- url     : https://prove2.me/submissions/85a506e3-d30d-4cfe-9c86-ea094d09ecda

import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_a8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStageConjugateValuesHeckeOperatorsStatement
import Definitions.hex_74.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStageLatticeStabilizerParamsOffSetStatement
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainHeckeParamsTrivialBoundRapidDecayStatement
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLevelPropertiesStatement
import Definitions.hex_fd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EulerProductConjugationStableParametersPosStatement
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedAutomorphicParametersStarStableStatement
import Definitions.hex_16.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainStageFormsTwistedLevelLeFinerLevelStatement
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
import Definitions.hex_ae.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainFirstStageLValuesPositive
import Theorems.hex_e7.hex_5b.Thm_GlobalTheory_T_boundedAutomorphic_parameters_star_stable
import Theorems.hex_80.hex_95.Thm_GlobalTheory_T_thetaChainStage_conjugate_values_hecke_operators
import Theorems.hex_9f.hex_44.Thm_GlobalTheory_T_thetaChainStage_lattice_stabilizer_params_off_set

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ChainTw
theorem solution (hCRD : GlobalTheory.Published.CuspRapidDecay) {D : D7} {c : Com D} (hc : c.Is) (hj : 0 ≤ D.R.m) {s' : PiLocalization₂ D}
    (hflat : s'.Is c 0) (u' : s'.CC c) (B : GlobalTheory.LFun.Fam D.host.E) (hB' : IsPar u' B) :
    ∀ w ∉ GlobalTheory.LFun.above D.host.E (c.S : Set (HeightOneSpectrum (𝓞 D.host.F))),
      (∀ w' : HeightOneSpectrum (𝓞 D.host.E), w'.under (𝓞 D.host.F) = w.under (𝓞 D.host.F) → w ≠ w' → B w' = (B w).map star) ∧
      (¬ Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) (w.under (𝓞 D.host.F)) → (B w).map star = B w) := by
  have hex : ∃ v, PiLocalization₂.val u' v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hB'.1
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact h v
  obtain ⟨v, hv⟩ := hex
  set f : GA D s'.V → ℂ := fun g => conj (PiLocalization₂.val u' v g) with hfdef
  have hPF : ParFun c s' (PiLocalization₂.val u' v) B := hB'.2 v hv
  have h3 : GlobalTheory.LFun.IsParamFunV s'.V c.S f B := ((GlobalTheory.T.thetaChainStage_lattice_stabilizer_params_off_set D c hc 0 hj s' hflat).2 f B).1 hPF
  obtain ⟨h4a, _, _⟩ := GlobalTheory.T.thetaChainStage_conjugate_values_hecke_operators hCRD D c hc 0 hj s' hflat
  obtain ⟨hcont, ⟨C, hC⟩, hinv, _⟩ := h4a u' v
  have hfmem : f ∈ GlobalTheory.FinZeta.bddAut s'.V := by
    refine ⟨(Complex.continuous_conj).comp hcont, fun γ hγ g => ?_, C, fun g => ?_⟩
    · simp only [hfdef, hinv γ hγ g]
    · simpa [hfdef] using hC g
  exact GlobalTheory.T.boundedAutomorphic_parameters_star_stable D s'.V c.S f hfmem B h3
