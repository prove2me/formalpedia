-- Prove2me | solution 1 for GlobalTheory.OffTrace.carriesLattice_wittEmbedding_iff_core
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:05:32.456284+00:00
-- url     : https://prove2.me/submissions/5f980cda-b9c9-4836-bccd-2ad8b689f6fc

import Definitions.hex_c9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsMatrixInFrameOfXZero
import Definitions.hex_56.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CarriesLatticeCompletionIffForallPlaceStatement
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceUnitaryStabilizesSelfDualLatticeIffStatement
import Definitions.hex_c9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBesselCoreMatrixEqBlockDiagonalOneStatement
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_18.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSmulOfMemFlagSubOne
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_f7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFinalRelation
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OffTrace
open GlobalTheory.FinPl GlobalTheory.LatPair
open scoped Pointwise

theorem solution {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (N : GlobalTheory.FinPl.Lat S) (M : GlobalTheory.FinPl.Lat S₀)
    (v : GlobalTheory.FinPl.Pl D) (h : GlobalTheory.FinPl.MonoAt d N M v) (g : GA D S₀) :
    GlobalTheory.FinPl.Moves S (d.emb0 g) N N (· = v) ↔ GlobalTheory.FinPl.Moves S₀ g M M (· = v) := by
  have hmt : Formalism.L2.Theta.mt S (d.emb0 g) =
      d.jX * d.pX + d.j0 * Formalism.L2.Theta.mt S₀ g * d.p0 + d.jY * d.pY := rfl
  have hX : d.pX * Formalism.L2.Theta.mt S (d.emb0 g) = d.pX := by
    rw [hmt]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, GlobalTheory.MixModel.HypDec.pX_jX,
      GlobalTheory.MixModel.HypDec.pX_j0, GlobalTheory.MixModel.HypDec.pX_jY,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hY : d.pY * Formalism.L2.Theta.mt S (d.emb0 g) = d.pY := by
    rw [hmt]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, GlobalTheory.MixModel.HypDec.pY_jX,
      GlobalTheory.MixModel.HypDec.pY_j0, GlobalTheory.MixModel.HypDec.pY_jY,
      Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
  have h0 : d.p0 * Formalism.L2.Theta.mt S (d.emb0 g) = Formalism.L2.Theta.mt S₀ g * d.p0 := by
    rw [hmt]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, GlobalTheory.MixModel.HypDec.p0_jX,
      GlobalTheory.MixModel.HypDec.p0_j0, GlobalTheory.MixModel.HypDec.p0_jY,
      Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
  unfold GlobalTheory.FinPl.Moves
  constructor
  · intro H z hzv
    have hy : ∀ i, (d.j0 *ᵥ z) i ∈ GlobalTheory.FinPl.idAt D (· = v) := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hzv j))
    have h1 := H (d.j0 *ᵥ z) hy
    rw [h (d.j0 *ᵥ z), h (Formalism.L2.Theta.mt S (d.emb0 g) *ᵥ (d.j0 *ᵥ z))] at h1
    have e1 : d.pX *ᵥ (d.j0 *ᵥ z) = 0 := by
      rw [Matrix.mulVec_mulVec, GlobalTheory.MixModel.HypDec.pX_j0, Matrix.zero_mulVec]
    have e2 : d.pY *ᵥ (d.j0 *ᵥ z) = 0 := by
      rw [Matrix.mulVec_mulVec, GlobalTheory.MixModel.HypDec.pY_j0, Matrix.zero_mulVec]
    have e3 : d.p0 *ᵥ (d.j0 *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, GlobalTheory.MixModel.HypDec.p0_j0, Matrix.one_mulVec]
    have e4 : d.pX *ᵥ (Formalism.L2.Theta.mt S (d.emb0 g) *ᵥ (d.j0 *ᵥ z)) = 0 := by
      rw [Matrix.mulVec_mulVec, hX, e1]
    have e5 : d.pY *ᵥ (Formalism.L2.Theta.mt S (d.emb0 g) *ᵥ (d.j0 *ᵥ z)) = 0 := by
      rw [Matrix.mulVec_mulVec, hY, e2]
    have e6 : d.p0 *ᵥ (Formalism.L2.Theta.mt S (d.emb0 g) *ᵥ (d.j0 *ᵥ z)) =
        Formalism.L2.Theta.mt S₀ g *ᵥ z := by
      rw [Matrix.mulVec_mulVec, h0, ← Matrix.mulVec_mulVec, e3]
    rw [e1, e2, e3, e4, e5, e6] at h1
    have hzX : ∀ i, GlobalTheory.FinPl.colMul d.jX i ((0 : Fin ρ → _) i) ∈
        GlobalTheory.FinPl.latV S N (· = v) := by
      intro i
      have hc : GlobalTheory.FinPl.colMul d.jX i ((0 : Fin ρ → _) i) = 0 := by
        funext k
        simp only [GlobalTheory.FinPl.colMul, Pi.zero_apply, zero_mul]
      rw [hc]
      exact AddSubgroup.zero_mem _
    have hzY : ∀ i, GlobalTheory.FinPl.colMul d.jY i ((0 : Fin ρ → _) i) ∈
        GlobalTheory.FinPl.latV S N (· = v) := by
      intro i
      have hc : GlobalTheory.FinPl.colMul d.jY i ((0 : Fin ρ → _) i) = 0 := by
        funext k
        simp only [GlobalTheory.FinPl.colMul, Pi.zero_apply, zero_mul]
      rw [hc]
      exact AddSubgroup.zero_mem _
    constructor
    · intro hz1
      exact (h1.1 ⟨hzX, hzY, hz1⟩).2.2
    · intro hz1
      exact (h1.2 ⟨hzX, hzY, hz1⟩).2.2
  · intro H y hy
    have hy0 : ∀ i, (d.p0 *ᵥ y) i ∈ GlobalTheory.FinPl.idAt D (· = v) := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hy j))
    have f1 : d.pX *ᵥ (Formalism.L2.Theta.mt S (d.emb0 g) *ᵥ y) = d.pX *ᵥ y := by
      rw [Matrix.mulVec_mulVec, hX]
    have f2 : d.pY *ᵥ (Formalism.L2.Theta.mt S (d.emb0 g) *ᵥ y) = d.pY *ᵥ y := by
      rw [Matrix.mulVec_mulVec, hY]
    have f3 : d.p0 *ᵥ (Formalism.L2.Theta.mt S (d.emb0 g) *ᵥ y) =
        Formalism.L2.Theta.mt S₀ g *ᵥ (d.p0 *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, h0, ← Matrix.mulVec_mulVec]
    rw [h y, h (Formalism.L2.Theta.mt S (d.emb0 g) *ᵥ y), f1, f2, f3, H (d.p0 *ᵥ y) hy0]
