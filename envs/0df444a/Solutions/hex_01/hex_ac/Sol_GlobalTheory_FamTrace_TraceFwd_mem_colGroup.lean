-- Prove2me | solution 1 for GlobalTheory.FamTrace.TraceFwd.mem_colGroup
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:45:30.22268+00:00
-- url     : https://prove2.me/submissions/7e2efb46-0275-47fd-ad66-8c5794f9cebb

import Mathlib
import Definitions.hex_c9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsMatrixInFrameOfXZero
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
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValConjSubLt
import Definitions.hex_66.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeKernel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FamTrace GlobalTheory.FamTrace.TraceFwd
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (colGroup colPos)
open GlobalTheory.SymBridge GlobalTheory.RootEx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem solution {κ τ n : ℕ} (e : XIx (Fin κ) (Fin τ) 0 ≃ Fin n) (he : IsOrd xPos e) (g : GL (XIx (Fin κ) (Fin τ) 0) k)
    (hint : ∀ a b, valuation k (g.val a b) ≤ 1)
    (h : ∀ a b, e b ≤ e a → valuation k (g.val a b - (1 : Matrix _ _ k) a b) < 1) : g ∈ colGroup k κ (Fin τ) := by
  -- the integral matrix underlying `g`
  let M : Matrix (XIx (Fin κ) (Fin τ) 0) (XIx (Fin κ) (Fin τ) 0) 𝒪[k] := fun a b => ⟨g.val a b, hint a b⟩
  let Mb := (IsLocalRing.residue 𝒪[k]).mapMatrix M
  have hMb : ∀ a b, e b ≤ e a → Mb a b = (1 : Matrix _ _ 𝓀[k]) a b := by
    intro a b hab
    have h1 : ((IsLocalRing.residue 𝒪[k]).mapMatrix (1 : Matrix (XIx (Fin κ) (Fin τ) 0) (XIx (Fin κ) (Fin τ) 0) 𝒪[k])) a b
        = (1 : Matrix _ _ 𝓀[k]) a b := by rw [map_one]
    rw [← h1]
    show IsLocalRing.residue 𝒪[k] (M a b) = IsLocalRing.residue 𝒪[k] ((1 : Matrix _ _ 𝒪[k]) a b)
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    have h2 : ((M a b - (1 : Matrix _ _ 𝒪[k]) a b : 𝒪[k]) : k) = g.val a b - (1 : Matrix _ _ k) a b := by
      by_cases hab' : a = b
      · subst hab'
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        rfl
      · rw [Matrix.one_apply_ne hab', Matrix.one_apply_ne hab']
        rfl
    rw [h2]
    exact h a b hab
  have hdetb : Mb.det = 1 := by
    rw [← Matrix.det_reindex_self e Mb]
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hMb _ _ le_rfl, Matrix.one_apply_eq]
    · intro i j hij
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hMb _ _ (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hij.le), Matrix.one_apply_ne]
      intro hc
      have hc' := congrArg e hc.symm
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hc'
      exact (ne_of_lt hij) hc'
  have hdet : IsUnit M.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    show Mb.det ≠ 0
    rw [hdetb]
    exact one_ne_zero
  let g₀ : GL (XIx (Fin κ) (Fin τ) 0) 𝒪[k] := Matrix.GeneralLinearGroup.mk'' M hdet
  refine ⟨Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[k]) g₀, ⟨g₀, ?_, rfl⟩, ?_⟩
  · ext a b
    rfl
  · intro r s hrs
    have hrs' : e s ≤ e r := by
      rw [Fin.le_iff_val_le_val, he, he]
      rcases r with (i | i) | p
      · rcases s with (j | j) | q
        · exact hrs
        · exact j.elim0
        · exact q.1.elim0
      · exact i.elim0
      · exact p.1.elim0
    exact hMb r s hrs'
