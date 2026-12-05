-- Prove2me | solution 1 for GlobalTheory.JacBlock.exists_jacquet_ne_zero_of_isBlockVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:40:49.140198+00:00
-- url     : https://prove2.me/submissions/698e1fbc-b1a8-43e3-b939-6bb73c788188

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_DoubleCosetSetoidRelIffMem
import Definitions.hex_5a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameBlockVectorJacquetNonzero
import Theorems.hex_b1.hex_cf.Thm_GlobalTheory_JacBlock_KOne_le_stab
import Theorems.hex_0c.hex_b6.Thm_GlobalTheory_JacBlock_act_single
import Theorems.hex_46.hex_fb.Thm_GlobalTheory_JacBlock_deltaHalf_single
import Theorems.hex_9d.hex_52.Thm_GlobalTheory_JacBlock_unipRad_inf_KO_le_stab
import Theorems.hex_8b.hex_b9.Thm_GlobalTheory_SmGL_jac_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.JacBlock
theorem solution : GlobalTheory.Published.DepthZeroJacquetInjective → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (χ : kˣ →* ℂˣ) (π : Irr k (r + t)) (v : π.V), GlobalTheory.SplitWeil.IsTame χ → v ≠ 0 → IsBlockVec χ π.π v → ∃ (e : (Σ a : Fin (t + 1), Fin ((Fin.cons r (fun _ => 1) : Fin (t + 1) → ℕ) a)) ≃ Fin (r + t)) (x : GlobalTheory.PRep.Jacquet π.π (GlobalTheory.SmGL.unipRad k e)), x ≠ 0 ∧ ∀ (j : Fin t) (g : GL (Fin ((Fin.cons r (fun _ => 1) : Fin (t + 1) → ℕ) j.succ)) k), g ∈ GlobalTheory.SplitWeil.KO k (Fin ((Fin.cons r (fun _ => 1) : Fin (t + 1) → ℕ) j.succ)) → GlobalTheory.SmGL.jac e π.π (Pi.mulSingle j.succ g) x = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) • x := by
  intro hP k _ _ _ _ r t χ π v hχ hv0 hv
  refine ⟨blocks r t, Submodule.Quotient.mk v, ?_, ?_⟩
  · intro hx
    apply hv0
    refine hP k (r + t) (t + 1) _ (blocks r t) π v ?_ hx
    rintro ⟨h, hh⟩
    have := sup_le (KOne_le_stab hχ hv) (unipRad_inf_KO_le_stab hv) hh
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    exact this
  · intro j g hg
    rw [GlobalTheory.SmGL.jac_mk, deltaHalf_single j hg, act_single hv j hg, inv_one, Units.val_one, one_smul,
      Submodule.Quotient.mk_smul]
