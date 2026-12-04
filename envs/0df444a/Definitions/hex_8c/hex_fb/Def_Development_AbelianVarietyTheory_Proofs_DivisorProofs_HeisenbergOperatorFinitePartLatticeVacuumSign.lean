-- Prove2me | Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:19:49.167161+00:00
-- url     : https://prove2.me/theorems/8cfb74ee-1c1b-5b7c-a985-2d22a297b37c
-- title:
--   Heisenberg Operator Finite Part Lattice Vacuum Sign
-- statement:
--   Definitions and structural lemmas for Heisenberg Operator Finite Part Lattice Vacuum Sign, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergOperatorFinitePartLatticeVacuumSign.lean

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_56.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPt
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTraceStatement
import Definitions.hex_7d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetGaussianEntireOriginGridFrames
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LatVacSign
variable {D : D7} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
def fixGroup (ψ : AddChar (AF D.host.F) ℂ) (Λ : AddSubgroup (WO S T)) (c : AE D)
    (hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, ψ (symplOH S T (c • x) (c • y)) = 1) : AddSubgroup (WO S T) where
  carrier := {u | u ∈ Λ ∧ ∀ f, IsLatVac (heisO ψ S T) Λ f → heisO ψ S T (c • u) f = f}
  zero_mem' := ⟨zero_mem _, fun f _ => by rw [smul_zero, GlobalTheory.LatVac.heisO_zero]⟩
  add_mem' := by
    rintro a b ⟨ha, fa⟩ ⟨hb, fb⟩
    refine ⟨add_mem ha hb, fun f hf => ?_⟩
    have h1 := GlobalTheory.LatVac.heisO_heisO ψ (c • a) (c • b) f
    rw [fb f hf, fa f hf, hΛ a ha b hb, one_smul, ← smul_add] at h1
    exact h1.symm
  neg_mem' := by
    rintro a ⟨ha, fa⟩
    refine ⟨neg_mem ha, fun f hf => ?_⟩
    have h1 := GlobalTheory.LatVac.heisO_heisO ψ (c • -a) (c • a) f
    rw [fa f hf, hΛ (-a) (neg_mem ha) a ha, one_smul, ← smul_add, neg_add_cancel,
      smul_zero, GlobalTheory.LatVac.heisO_zero] at h1
    exact h1
end GlobalTheory.LatVacSign


