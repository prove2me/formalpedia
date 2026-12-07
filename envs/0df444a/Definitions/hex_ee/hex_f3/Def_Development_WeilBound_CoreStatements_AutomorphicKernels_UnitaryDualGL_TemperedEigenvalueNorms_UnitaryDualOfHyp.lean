-- Prove2me | Definitions.hex_ee.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_UnitaryDualOfHyp
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_UnitaryDualOfHyp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:52.46328+00:00
-- url     : https://prove2.me/theorems/eef3a626-7f4e-5cd1-b3aa-476722f385af
-- title:
--   Unitary Dual Of Hyp
-- statement:
--   Definitions and structural lemmas for Unitary Dual Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/UnitaryDualOfHyp.lean

import Mathlib
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
import Definitions.hex_76.hex_1f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_RecurrenceBaseChange_UnitaryDualOfHyp
import Definitions.hex_58.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_RecSpehPRecT
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationCrystalline
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
noncomputable section
namespace PositivityTheory.UdReth2
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
def TempCsdP (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop :=
  ∀ (a : ℕ) (P : CuspSub E a), 1 ≤ a → P.IsCsd →
    (∀ τ : E →+* ℂ, ∃ m : Multiset ℂ, P.HasInfChar τ m ∧ m.Nodup) →
    (∃ f : ℂ, ∀ τ m, P.HasInfChar τ m → ∀ z ∈ m, ∃ k : ℤ, z = f + k) →
    ∀ (w : HeightOneSpectrum (𝓞 E)) (σ : SmIrr (GL (Fin a) (w.adicCompletion E))), P.IsLocComp w σ → ParTemp σ
end PositivityTheory.UdReth2
end


