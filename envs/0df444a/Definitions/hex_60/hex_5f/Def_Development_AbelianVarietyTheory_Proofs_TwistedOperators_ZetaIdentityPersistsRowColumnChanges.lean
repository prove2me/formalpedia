-- Prove2me | Definitions.hex_60.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityPersistsRowColumnChanges
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityPersistsRowColumnChanges
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:24:13.717216+00:00
-- url     : https://prove2.me/theorems/605fcf4c-ee6b-530d-8765-24e22cd0e8ad
-- title:
--   Zeta Identity Persists Row Column Changes
-- statement:
--   Definitions and structural lemmas for Zeta Identity Persists Row Column Changes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZetaIdentityPersistsRowColumnChanges.lean

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
noncomputable section
namespace GlobalTheory.FlipMatch.ZMat
section
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instBorelGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] in

def renum {A A₁ : Type} [Fintype A] [DecidableEq A] [Fintype A₁] [DecidableEq A₁] (e : A ≃ A₁) :
    GL A k ≃ₜ* GL A₁ k where
  toMulEquiv := Units.mapEquiv (reindexAlgEquiv k k e).toMulEquiv
  continuous_toFun := Units.continuous_iff.2
    ⟨Units.continuous_val.matrix_reindex e e, Units.continuous_coe_inv.matrix_reindex e e⟩
  continuous_invFun := Units.continuous_iff.2
    ⟨Units.continuous_val.matrix_reindex e.symm e.symm, Units.continuous_coe_inv.matrix_reindex e.symm e.symm⟩
end
end GlobalTheory.FlipMatch.ZMat


