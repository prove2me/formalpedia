-- Prove2me | Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityTransportLocalFieldIso
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityTransportLocalFieldIso
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:25:35.155982+00:00
-- url     : https://prove2.me/theorems/0f4f0399-8d25-50d8-a0a0-f95b44aa5615
-- title:
--   Zeta Identity Transport Local Field Iso
-- statement:
--   Definitions and structural lemmas for Zeta Identity Transport Local Field Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZetaIdentityTransportLocalFieldIso.lean

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedAbsValueLocalFieldUnitMapHomeomorph
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
namespace GlobalTheory.FlipMatch.FieldTransport
open ValuativeRel
section
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] {j : k ≃+* k'}
  {n : Type} [Fintype n] [DecidableEq n]
def glEquiv (j : k ≃+* k') (n : Type) [Fintype n] [DecidableEq n] : GL n k ≃* GL n k' :=
  Units.mapEquiv (j.mapMatrix (m := n)).toMulEquiv
def glHomeo (hj : IsLocIso j) (n : Type) [Fintype n] [DecidableEq n] : GL n k ≃ₜ* GL n k' :=
  { glEquiv j n with
    continuous_toFun := isEmbedding_val_GL.continuous_iff.2 (Units.continuous_val.matrix_map hj.1)
    continuous_invFun := isEmbedding_val_GL.continuous_iff.2 (Units.continuous_val.matrix_map hj.2.1) }
variable [MeasurableSpace k] [BorelSpace k] [MeasurableSpace k'] [BorelSpace k']
def glMeas (hj : IsLocIso j) (n : Type) [Fintype n] [DecidableEq n] : GL n k ≃ᵐ GL n k' :=
  (glHomeo hj n).toHomeomorph.toMeasurableEquiv
variable {C : Type} [Fintype C] [DecidableEq C] {ν : kˣ →* ℂˣ} {ν' : k'ˣ →* ℂˣ}
end
end GlobalTheory.FlipMatch.FieldTransport


