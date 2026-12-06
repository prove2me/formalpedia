-- Prove2me | Definitions.hex_a4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAdjointEigenvalueLowerBoundBaseEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAdjointEigenvalueLowerBoundBaseEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:39:31.156272+00:00
-- url     : https://prove2.me/theorems/a4a21e87-208e-5da2-a206-05f241d09d31
-- title:
--   Lift Adjoint Eigenvalue Lower Bound Base Embedding
-- statement:
--   Definitions and structural lemmas for Lift Adjoint Eigenvalue Lower Bound Base Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAdjointEigenvalueLowerBoundBaseEmbedding.lean

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
import Definitions.hex_a8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookPlusLeMainTerm
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LevelVectorSizeBounds
import Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelEigenpartsAndConjugateCharactersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.IndefR.Mult
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.FormTies GlobalTheory.BigOn
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.Survey.LevelVectorSizeBounds
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LowTopCore
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
end GlobalTheory.LowTopCore
end


