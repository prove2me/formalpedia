-- Prove2me | Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
-- name    : Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:36:28.050336+00:00
-- url     : https://prove2.me/theorems/2516bfde-8078-5099-a077-d56874f62041
-- title:
--   Exists Char Not Onto
-- statement:
--   Definitions and structural lemmas for Exists Char Not Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/ExistsCharNotOnto.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
namespace GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def withTup (R : RealDat D A Ks) (mu : HeightOneSpectrum (𝓞 D.what₂.LL) → T)
    (tw : Finset (HeightOneSpectrum (𝓞 D.what₂.LL))) (e : HeightOneSpectrum (𝓞 D.what₂.LL) → Fin D.R.m → ℝ) :
    RealDat D A Ks :=
  { R with mu := mu, twPl := tw, err0 := e }
abbrev withErr (R : RealDat D A Ks) (e : HeightOneSpectrum (𝓞 D.what₂.LL) → Fin D.R.m → ℝ) : RealDat D A Ks :=
  withTup R R.mu R.twPl e
variable {R : RealDat D A Ks} {F : Face D A}
end GlobalTheory.RealIndexBoundProbe
end


