-- Prove2me | Definitions.hex_17.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFourierExpansionConjugateHalfSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFourierExpansionConjugateHalfSplitPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T20:36:41.740629+00:00
-- url     : https://prove2.me/theorems/17e65b3c-29ab-5029-92d0-c7fce84b6d23
-- title:
--   Finite Fourier Expansion Conjugate Half Split Place
-- statement:
--   Definitions and structural lemmas for Finite Fourier Expansion Conjugate Half Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFourierExpansionConjugateHalfSplitPlace.lean

import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
namespace GlobalTheory.DownLift.GenSplit.FinFourier
variable {D : D7}
end GlobalTheory.DownLift.GenSplit.FinFourier
namespace GlobalTheory.DownLift.GenSplit
end GlobalTheory.DownLift.GenSplit
end


