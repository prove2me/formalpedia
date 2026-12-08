-- Prove2me | Definitions.hex_a8.hex_94.Def_Formalism_LocalToGlobal_GlobalTheory_FamRowsP
-- name    : Formalism_LocalToGlobal_GlobalTheory_FamRowsP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:58:19.008136+00:00
-- url     : https://prove2.me/theorems/a89440f2-4739-5ca3-8b20-a2340eb24ab8
-- title:
--   Fam Rows P
-- statement:
--   Definitions and structural lemmas for Fam Rows P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRowsP.lean

import Definitions.hex_24.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_FamRows
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_34.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_FamColP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRows
open Formalism Formalism.HN Formalism.L2.Col Formalism.L2.Indef Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.GlobalTheoryTheory.FamCol
section Lemmas
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type}
def flD (C : ColObj K I) (u : I) : HeightOneSpectrum (𝓞 K) → ℤ := fun w => ⌊sgD C u w⌋
end Lemmas
section Lemmas2
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type}
variable {V W κ ι : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
end Lemmas2
section Main
example : LineHypothesesOfColumnExtension = ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (I : Type) [Fintype I]
    {Bs : DefBase K} {Df : DefSide Bs} {Dc : DefCols Df} {Sp : SPer Dc} {N : IndefNum Bs}
    (C : ColObj K I) (L : ColLink C Dc) (S : IndefCols Df Dc Sp N) (X : RowExt C S.D) (hu : I → ℝ) (sg : ℝ),
    Df.WF → L.Tied → (∀ u, Nonempty (RowIn S (L.wU u) (L.NuD u) (sgD C u) (hu u))) → ExtHyp C L S X sg →
    RowHyp C (rowArg C L S X hu) sg := rfl
example {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} {Bs : DefBase K} {Df : DefSide Bs}
    {Dc : DefCols Df} {Sp : SPer Dc} {N : IndefNum Bs} (C : ColObj K I) (L : ColLink C Dc) (S : IndefCols Df Dc Sp N)
    (X : RowExt C S.D) (hu : I → ℝ) :
    (rowArg C L S X hu).h = (fun u => hu u - meanLog S.κ) ∧ (rowArg C L S X hu).Ball = (fun u => X.Bf u * C.Vr u Bs.v0) ∧
    (rowArg C L S X hu).cc = dualLat S.RR ∧ (rowArg C L S X hu).X' = dualFrame S.XE ∧ (rowArg C L S X hu).v = Bs.v0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
end Main
end Formalism.L2.GlobalTheoryTheory.FamRows


