-- Prove2me | Definitions.hex_26.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VectorLevelCharacters
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VectorLevelCharacters
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:23:51.237943+00:00
-- url     : https://prove2.me/theorems/26d3471f-a359-5d73-a3f5-047b12d287d9
-- title:
--   Vector Level Characters
-- statement:
--   Definitions and structural lemmas for Vector Level Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/VectorLevelCharacters.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Cx
namespace GlobalTheory.IndefiniteRowSideFullHecke.VectorLevelCharacters
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
abbrev levV (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) : Subgroup (GA D (Vc D i)) :=
  levG (Vc D i) (R.βV i) (R.toLevCh.datVt i t)
abbrev chV (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (κ : GA D (Vc D i)) : ℂ :=
  levChi (Vc D i) (R.βV i) (R.toLevCh.datVt i t) κ
abbrev levW (R : RealDat D A Ks) (i : Fin D.R.m) : Subgroup (GA D (Wc D i)) :=
  levG (Wc D i) (R.βW i) (R.toLevCh.datWp i R.toLevCh.triv)
def VecLevelAt (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) : Prop :=
  VecLaw (R.ωP i t) (levV R i t) (fun κ => (chV R i t κ)⁻¹) (levW R i) (fun _ => 1) (R.vP i t)
def VecLevelOf (R : RealDat D A Ks) : Prop :=
  R.toLevCh.Is A.μ0 → R.thP_ωP → R.thP_vP → ∀ (i : Fin D.R.m) (t : T), VecLevelAt R i t
end
def VecLevel (D : D7) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), VecLevelOf R
end GlobalTheory.IndefiniteRowSideFullHecke.VectorLevelCharacters
end


