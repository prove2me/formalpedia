-- Prove2me | Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:30:02.091312+00:00
-- url     : https://prove2.me/theorems/47ef0445-4369-58b8-a182-7eadb4b484a8
-- title:
--   Residue Injectivity At
-- statement:
--   Definitions and structural lemmas for Residue Injectivity At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ResidueInjectivityAt.lean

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
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
namespace GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityAt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def resLow {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) :
    MMap M →ₗ[ℂ] MultilinearMap ℂ (fun ρ : D.what₂.Tau => lowT M ρ) (GA D V → ℂ) :=
  MultilinearMap.compLinearMapₗ fun ρ => (lowT M ρ).subtype
def ResInjAt {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) : Prop :=
  ∀ (i : Fin D.R.m), ∀ U ∈ R.Wall i (sg0 D A),
    (∀ v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ, U (fun ρ => (v ρ : (R.MW i (sg0 D A)).sm ρ)) = 0) → U = 0
def ResInj : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks),
    R.models_inf → ResInjAt R
end GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityAt
end


