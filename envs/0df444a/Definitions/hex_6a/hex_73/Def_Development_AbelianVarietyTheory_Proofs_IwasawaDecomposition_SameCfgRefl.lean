-- Prove2me | Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameCfgRefl
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameCfgRefl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:46.632099+00:00
-- url     : https://prove2.me/theorems/6a73bd86-36ad-51f3-abc2-e419928df298
-- title:
--   Same Cfg Refl
-- statement:
--   Definitions and structural lemmas for Same Cfg Refl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SameCfgRefl.lean

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
namespace GlobalTheory.Mem.HFld
open Classical in

def chiC {B : Base} {px : PreX B.toPre} (I : Col2.ColIn B px) :
    Fin B.R.m → IsDedekindDomain.HeightOneSpectrum (𝓞 B.host.E) → 𝓞 B.host.E → ℂ :=
  fun j w y =>
    if h : w ∈ (B.primes px).vGs then
      if hu : IsUnit (Ideal.Quotient.mk w.asIdeal y) then B.embLL ((I.Ch.chi j ⟨w, h⟩ hu.unit : B.LLˣ) : B.LL) else 0
    else 0
open Classical in

def qC {B : Base} {px : PreX B.toPre} (I : Col2.ColIn B px) :
    Formalism.L2.Host.HChar B.host.E → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 B.host.E)) :=
  fun ξ => if h : ∃ a, I.xi a = ξ then I.Q h.choose else ∅
def SameCfg (B : Base) (px : PreX B.toPre) (I : Col2.ColIn B px) (B' : Base) (px' : PreX B'.toPre) (I' : Col2.ColIn B' px') : Prop :=
  B.toPre = B'.toPre ∧ HEq I.C I'.C ∧ HEq (Set.range I.xi) (Set.range I'.xi) ∧ HEq px.piG px'.piG ∧ HEq (chiC I) (chiC I') ∧
    HEq (qC I) (qC I')
end GlobalTheory.Mem.HFld
end


