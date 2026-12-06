-- Prove2me | Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:49:28.824306+00:00
-- url     : https://prove2.me/theorems/7214a83d-b3ba-5fb6-9e5d-950c3ab171ab
-- title:
--   Split Sat Pre
-- statement:
--   Definitions and structural lemmas for Split Sat Pre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/SplitSatPre.lean

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
import Definitions.hex_c2.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricNOf
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.Rig
def preN {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (D : PositivityTheory.Rg.BcN.Datum E n) : Pre E n :=
  ⟨D.c, D.N, D.h, D.V, D.σ, D.m, D.pos, D.discrete, D.loc, D.inf⟩
def ThetaOfAsc : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (D : Pre E n),
  (∀ i, PositivityTheory.Rg.BcN.CsdAsc (D.V i)) → D.ThetaStable
def SplitSatPre : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : Submodule ℂ (UA E n → ℂ)),
  IsAutRepU π → ∀ D D' : Pre E n, {w | IsSplitAt w ∧ ¬ D.SplitAt π w}.Finite → {w | IsSplitAt w ∧ ¬ D'.SplitAt π w}.Finite →
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, IsSplitAt w → ∃ B, D.Sat w B ∧ D'.Sat w B
def RThetaN : Prop := StrSat → ThetaOfAsc
end PositivityTheory.Rg.BcB.F.Rig
end


