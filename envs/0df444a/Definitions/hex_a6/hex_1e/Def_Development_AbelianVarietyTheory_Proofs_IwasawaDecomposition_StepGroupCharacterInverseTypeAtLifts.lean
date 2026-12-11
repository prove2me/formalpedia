-- Prove2me | Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGroupCharacterInverseTypeAtLifts
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGroupCharacterInverseTypeAtLifts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-11T05:12:18.014073+00:00
-- url     : https://prove2.me/theorems/a61e3a58-f21f-553f-a80a-46584e4ace8a
-- title:
--   Step Group Character Inverse Type At Lifts
-- statement:
--   Definitions and structural lemmas for Step Group Character Inverse Type At Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepGroupCharacterInverseTypeAtLifts.lean

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_86.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQOfCongE
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.AdT
section Split
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S Q : Finset (HeightOneSpectrum (𝓞 E))}
open Classical in

def compVal (Λ : LevFam E K n S) (Θ : LevQFam E K n Q) (k1 : ↥Λ.grp) (k2 : ↥Θ.grp) (p : HeightOneSpectrum (𝓞 E)) : Kˣ :=
  if h : p ∈ S then (Λ ⟨p, h⟩).lam ⟨k1.1 ⟨p, h⟩, k1.2 _ (Set.mem_univ _)⟩
  else if h' : p ∈ Q then (Θ ⟨p, h'⟩).lam ⟨k2.1 ⟨p, h'⟩, k2.2 _ (Set.mem_univ _)⟩ else 1
end Split
end GlobalTheory.Mem.Col2.AdT
namespace GlobalTheory.Mem.Col2.AdT
section Cong
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Cong
end GlobalTheory.Mem.Col2.AdT
namespace GlobalTheory.Mem.Col2.AdT
variable {B : Base} {X : PreX B.toPre}
end GlobalTheory.Mem.Col2.AdT
namespace GlobalTheory.Mem.Col2.AdT
variable {B : Base} {X : PreX B.toPre}
end GlobalTheory.Mem.Col2.AdT
namespace GlobalTheory.Mem.Col2.AdT
end GlobalTheory.Mem.Col2.AdT
end


