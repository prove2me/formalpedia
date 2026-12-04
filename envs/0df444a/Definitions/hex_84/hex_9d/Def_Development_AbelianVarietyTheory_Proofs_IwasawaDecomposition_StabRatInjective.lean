-- Prove2me | Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabRatInjective
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabRatInjective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:01.20753+00:00
-- url     : https://prove2.me/theorems/849def6e-22ad-5f99-af53-18da7365c10e
-- title:
--   Stab Rat Injective
-- statement:
--   Definitions and structural lemmas for Stab Rat Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StabRatInjective.lean

import Mathlib
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToLevelOfDvdTrueDGam
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
namespace GlobalTheory.Mem.R3.GamDvd
attribute [local instance] starE
section Stab
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (Λ : LevFam X.E X.K n SG)
def stabRat (d : DecoSet X.E n ST SG) : MulAction.stabilizer (FormG Λ) d →* autO d.1.N where
  toFun g := ⟨(g.1.1 : Sp X.E n ≃ₗ[X.E] Sp X.E n), g.1.1.2,
    congrArg (fun e : DecoSet X.E n ST SG => e.1.N) ((MulAction.mem_stabilizer_iff).1 g.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
end Stab
section Fam
variable {B : Base} {px : PreX B.toPre} (I : TC B px) (hX : B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc B px → B.LL))
  (tr : TrI B px)
end Fam
end GlobalTheory.Mem.R3.GamDvd


