-- Prove2me | Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T09:56:09.970524+00:00
-- url     : https://prove2.me/theorems/d87a77c0-01b9-5d8d-9044-04d31a35c423
-- title:
--   Rig Ext Map Rel Frob Comp Rig Of Omega
-- statement:
--   Definitions and structural lemmas for Rig Ext Map Rel Frob Comp Rig Of Omega, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
namespace GlobalTheory
namespace PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R A : Type} [CommRing R] [CommRing A]
variable [Bialgebra R A]
variable [IsCocomm R A]
end PDiv
namespace PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
section Naturality
variable (h' : (p : S) = 0) {σ : R →+* S} {G' : PDivGroup p S} (s : SemiHom σ G' G)
variable {H : PDivGroup p R}
variable (G) [Algebra R S]
end Naturality
variable (G)
section Perfect
variable {k : Type} [Field k] [CharP k p]
end Perfect
end PDivGroup
end GlobalTheory


