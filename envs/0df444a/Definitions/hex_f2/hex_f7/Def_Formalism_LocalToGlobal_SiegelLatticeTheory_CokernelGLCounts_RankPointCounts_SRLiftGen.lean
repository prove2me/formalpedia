-- Prove2me | Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:16.402803+00:00
-- url     : https://prove2.me/theorems/f2f7fd8b-024d-4196-96fa-b7358601125e
-- title:
--   SRLift Gen
-- statement:
--   Definitions and structural lemmas for SRLift Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftGen.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.SRL
open Matrix Module
section Compl
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
end Compl
section Field
variable {k : Type*} [Field k] {n : ℕ}
end Field
section Semilocal
variable {R : Type*} [CommRing R] {n : ℕ}
def redV (m : Ideal R) (v : Fin (n + 1) → R) : Fin (n + 1) → R ⧸ m := fun i => Ideal.Quotient.mk m (v i)
def Kbar (m : Ideal R) [m.IsMaximal] (K : Submodule R (Fin (n + 1) → R)) :
    letI := Ideal.Quotient.field m; Submodule (R ⧸ m) (Fin (n + 1) → R ⧸ m) :=
  letI := Ideal.Quotient.field m
  { carrier := redV m '' (K : Set (Fin (n + 1) → R))
    add_mem' := by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, K.add_mem ha hb, by funext i; simp [redV]⟩
    zero_mem' := ⟨0, K.zero_mem, by funext i; simp [redV]⟩
    smul_mem' := by
      rintro c _ ⟨a, ha, rfl⟩
      obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨c' • a, K.smul_mem c' ha, by funext i; simp [redV]⟩ }
end Semilocal
end Formalism.L2.SG.Pf.SRL


