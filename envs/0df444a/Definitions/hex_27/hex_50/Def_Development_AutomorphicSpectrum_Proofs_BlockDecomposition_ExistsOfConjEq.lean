-- Prove2me | Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:37:57.80225+00:00
-- url     : https://prove2.me/theorems/27502a33-2c3f-59cf-82f8-987ad895dc97
-- title:
--   Exists Of Conj Eq
-- statement:
--   Definitions and structural lemmas for Exists Of Conj Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfConjEq.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Theorems.hex_c7.hex_62.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_frame_embedding_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Formalism.UG Sa2 Matrix
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
section Group
variable {S : Type} [CommRing S] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {c : S →+* S} {J : Matrix m m S} {K : Matrix n n S} {a : S} {V : Matrix m n S} {P : Matrix n m S}
def uHom (h : IsFrame c J K a V P) : UJ c K →* UJ c J where
  toFun g := ⟨Units.map (embHom h.pv) g.1, frame_embedding_unitary h g.2⟩
  map_one' := Subtype.ext (map_one (Units.map (embHom h.pv)))
  map_mul' g g' := Subtype.ext (map_mul (Units.map (embHom h.pv)) g.1 g'.1)
end Group
section Basis
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
end Basis
section Frame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
def rowJ (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (v : Fin M → E) (j : Fin M) : E :=
  ∑ i, σ (v i) * J i j
end Frame
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
end


