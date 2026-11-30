-- Prove2me | Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:54:43.38071+00:00
-- url     : https://prove2.me/theorems/a6f8297d-4999-52af-88e7-3defc99fc375
-- title:
--   Map Eq Of Prod Eq
-- statement:
--   Definitions and structural lemmas for Map Eq Of Prod Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.RepresentationBoundsCohomology
open Matrix Polynomial Formalism.RepresentationBoundsCohomology.ringDataObjects
section GlobalTheory
variable (r t : ℕ)
def blkG (a : Fin (r + t)) : Fin (t + 1) :=
  if _h : (a : ℕ) < r then 0 else ⟨(a : ℕ) - r + 1, by have := a.2; omega⟩
variable (K : Type) [CommRing K]
def eG : (Fin (r + t) → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K)) :=
  (LinearEquiv.funCongrLeft K K finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin t) K K)
variable {r t K}
end GlobalTheory
section Pts
variable {O Y : Type} [CommRing O] [IsDomain O] (t : ℕ) (P : Y → O[X])
end Pts
section EE
variable {A : Type} [CommRing A] {d : Type} [Fintype d] [DecidableEq d]
end EE
section Gen2
variable {r t : ℕ} {A : Type} [CommRing A]
end Gen2
end Formalism.MainNotions.N.RepresentationBoundsCohomology
end


