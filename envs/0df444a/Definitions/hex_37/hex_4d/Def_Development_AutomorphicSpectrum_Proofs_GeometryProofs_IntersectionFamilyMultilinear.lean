-- Prove2me | Definitions.hex_37.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyMultilinear
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyMultilinear
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T18:38:47.665417+00:00
-- url     : https://prove2.me/theorems/374d2495-f3a1-5fb8-97d6-5180cf9c2620
-- title:
--   Intersection Family Multilinear
-- statement:
--   Definitions and structural lemmas for Intersection Family Multilinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyMultilinear.lean

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyFlatHermStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat.SumRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
noncomputable def tens : (N : ℕ) → (Fin N → HermLine ι) → HermLine ι
  | 0, _ => HermLine.ofWeight (fun _ => 0) (fun _ _ _ => rfl)
  | N + 1, x => (tens N (fun i => x i.castSucc)).tensor (x (Fin.last N))
end GlobalTheory.CompanionTheory.Ar.Flat.SumRoots


