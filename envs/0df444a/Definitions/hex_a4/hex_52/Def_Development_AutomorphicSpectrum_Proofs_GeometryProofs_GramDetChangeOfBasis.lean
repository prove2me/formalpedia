-- Prove2me | Definitions.hex_a4.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetChangeOfBasis
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetChangeOfBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:42.566157+00:00
-- url     : https://prove2.me/theorems/a4528dee-8328-5ea2-ad18-1eda2ae6d7ff
-- title:
--   Gram Det Change Of Basis
-- statement:
--   Definitions and structural lemmas for Gram Det Change Of Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GramDetChangeOfBasis.lean

import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchB.GramQuot
variable {V : Type} [AddCommGroup V] [Module ℂ V]
noncomputable def blockMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (s : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i l =>
    Fin.lastCases (motive := fun _ => ℂ)
      (Fin.lastCases (motive := fun _ => ℂ) s d l)
      (fun j => Fin.lastCases (motive := fun _ => ℂ) 0 (C j) l) i
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchB.GramQuot


