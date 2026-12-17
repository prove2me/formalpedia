-- Prove2me | Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:57:51.431459+00:00
-- url     : https://prove2.me/theorems/28a64b69-15eb-508a-b295-730e3e98b290
-- title:
--   Sp Map Res Map
-- statement:
--   Definitions and structural lemmas for Sp Map Res Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpMapResMap.lean

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagGen
def resMap {A : Type} [CommRing A] (x : Sp A) : A →+* (Sp A).residueField x :=
  (Spec.preimage ((Sp A).fromSpecResidueField x)).hom
abbrev Low (m : ℕ) : Type := {q : Fin m × Fin m // q.1 < q.2}
def uni {R : Type} [CommRing R] {m : ℕ} (s : Low m → R) (j i : Fin m) : R :=
  if h : i < j then s ⟨(i, j), h⟩ else if j = i then 1 else 0
end GlobalTheory.FlagGen


