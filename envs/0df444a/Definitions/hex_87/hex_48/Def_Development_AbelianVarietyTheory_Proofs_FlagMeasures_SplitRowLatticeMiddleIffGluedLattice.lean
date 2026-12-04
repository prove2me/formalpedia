-- Prove2me | Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:03:59.789365+00:00
-- url     : https://prove2.me/theorems/87488f59-d372-57da-9dd8-f9fac4b5ccd8
-- title:
--   Split Row Lattice Middle Iff Glued Lattice
-- statement:
--   Definitions and structural lemmas for Split Row Lattice Middle Iff Glued Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Ideals
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def StarStable (I : FractionalIdeal (𝓞 K)⁰ K) : Prop := ∀ x ∈ I, star x ∈ I
end Ideals
section Space
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
def sumS (A : Fin r → FractionalIdeal (𝓞 K)⁰ K) (e : Fin r → V) : Submodule (𝓞 K) V :=
  Submodule.span (𝓞 K) {y | ∃ (a : Fin r) (x : K), x ∈ A a ∧ y = x • e a}
structure IsHypFrame (h : V →ₗ⋆[K] V →ₗ[K] K) (e f : Fin r → V) : Prop where
  symm : h.IsSymm
  ee : ∀ a b, h (e a) (e b) = 0
  ff : ∀ a b, h (f a) (f b) = 0
  ef : ∀ a b, h (e a) (f b) = if a = b then 1 else 0
def Mid (h : V →ₗ⋆[K] V →ₗ[K] K) (e f : Fin r → V) (v : V) : Prop := ∀ a, h (e a) v = 0 ∧ h (f a) v = 0
def mid (h : V →ₗ⋆[K] V →ₗ[K] K) (e f : Fin r → V) (v : V) : V :=
  v - ∑ a, h (f a) v • e a - ∑ a, h (e a) v • f a
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
end Space
section Record
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
abbrev idB (a : Fin D.R.rS) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E := ddS D ^ ((D.R.rS : ℤ) - (a : ℕ))
abbrev idA (a : Fin D.R.rS) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E := ddS D ^ (-((D.R.rS : ℤ) - (a : ℕ)))
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
end Record
end GlobalTheory.LoopC.RowGlue
end


