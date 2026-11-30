-- Prove2me | Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:49:44.274075+00:00
-- url     : https://prove2.me/theorems/d943a29e-ba59-5e0e-9fc8-84300cfa6279
-- title:
--   Exists Global Generators
-- statement:
--   Definitions and structural lemmas for Exists Global Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
namespace GlobalTheory.ZH.GlobalGen
section Proj
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
theorem N_pos : 0 < S.N := lt_of_lt_of_le two_pos S.N_ge
instance neZero_N : NeZero S.N := ⟨(N_pos S).ne'⟩
instance neZero_rN : NeZero (S.r * S.N) := ⟨(Nat.mul_pos S.r_pos (N_pos S)).ne'⟩
def chi (a : ZMod S.N) : o := S.ζN ^ (-a).val
variable {S}
end Proj
section Bundle
open DualLattice RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  (EE : M.Lat J) {Γ : Type} (t : Γ → Ω)
abbrev dualAt (z : M.Z) : Submodule (M.O z) (J → Ω) := dotDual (M.O z) (EE.E z)
def IsSec (a : ℕ) (g : J → Ω) : Prop := ∀ z x, M.Div t x z → (fun j => g j / t x ^ a) ∈ dualAt EE z
def Spans {A : Type} (a : ℕ) (G : A → J → Ω) (z : M.Z) : Prop :=
  ∀ x, M.Div t x z → dualAt EE z ≤ Submodule.span (M.O z) (Set.range fun k j => G k j / t x ^ a)
variable {t}
end Bundle
end GlobalTheory.ZH.GlobalGen
end


