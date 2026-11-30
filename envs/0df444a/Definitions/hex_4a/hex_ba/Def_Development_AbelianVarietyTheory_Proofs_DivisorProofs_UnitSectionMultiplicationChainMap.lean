-- Prove2me | Definitions.hex_4a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionMultiplicationChainMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionMultiplicationChainMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:42:19.9658+00:00
-- url     : https://prove2.me/theorems/4aba58b2-b233-4b97-8b19-f417b492b5f3
-- title:
--   Unit Section Multiplication Chain Map
-- statement:
--   Definitions and structural lemmas for Unit Section Multiplication Chain Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitSectionMultiplicationChainMap.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC.UnitMul
open ClsSpec
variable {R : Type} [CommRing R]
variable {q : ℕ} [NeZero q] {i k : ℤ} (μ : Pair (res _ (tw q 0)) (res _ (tw q i)) (res _ (tw q k)))
  {D : Cx (ZMod q)} (ι : D ⟶ res _ (tw q i))
def Good (s : ℤ) {U : Scheme.{0}} (b : Sec (D.X s) U) (c : Sec ((res _ (tw q k)).X s) U) : Prop :=
  ∀ (V : Scheme.{0}) (g : V ⟶ U), (∀ ζ : Prim q Γ(V, ⊤),
    Sec.res g c = μ.mul V 0 s s (zero_add s) (resGen 0 ζ) (Sec.map (ι.f s) (Sec.res g b))) ∧
    (Sec.map (ι.f s) (Sec.res g b) = 0 → Sec.res g c = 0)
end GlobalTheory.EtC.UnitMul
namespace GlobalTheory.EtC.UnitMul
open ClsSpec
variable {R : Type} [CommRing R]
variable {q : ℕ} [NeZero q] {i k : ℤ} (μ : Pair (res _ (tw q 0)) (res _ (tw q i)) (res _ (tw q k)))
  {D : Cx (ZMod q)} (ι : D ⟶ res _ (tw q i))
end GlobalTheory.EtC.UnitMul


