-- Prove2me | Definitions.hex_13.hex_12.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainFibFinite
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainFibFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T04:21:24.666689+00:00
-- url     : https://prove2.me/theorems/131206bf-ea9b-5572-801c-3c0273c1bd45
-- title:
--   Chain Fib Finite
-- statement:
--   Definitions and structural lemmas for Chain Fib Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/ChainFibFinite.lean

import Mathlib
import Definitions.hex_65.hex_44.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IwSemistable
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField
namespace GlobalTheory.IwLevel
def ForgetProper : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R), Irreducible ϖ → ∀ (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (w : Ideal (𝓞 D.F)) (M : HTIwRep b N w) (X₀ : Scheme.{0}) (s₀ : X₀ ⟶ Sp R) (u₀ : GlobalTheory.UPel.HT.Obj b N s₀), (∀ (S : Scheme.{0}) (s' : S ⟶ Sp R) (o : GlobalTheory.UPel.HT.Obj b N s'), ∃! f : S ⟶ X₀, f ≫ s₀ = s' ∧ Nonempty (GlobalTheory.UPel.HT.ObjMap o u₀ f)) → ∀ f : M.X ⟶ X₀, f ≫ s₀ = M.s → Nonempty (GlobalTheory.UPel.HT.ObjMap M.univ u₀ f) → IsProper f
def ChainFibFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ)
    (i : Fin D.a) (w : Ideal (𝓞 D.F)), D.a = 1 → IsPlaceOf b i w →
    ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Sp k ⟶ Sp R) (o : GlobalTheory.UPel.HT.Obj b N s),
      Finite (Quot (fun C C' : HTIw o w => Nonempty (ChainMap C C' (𝟙 _) (𝟙 _))))
end GlobalTheory.IwLevel


