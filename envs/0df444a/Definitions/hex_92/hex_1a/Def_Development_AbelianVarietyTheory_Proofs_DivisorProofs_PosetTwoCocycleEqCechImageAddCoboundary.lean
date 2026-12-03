-- Prove2me | Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetTwoCocycleEqCechImageAddCoboundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetTwoCocycleEqCechImageAddCoboundary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:04:03.10284+00:00
-- url     : https://prove2.me/theorems/921a56c0-cad2-5947-a69f-5dd26eca9c5d
-- title:
--   Poset Two Cocycle Eq Cech Image Add Coboundary
-- statement:
--   Definitions and structural lemmas for Poset Two Cocycle Eq Cech Image Add Coboundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosetTwoCocycleEqCechImageAddCoboundary.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CechPoset
namespace CechPosetH2Surjective
variable {κ : Type} [LinearOrder κ] {R : Type} [CommRing R] {F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R}
def wv (w : C2 F) (a b d : (NE κ)ᵒᵖ) : F.obj d :=
  if h : sub a ⊆ sub b ∧ sub b ⊆ sub d then w a b d (homOf h.1) (homOf h.2) else 0
abbrev pt (i : κ) : (NE κ)ᵒᵖ := ne {i} (Finset.singleton_nonempty i)
abbrev pa (i j : κ) : (NE κ)ᵒᵖ := ne {i, j} (Finset.insert_nonempty _ _)
def u (w : C2 F) (i j : κ) (x : (NE κ)ᵒᵖ) : F.obj x := wv w (pt i) (pa i j) x - wv w (pt j) (pa i j) x
def V (w : C2 F) (i j k : κ) (x : (NE κ)ᵒᵖ) : F.obj x := u w i j x - u w i k x + u w j k x
def fc (w : C2 F) : C1 F := fun a b _ => wv w (pt (mn a)) a b - u w (mn a) (mn b) b
def mid3 (t : Finset κ) (h : t.card = 2 + 1) : κ :=
  (t.erase (t.min' (Finset.card_pos.1 (by omega)))).min'
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), h]; omega))
def yc (w : C2 F) : CC F 2 := fun t =>
  -V w (t.1.max' (card_nonempty t)) (mid3 t.1 t.2) (t.1.min' (card_nonempty t)) (ne t.1 (card_nonempty t))
end CechPosetH2Surjective
end GlobalTheory.CechPoset


