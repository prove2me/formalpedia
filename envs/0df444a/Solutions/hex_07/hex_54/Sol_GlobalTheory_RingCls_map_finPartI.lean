-- Prove2me | solution 1 for GlobalTheory.RingCls.map_finPartI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:19.527057+00:00
-- url     : https://prove2.me/submissions/a344117d-50b6-4f31-971c-9d403036a169

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E : Type} [Field E] [NumberField E]
variable {B : Type} [CommGroup B]
namespace GlobalTheory.RingCls
theorem _root_.solution [IsTotallyComplex E] [Finite B] (ψ : Ideles E →* B) (a : Ideles E) :
    ψ (finPartI E a) = ψ a := by
  have hm : 0 < Nat.card B := Nat.card_pos
  have h2 : ∀ w : InfinitePlace E, ∃ y : w.Completion, y ^ Nat.card B = (a : AdeleRing (𝓞 E) E).1 w := fun w => by
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e ((a : AdeleRing (𝓞 E) E).1 w)) hm
    exact ⟨e.symm z, e.injective (by rw [map_pow, e.apply_symm_apply, hz])⟩
  choose y hy using h2
  let b : AdeleRing (𝓞 E) E := (y, 1)
  have hb : b ^ Nat.card B * (finPartI E a : AdeleRing (𝓞 E) E) = a :=
    Prod.ext (funext fun w => (mul_one _).trans (hy w)) (by
      show (1 : FiniteAdeleRing (𝓞 E) E) ^ Nat.card B * (a : AdeleRing (𝓞 E) E).2 = _
      rw [one_pow, one_mul])
  obtain ⟨u, hu⟩ : IsUnit b := (isUnit_pow_iff hm.ne').1 (isUnit_of_mul_isUnit_left (hb ▸ a.isUnit))
  have e : u ^ Nat.card B * finPartI E a = a := Units.ext (by rw [Units.val_mul, Units.val_pow_eq_pow_val, hu, hb])
  conv_rhs => rw [← e, map_mul, map_pow, pow_card_eq_one', one_mul]
end GlobalTheory.RingCls
