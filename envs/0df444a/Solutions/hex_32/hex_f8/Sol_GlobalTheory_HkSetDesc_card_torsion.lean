-- Prove2me | solution 1 for GlobalTheory.HkSetDesc.card_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:05.033688+00:00
-- url     : https://prove2.me/submissions/8bc1c18f-5910-497c-9933-79aee27eae5e

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeSetDescends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory GlobalTheory.HkSetDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.HkSetDesc
theorem _root_.solution {D : Datum H} {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q}
    {e : ℕ → Q → Q → kˣ → Prop} (I : TateIso D k Q act e) {n : ℕ} (hn : 0 < n) :
    Nat.card {x : Q // x ^ n = 1} = (nsmulAddMonoidHom (α := D.La) n).range.index := by
  have h1 : ∀ a : D.La, I.ev n a = 1 ↔ a ∈ (nsmulAddMonoidHom (α := D.La) n).range := by
    intro a
    rw [I.ker n hn a, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, rfl⟩
  let φ : D.La →+ Additive Q :=
    { toFun := fun a => Additive.ofMul (I.ev n a)
      map_zero' := by
        show Additive.ofMul (I.ev n 0) = Additive.ofMul 1
        rw [(h1 0).2 (zero_mem _)]
      map_add' := fun a b => by
        show Additive.ofMul (I.ev n (a + b)) = Additive.ofMul (I.ev n a * I.ev n b)
        rw [I.add] }
  have hker : φ.ker = (nsmulAddMonoidHom (α := D.La) n).range := by
    ext a
    rw [AddMonoidHom.mem_ker, ← h1]
    exact ofMul_eq_zero
  let σ : {x : Q // x ^ n = 1} ≃ φ.range :=
    { toFun := fun x => ⟨Additive.ofMul x.1, by
        obtain ⟨a, ha⟩ := (I.onto n hn x.1).1 x.2
        exact ⟨a, by show Additive.ofMul (I.ev n a) = Additive.ofMul x.1; rw [ha]⟩⟩
      invFun := fun y => ⟨Additive.toMul y.1, by
        obtain ⟨a, ha⟩ := y.2
        rw [← ha]
        exact (I.onto n hn _).2 ⟨a, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr σ, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hker,
    AddSubgroup.index_eq_card]
end GlobalTheory.HkSetDesc
