-- Prove2me | solution 1 for UpperTheory.V.Loc.Tor.Good.chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:22.027677+00:00
-- url     : https://prove2.me/submissions/62a32104-ab84-4fdd-870b-2d088028dad9

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Theorems.hex_d0.hex_50.Thm_UpperTheory_V_Loc_Tor_ch_apply
import Theorems.hex_c3.hex_55.Thm_UpperTheory_V_Loc_algebraMap_cycA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {l : ℕ} [Fact l.Prime]
variable {E : Type} [Field E] [Algebra ℚ_[l] E] [Algebra ℤ_[l] E]
variable {B : Type} [CommRing B] [Algebra E B] [TopologicalSpace B]
namespace UpperTheory.V.Loc
namespace Tor.Good
theorem _root_.solution [Algebra ℚ_[l] B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] E]
    [IsScalarTower ℚ_[l] E B] {η : GQ l →* ℤˣ} {T : Tor η B} {π : B →ₐ[E] E} {Ψ : GQ l →* Eˣ} (hT : T.Good π Ψ)
    {H : Subgroup (GQ l)} {e : ℕ} (hD : TriDat η Ψ H e) :
    Chars H.subtype π e (Ψ.comp H.subtype) (T.ch H hD.ηH) where
  e_pos := hD.e_pos
  cont i := (hT.cont i).comp continuous_subtype_val
  ine g hg i := by
    apply Units.ext
    rw [Tor.ch_apply, hT.ine g hg, hD.ΨH g g.2 hg, ← algebraMap_cycA (E := E) (B := B), zpow_mul, zpow_natCast, ← map_pow (Units.map _),
      ← map_zpow (Units.map (algebraMap E B : E →* B))]
    rfl
  red g i := hT.red g i
  wt g hg := hD.ΨH g g.2 hg
end Tor.Good
end UpperTheory.V.Loc
