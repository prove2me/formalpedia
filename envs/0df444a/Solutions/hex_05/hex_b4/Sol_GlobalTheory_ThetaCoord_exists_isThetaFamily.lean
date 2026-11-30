-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.exists_isThetaFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:24.680611+00:00
-- url     : https://prove2.me/submissions/ec2a1cfa-c418-4afe-a9d1-2d170154088e

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_21.hex_c1.Thm_GlobalTheory_GlobalLift_exists_symLift_pull
import Theorems.hex_e5.hex_04.Thm_GlobalTheory_ThetaPtExist_exists_isTwistPull
import Theorems.hex_d3.hex_0b.Thm_GlobalTheory_VVRank_exists_gen_pullTo
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (hLaw : Laws) [IsLocallyNoetherian S] [Subsingleton T.left] [Nonempty T.left]
    (P : PolAV S) {m N : ℕ} (hN : N = m ^ 2) (ho : Odd N) (hu : IsUnit (N : Γ(S, ⊤))) {I : Type}
    (x : I → (T ⟶ P.A)) (hx : ∀ i, x i ^ N = 1) (th : LB.Sec (LPow P.A P.L 1 T)) :
    ∃ t, IsThetaFamily P N m x th t := by
  obtain ⟨p⟩ := ‹Nonempty T.left›
  have H := hLaw.mulPull S P m
  rw [← Nat.cast_pow, ← hN] at H
  obtain ⟨α₀, hα₀⟩ := H
  obtain ⟨α, hα, -⟩ := exists_gen_pullTo (φ' := ![(snd T P.A).left, (snd T P.A ^ m).left]) α₀ hα₀
    (snd T P.A).left (fun k => by
      fin_cases k
      · exact Category.comp_id _
      · change (snd T P.A).left ≫ (mulA P.A m).left = (snd T P.A ^ m).left
        rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id])
  obtain ⟨s₁, hs₁⟩ := exists_isTwistPull P.A (ψ := mulT P.A T m) (hm := lift_snd _ _) (b := 1) P.isLB hα th
  have hU : ∀ i, ∃ θ : ThetaGrp P.A P.L N T, SymLift P.A P.L N N (x i) θ := fun i => by
    obtain ⟨V, hV, θ, hθ⟩ := (hLaw.symLift S P N ho hu T (x i) (hx i)).1 p
    obtain ⟨h, e⟩ := exists_section hV
    obtain ⟨θ', H'⟩ := exists_symLift_pull P.isLB h hθ
    rw [← Category.assoc, e, Category.id_comp] at H'
    exact ⟨θ', H'⟩
  choose U hU using hU
  choose t ht using fun i => (exists_isTwistPull P.A P.isLB (U i).isGen s₁ : ∃ y, IsActOf P.A P.L (N : ℤ) (U i) s₁ y)
  exact ⟨t, s₁, α, U, hα, hs₁, hU, ht⟩
end GlobalTheory.ThetaCoord
