-- Prove2me | solution 1 for GlobalTheory.theta_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:28:14.402232+00:00
-- url     : https://prove2.me/submissions/b0006a05-74f3-44e5-9c01-39f88828aea3

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_cf.hex_6e.Thm_GlobalTheory_ThetaCoord_lab_pow
import Theorems.hex_8b.hex_6f.Thm_GlobalTheory_ThetaCoord_coord_over
import Theorems.hex_37.hex_d5.Thm_GlobalTheory_ThetaCoord_relation
import Theorems.hex_7c.hex_e0.Thm_GlobalTheory_ThetaCoord_levelPoint_eq_lab
import Theorems.hex_db.hex_8f.Thm_GlobalTheory_ThetaCoord_levelBasis_pow
import Theorems.hex_81.hex_46.Thm_GlobalTheory_ThetaCoord_weilIs_levelBasis
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_ThetaCoord_pow_eq_one_iff
import Theorems.hex_05.hex_b4.Thm_GlobalTheory_ThetaCoord_exists_isThetaFamily
import Theorems.hex_1c.hex_84.Thm_GlobalTheory_ThetaCoord_relation_iff
import Theorems.hex_81.hex_cf.Thm_GlobalTheory_ThetaCoord_exists_basis_field
import Theorems.hex_5a.hex_4a.Thm_GlobalTheory_ThetaCoord_exists_unit_of_isGenSec
import Theorems.hex_d4.hex_0d.Thm_GlobalTheory_ThetaCoord_isThetaPtOver_of_subsingleton
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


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
open ThetaCoord
namespace GlobalTheory
theorem _root_.solution : Laws → ∀ (g m r N N' : ℕ), N = m ^ 2 → N' = r * m →
    (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] [Subsingleton S] [Nonempty S] (P : PolAV S) (hg : P.g = g)
      (ze : Γ((baseOver S).left, ⊤)ˣ) (lev : Level P (N' ^ 2) ze)
      (v : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ((baseOver S).left, ⊤)),
      IsThetaPt P N' (levelPoint lev hg) v →
      (∃ th t, IsGenSec P.A P.L 1 th ∧ IsThetaFamily P N m (fun a => levelPoint lev hg a ^ r ^ 2) th t) ∧
      ∀ th t, IsGenSec P.A P.L 1 th → IsThetaFamily P N m (fun a => levelPoint lev hg a ^ r ^ 2) th t →
        (∀ (c : Fin (2 * g) → ZMod (N' ^ 2))
          (τ : LB.Gen (LB.LinComb P.L (Y := (baseOver S).left) (K := Fin 1)
            (fun _ => (levelPoint lev hg c ^ N').left) (fun _ => (N : ℤ)))), τ.IsGen →
          ∃ u : Γ((baseOver S).left, ⊤)ˣ, ∀ a, IsValueAt P.A P.L N (t a) (levelPoint lev hg c ^ N') τ
            ((u * ze ^ thetaCoordExp m r a c : Γ((baseOver S).left, ⊤)ˣ) * v (thetaCoordIdx m r a c))) ∧
        ∀ a b, SecM.ofSec P.A (t a) =
          ((ze ^ thetaRelExp m r a b : Γ((baseOver S).left, ⊤)ˣ) : Γ((baseOver S).left, ⊤)) •
            SecM.ofSec P.A (t (a + m • b))) ∧
    ∀ (K : Type) [Field K] [IsAlgClosed K], Odd N' → (N' : K) ≠ 0 →
      ∀ (P : PolAV (Spec (CommRingCat.of K))) (hg : P.g = g)
        (ze : Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)ˣ) (lev : Level P (N' ^ 2) ze),
        (∀ x : baseOver _ ⟶ P.A, x ^ N = 1 ↔ ∃ a, levelPoint lev hg a ^ r ^ 2 = x) ∧
        (∀ h : baseOver _ ⟶ P.A, h ^ N' = 1 ↔ ∃ c, levelPoint lev hg c ^ N' = h) ∧
        ∀ th t, IsGenSec P.A P.L 1 th → IsThetaFamily P N m (fun a => levelPoint lev hg a ^ r ^ 2) th t →
          Submodule.span Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)
            (Set.range fun a => SecM.ofSec P.A (t a)) = ⊤ ∧
          LinearIndependent Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)
            (fun e : Fin (2 * g) → Fin m => SecM.ofSec P.A (t fun i => (e i : ℕ))) ∧
          ∀ (P' : PolAV (Spec (CommRingCat.of K))) (hg' : P'.g = g) (lev' : Level P' (N' ^ 2) ze) th' t',
            IsGenSec P'.A P'.L 1 th' → IsThetaFamily P' N m (fun a => levelPoint lev' hg' a ^ r ^ 2) th' t' →
            ∀ (F : Finset (Fin (2 * g) → ZMod (N' ^ 2)))
              (l : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)),
              ∑ a ∈ F, l a • SecM.ofSec P.A (t a) = 0 ↔ ∑ a ∈ F, l a • SecM.ofSec P'.A (t' a) = 0 := by
  intro hLaw g m r N N' hN hN'
  have hG := hLaw.globalFns
  have e : N' ^ 2 = N * r ^ 2 := by rw [hN, hN']; ring
  refine ⟨fun S _ _ _ P hg ze lev v hv => ?_, fun K _ _ ho hK => ?_⟩
  · have := P.isAb.comm
    have : Subsingleton (baseOver S).left := ‹Subsingleton S›
    have : Nonempty (baseOver S).left := ‹Nonempty S›
    have ho := hv.1
    have hu := hv.2.1
    have : NeZero (N' ^ 2) := ⟨ho.pow.pos.ne'⟩
    replace hv := isThetaPtOver_of_subsingleton P hv
    rw [levelPoint_eq_lab] at hv ⊢
    obtain ⟨th', hth', H⟩ := coord_over hG P hN hN' ho (levelBasis_pow lev hg) (ze := ze) lev.prim.pow_eq_one
      (weilIs_levelBasis lev hg) hv
    refine ⟨?_, fun th t hth ht => ⟨fun c τ hτ => ?_, relation hG hLaw.weil P hN hN' ho hu (levelBasis_pow lev hg)
      (ze := ze) lev.prim.pow_eq_one (weilIs_levelBasis lev hg) ht⟩⟩
    · have hm : IsUnit (m : Γ(S, ⊤)) :=
        isUnit_of_mul_isUnit_right (x := (r : Γ(S, ⊤))) (by rw [← Nat.cast_mul, ← hN']; exact hu)
      obtain ⟨t, ht⟩ := exists_isThetaFamily hLaw P hN (by rw [hN]; exact (Nat.odd_mul.1 (hN' ▸ ho)).2.pow)
        (by rw [hN, Nat.cast_pow]; exact hm.pow 2)
        (fun a : Fin (2 * g) → ZMod (N' ^ 2) => lab (levelBasis lev hg) a ^ r ^ 2)
        (fun a => by rw [← pow_mul, Nat.mul_comm (r ^ 2), ← e, lab_pow (levelBasis_pow lev hg)]) th'
      exact ⟨th', t, hth', ht⟩
    · obtain ⟨ρ, hρ⟩ := exists_unit_of_isGenSec hth hth'
      obtain ⟨u, hu⟩ := H th t ρ hρ ht c τ hτ
      exact ⟨ρ * u, hu⟩
  have : NeZero (N' ^ 2) := ⟨ho.pow.pos.ne'⟩
  have hm : 0 < m := (Nat.odd_mul.1 (hN' ▸ ho)).2.pos
  refine fun P hg ze lev => ⟨pow_eq_one_iff e lev hg, pow_eq_one_iff (sq N') lev hg, fun th t hth ht => ?_⟩
  obtain ⟨sp, B, hB₀, hB⟩ := exists_basis_field hLaw hN hN' ho hK hm hg lev hth ht
  refine ⟨sp, funext hB₀ ▸ B.linearIndependent, fun P' hg' lev' th' t' hth' ht' F l => ?_⟩
  obtain ⟨-, B', -, hB'⟩ := exists_basis_field hLaw hN hN' ho hK hm hg' lev' hth' ht'
  exact relation_iff B B' hB hB' F l
end GlobalTheory
