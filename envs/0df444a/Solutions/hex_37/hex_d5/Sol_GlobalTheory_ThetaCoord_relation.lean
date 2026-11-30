-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:04:29.462529+00:00
-- url     : https://prove2.me/submissions/56f9b0c9-7637-4d86-8765-fd9f1405300c

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_ThetaCoord_lab_add
import Theorems.hex_4e.hex_3e.Thm_GlobalTheory_ThetaCoord_lab_nsmul
import Theorems.hex_cf.hex_6e.Thm_GlobalTheory_ThetaCoord_lab_pow
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_ThetaCoord_pow_val_mul
import Theorems.hex_79.hex_fa.Thm_GlobalTheory_ThetaCoord_weilIs_lab
import Theorems.hex_8c.hex_3e.Thm_GlobalTheory_ThetaCoord_isActOf_self
import Theorems.hex_56.hex_73.Thm_GlobalTheory_ThetaCoord_ofSec_act_act
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_exists_gen_negLB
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
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution [IsLocallyNoetherian S] (hG : GlobalFnsSt) (hWe : WeilSt) (P : PolAV S) {g m r N N' : ℕ}
    (hN : N = m ^ 2) (hN' : N' = r * m) (ho : Odd N') (hu : IsUnit (N' : Γ(T.left, ⊤)))
    {pt : Fin (2 * g) → (T ⟶ P.A)} (h : ∀ i, pt i ^ (N' ^ 2) = 1) {ze : Γ(T.left, ⊤)ˣ} (hze : ze ^ (N' ^ 2) = 1)
    (hp : ∀ i j, WeilIs P.A P.L (N' ^ 2 : ℕ) (pt i) (pt j) (ze ^ stdSymp g i j)) {th t}
    (H : IsThetaFamily P N m (fun a : Fin (2 * g) → ZMod (N' ^ 2) => lab pt a ^ r ^ 2) th t)
    (a b : Fin (2 * g) → ZMod (N' ^ 2)) :
    SecM.ofSec P.A (t a) =
      ((ze ^ thetaRelExp m r a b : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)) • SecM.ofSec P.A (t (a + m • b)) := by
  have := P.isAb.comm
  have : NeZero (N' ^ 2) := ⟨ho.pow.pos.ne'⟩
  obtain ⟨s, α, U, hα, hs, hU, ht⟩ := H
  have e : N * r ^ 2 = N' ^ 2 := by rw [hN, hN']; ring
  have hoN : Odd N := by rw [hN]; exact (Nat.odd_mul.1 (hN' ▸ ho)).2.pow
  have hc := weilIs_lab hG P h hze hp
    (fun a b => ((hWe S P _ T).1 _ _ (lab_pow h a) (lab_pow h b)).exists) a ((r ^ 2 * m) • b)
  have e₁ : lab pt ((r ^ 2 * m) • b) = lab pt (m • b) ^ r ^ 2 := by rw [mul_smul, lab_nsmul h]
  have hm : (lab pt (m • b) ^ r ^ 2) ^ m = 1 := by
    rw [lab_nsmul h, ← pow_mul, ← pow_mul, show m * (r ^ 2 * m) = N' ^ 2 by rw [hN']; ring, lab_pow h]
  have hy : (lab pt (m • b) ^ r ^ 2) ^ N = 1 := by rw [hN, sq m, pow_mul, hm, one_pow]
  rw [e₁] at hc
  have hc' := ((hWe S P N T).2.2.2 (r ^ 2) (lab pt a) _ _ (by rw [e, Nat.cast_pow]; exact hu.pow 2)
    (by rw [e, lab_pow h]) hy).1 (by rw [← Nat.cast_mul, e]; exact hc)
  obtain ⟨ν, hν⟩ := exists_gen_negLB hG S P 1 T
  rw [thetaRelExp, pow_val_mul hze, ← hN]
  exact ofSec_act_act hG P.isAb P.isLB hoN hy (hU a) (hU (m • b))
    (by rw [← mul_pow, ← lab_add h, add_comm]; exact hU _) hc'
    (isActOf_self hG P.isAb P.isLB hoN hν hα hs hm hy (hU (m • b))) (ht a) (ht _)
end GlobalTheory.ThetaCoord
