-- Prove2me | solution 2 for GlobalTheory.QuadTend.mem_closure_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:29:19.110628+00:00
-- url     : https://prove2.me/submissions/7e161da8-a5bf-4d8e-bf57-c5d68a046dc1

import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSublevelOfIntQuadraticGeOneStatement
import Definitions.hex_64.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeightOneValuationsControlSubgroupStatement
import Definitions.hex_3a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEvenCubicalValuesNotMemMaximalIdealPow
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.QuadTend
variable {G X : Type*} [CommGroup G] [AddCommGroup X] (κ : X → G)
variable {κ}
theorem _root_.solution (hn : ∀ a, κ (-a) = κ a)
    (hc : ∀ a a' b, κ (a + a' + b) * κ a * κ a' * κ b = κ (a + a') * κ (a + b) * κ (a' + b))
    {J : Type*} (e : J → X) (he : AddSubgroup.closure (Set.range e) = ⊤) (a : X) :
    κ a ∈ Subgroup.closure (Set.range (Sum.elim (fun i => κ (e i)) (fun p : J × J => κ (e p.1 + e p.2)))) := by
  classical
  set H := Subgroup.closure (Set.range (Sum.elim (fun i => κ (e i)) (fun p : J × J => κ (e p.1 + e p.2)))) with hH
  have gen : ∀ (P : X → Prop), P 0 → (∀ x y, P x → P y → P (x + y)) → (∀ x, P x → P (-x)) →
      (∀ j, P (e j)) → ∀ x, P x := by
    intro P p0 padd pneg pe x
    let S : AddSubgroup X :=
      { carrier := {x | P x}, zero_mem' := p0, add_mem' := fun {x y} hx hy => padd x y hx hy,
        neg_mem' := fun {x} hx => pneg x hx }
    have hle : AddSubgroup.closure (Set.range e) ≤ S :=
      (AddSubgroup.closure_le S).2 (by rintro _ ⟨j, rfl⟩; exact pe j)
    rw [he] at hle
    exact hle (AddSubgroup.mem_top x)
  have h0 : κ 0 = 1 := by
    have h := hc 0 0 0
    simp only [add_zero] at h
    exact mul_left_cancel (h.trans (_root_.mul_one _).symm)
  have hmemE : ∀ j, κ (e j) ∈ H := fun j => Subgroup.subset_closure ⟨Sum.inl j, rfl⟩
  have hmemEE : ∀ i j, κ (e i + e j) ∈ H := fun i j => Subgroup.subset_closure ⟨Sum.inr (i, j), rfl⟩
  let B : X → X → G := fun a b => κ (a + b) / (κ a * κ b)
  have hbil : ∀ a a' b, B (a + a') b = B a b * B a' b := by
    intro a a' b
    simp only [B]
    rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
    calc κ (a + a' + b) * (κ a * κ b * (κ a' * κ b))
        = (κ (a + a' + b) * κ a * κ a' * κ b) * κ b := by ac_rfl
      _ = (κ (a + a') * κ (a + b) * κ (a' + b)) * κ b := by rw [hc]
      _ = κ (a + b) * κ (a' + b) * (κ (a + a') * κ b) := by ac_rfl
  have hsymm : ∀ a b, B a b = B b a := by
    intro a b; simp only [B, add_comm a b, _root_.mul_comm (κ a)]
  have hB0 : ∀ a, B a 0 = 1 := by intro a; simp [B, h0]
  have hbil2 : ∀ a b b', B a (b + b') = B a b * B a b' := by
    intro a b b'; rw [hsymm, hbil, hsymm b, hsymm b']
  have hneg2 : ∀ a b, B a (-b) = (B a b)⁻¹ := by
    intro a b
    have := hbil2 a b (-b)
    rw [add_neg_cancel, hB0] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have step1 : ∀ i b, B (e i) b ∈ H := by
    intro i
    refine gen (fun b => B (e i) b ∈ H) (by simp only [hB0]; exact H.one_mem) ?_ ?_ ?_
    · intro x y hx hy; rw [hbil2]; exact H.mul_mem hx hy
    · intro x hx; rw [hneg2]; exact H.inv_mem hx
    · intro j; exact H.div_mem (hmemEE i j) (H.mul_mem (hmemE i) (hmemE j))
  have step2 : ∀ a b, B a b ∈ H := by
    intro a b
    refine gen (fun a => B a b ∈ H) (by rw [hsymm, hB0]; exact H.one_mem) ?_ ?_ (fun j => step1 j b) a
    · intro x y hx hy; rw [hbil]; exact H.mul_mem hx hy
    · intro x hx; rw [hsymm, hneg2, hsymm]; exact H.inv_mem hx
  refine gen (fun a => κ a ∈ H) (by rw [h0]; exact H.one_mem) ?_ ?_ hmemE a
  · intro x y hx hy
    have : κ (x + y) = B x y * (κ x * κ y) := by simp only [B, div_mul_cancel]
    rw [this]; exact H.mul_mem (step2 x y) (H.mul_mem hx hy)
  · intro x hx; rw [hn]; exact hx
