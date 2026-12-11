-- Prove2me | Definitions.hex_23.hex_e8.Def_SQChunk074ka
-- name    : SQChunk074ka
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:46:52.741639+00:00
-- url     : https://prove2.me/theorems/23e884f5-471a-5642-8497-d31ae75f4c6f
-- title:
--   SQChunk074ka
-- statement:
--   SQChunk074ka is the first chunk of the SQ074 recut, importing only the published Def_SQChunk073e module. It contains the first two blocks of the former 074ha body (reset-attachment write-net and budget-label units), the burned monolith having been split at section and declaration boundaries into finer fresh chunks for server-feasible verification.

import Definitions.hex_36.hex_11.Def_SQChunk073e

set_option autoImplicit false
/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Attachment.WriteNet -/

/-! # Passing the budget for old labels through a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring Packing Finset
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

local notation "Q" => G.afterReset q

theorem footprint_reset :
    push q.owner (fun t => (G.footprint t : ℝ)) v ≤ (Q).footprint v.swap := by
  let f := Prod.swap ∘ q.owner
  have he : push q.owner (fun t => (G.footprint t : ℝ)) v =
      push f (fun t => (G.footprint t : ℝ)) v.swap := by
    apply sum_congr rfl
    intro i _
    simp [f]
  have ext : push f (fun t => (G.tetherLoad t : ℝ)) v.swap = (Q).tetherLoad v.swap := by
    unfold HostNet.tetherLoad
    erw [← exterior_comp, port_load]
  have past : push f (fun t => (G.past t + degree G.pair t * u : ℕ)) v.swap =
      (Q).past v.swap := by
    change _ = (G.carried f v.swap : ℝ)
    simp only [HostNet.carried, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push]
  have add : push f (fun t => (G.footprint t : ℝ)) v.swap =
      push f (fun t => (G.past t + degree G.pair t * u : ℕ)) v.swap +
        push f (fun t => (G.tetherLoad t : ℝ)) v.swap := by
    unfold push
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · simp only [HostNet.footprint, Nat.cast_add]; exact add_right_comm _ _ _
    · exact (add_zero _).symm
  rw [he, add, ext, past]
  simp only [HostNet.footprint, Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)

def Charged (o : B S.ℓ ≃ B S.ℓ) (unit cost : ℕ) :=
  ∀ t : G.V × Cell h, 0 < G.tetherLoad t + degree G.pair t * u →
    Dense.used (o ((r (p.host t.1)).2 (p.block t.2))).val * unit ≤ cost * G.footprint t

variable {o : B S.ℓ ≃ B S.ℓ} {unit cost : ℕ}

theorem inherited_charge (tag : Charged p o unit cost) (hu : 0 < unit) :
    inherited p q v o * unit ≤ cost * (Q).footprint v.swap := by
  let c : ℝ := (cost : ℝ) / unit
  have hc : 0 ≤ c := by unfold c; positivity
  have hu' : (0 : ℝ) < unit := Nat.cast_pos.mpr hu
  let mass (t : G.V × Cell h) := c * (G.footprint t : ℝ)
  have hh := inherited_le p q v o mass (fun t => mul_nonneg hc (Nat.cast_nonneg _)) (by
    intro w hw
    let t := G.units.place w
    have ht := tag t (G.arity_active w hw)
    rw [oldLabel, p.vertex_eq]
    change (Dense.used (o ((r (p.host t.1)).2 (p.block t.2))).val : ℝ) ≤
      (cost : ℝ) / unit * G.footprint t
    rw [div_mul_eq_mul_div, le_div_iff₀ hu']
    exact_mod_cast ht)
  have hm : push q.owner mass v ≤ c * (Q).footprint v.swap := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (footprint_reset q v) hc)
    have ee := push_div q.owner (fun t => (G.footprint t : ℝ)) c⁻¹ v
    simp only [div_inv_eq_mul, mul_comm _ c] at ee
    exact ee.le
  have hh := hh.trans hm
  rw [show c = (cost : ℝ) / unit from rfl, div_mul_eq_mul_div, le_div_iff₀ hu'] at hh
  exact_mod_cast hh

theorem inherited_bound (tag : Charged p o unit cost) (hu : 0 < unit) (b : ℕ)
    (hm : (Q).mass ≤ L.cap) (hl : 89 * B' ≤ (b : ℝ) * unit) :
    inherited p q v o ≤ cost * (2 ^ L.discount * b) := by
  have hp : (Q).footprint v.swap ≤ 2 ^ L.discount * b * unit := by
    have hload := (G.reset_load q v.2 v.1).trans hl
    have he := ((Q).footprint_le hm v.swap).trans (mul_le_mul_of_nonneg_left hload (by positivity))
    rw [← mul_assoc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (inherited_charge p q v tag hu).trans (Nat.mul_le_mul_left _ hp)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Charging an emitted reset label to the next occurrence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Book.Ready
open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W' : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D}
  {m d h' e cap : ℕ} {b : Book S u e cap}
  {A : Allocation p q (b.scheme m d h')} {nav : B m → B d → B m} (H : b.Ready A nav)
  {unit cost : ℕ}

theorem charged (tag : Charged p b.ord unit cost) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) :
    Charged H.posting (Post.order d e b.d cap) unit (cost + (Post.headerFmt d e b.d).width + overhead S e) := by
  intro w active
  let Q := G.afterReset q
  let W := (Post.headerFmt d e b.d).width + overhead S e
  have hf := Q.active_floor (H.posting.toPresentation.contacts (H.floor hw)) w active
  have hl := H.stored w.swap
  have hi := inherited_charge p q w.swap tag hu
  have hh : W * unit ≤ W * Q.footprint w := Nat.mul_le_mul_left W (hle.trans hf)
  calc
    _ ≤ (W + inherited p q w.swap b.ord) * unit := Nat.mul_le_mul_right _ hl
    _ ≤ W * Q.footprint w + cost * Q.footprint w := by rw [Nat.add_mul]; exact Nat.add_le_add hh hi
    _ = _ := by rw [← Nat.add_mul, Nat.add_comm W, Nat.add_assoc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Book.Ready
end


