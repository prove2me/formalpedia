-- Prove2me | Definitions.hex_4f.hex_5d.Def_SQChunk074ma
-- name    : SQChunk074ma
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:00:10.178004+00:00
-- url     : https://prove2.me/theorems/4f5d73cc-8687-5851-8b1a-ca9d71c00088
-- title:
--   SQChunk074ma
-- statement:
--   SQChunk074ma is a chunk of the square-exponent development, importing only the published server module Def_SQChunk074ka. It contains the History.Reset section on sufficient load and label budgets for a host reset, with the seats_fit and Book.ready declarations, as the finer recut of the burned SQChunk074kb body (block 2 only). $$\\mathrm{mass}(G)\\le L.\\mathrm{cap}$$ The mass bound after reset is the load budget needed for subsequent assembly steps. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074ka (job 97c15bee, run432 submit).

import Definitions.hex_23.hex_e8.Def_SQChunk074ka

set_option autoImplicit false

/-! # Sufficient load and label budgets for a host reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical
variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  {unit cost b : ℕ}

theorem seats_fit (v : Cell a × q.vertex) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) (hb : 89 * B' ≤ (b : ℝ) * unit) :
    Fintype.card (Hidden q v) ≤ b ∧ Fintype.card (Live q v) ≤ b ∧ Fintype.card (Visible p q v) ≤ b := by
  have fit (n : ℕ) (hn : (n : ℝ) * u ≤ 89 * B') : n ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ hu
    have hh : (n : ℝ) * unit ≤ (b : ℝ) * unit :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)).trans (hn.trans hb)
    exact_mod_cast hh
  exact ⟨fit _ (hidden_bound q v), fit _ (live_bound p q v hw), fit _ (visible_bound p q v hw)⟩

variable {p q} [Fintype F] {m d h' e cap : ℕ} (t : Book S u e cap)
    (A : Allocation p q (t.scheme m d h')) (nav : B m → B d → B m)

local notation "Host" => Allocation.endHost (q := q)

theorem Book.ready
    (sizes : ∀ j, t.len (t.put (p.toPresentation.borderWidth j)) = p.toPresentation.borderWidth j)
    (hop : ∀ (i : q.Survivors) z,
      nav (A.host (Host i z)) (A.index (Host i z) (Host i (!z))) = A.host (Host i (!z)))
    (hs : q.rule.Simple)
    (hn : ∀ w, G.diagram.arity w = 0 → ∀ z, Transcript.sample (G.diagram.table w) z = 1)
    (tag : Charged p t.ord unit cost) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) (hm : (G.afterReset q).mass ≤ L.cap)
    (hb : 89 * B' ≤ (b : ℝ) * unit) (he : b ≤ 2 ^ e)
    (hc : overhead S e + cost * (2 ^ L.discount * b) ≤ cap) : t.Ready A nav where
  sizes := sizes
  hop := hop
  describe v := by
    obtain ⟨hi, hl, _⟩ := seats_fit p q v hu hle hw hb
    exact describe p q v (A.seat v) t.ord hs hn (hi.trans he) (hl.trans he)
  budget v := (Nat.add_le_add_left (inherited_bound p q v tag hu b hm hb) _).trans hc

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end


