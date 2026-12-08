-- Prove2me | Definitions.hex_24.hex_5e.Def_TCS500_Target_6748
-- name    : TCS500_Target_6748
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T18:00:50.213478+00:00
-- url     : https://prove2.me/theorems/245ea6a3-52df-5ec2-bdf6-e3bdb9d454c8
-- title:
--   Delta-matroid constraints on graph edges · formal model (TCS-6748)
-- statement:
--   Formal definitions for the TCS-6748 problem on Delta-matroid constraints on graph edges. The named proposition is the target of the corresponding public TCS500 theorem.
-- source:
--   TCS-6748. TCS500 Atlas. https://vaclavrozhon.github.io/atlas/#TCS-6748

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

set_option autoImplicit true

namespace TCS500.Full.D
noncomputable section
open Classical
open scoped BigOperators
def holantGridLanguage {σ : Sig} (T : Rel σ Bool) : Lang := fun x =>
    ∃ (E : Nat) (vs : List (Atom σ (Fin E))) (ends : Fin E → Fin vs.length × Fin vs.length),
      x = unary vs.length ++ unary E ++ (allFin (fun e => code (ends e).1.val ++ code (ends e).2.val)).flatten
        ++ seqCode (atomBits (fun i => code i.val)) vs ∧
      (∀ e, (ends e).1 ≠ (ends e).2 ∧ ∀ i : Fin vs.length,
        ((∃ j, (vs.get i).arguments j=e) ↔ i=(ends e).1 ∨ i=(ends e).2)) ∧
      (∀ a ∈ vs, Function.Injective a.arguments) ∧
      ∃ a : Fin E → Bool, ∀ t ∈ vs, holds T a t

def deltaMatroidRelation {r : Nat} (R : (Fin r → Bool) → Prop) : Prop :=
  (∃ x, R x) ∧ ∀ x y, R x → R y → ∀ i, x i ≠ y i →
    ∃ j, x j ≠ y j ∧ R (fun k => if k = i ∨ k = j then y k else x k)

def deltaMatroidEdgeCSP : Prop :=
  ∀ (σ : Sig), (∀ r ∈ σ, 0 < r) → ∀ T : Rel σ Bool,
    (∀ i, deltaMatroidRelation (T i)) → inP (holantGridLanguage T)
end
end TCS500.Full.D

noncomputable def TCS500_Target_6748 : Prop := TCS500.Full.D.deltaMatroidEdgeCSP


