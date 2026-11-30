-- Prove2me | Definitions.hex_4e.hex_f0.Def_ZFC_image_map
-- name    : ZFC_image_map
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:32:34.26589+00:00
-- url     : https://prove2.me/theorems/4ef01497-edfd-5a65-968b-6b12afdfd91a
-- title:
--   Image and graph (`map`) of a definable ZFC function
-- statement:
--   Definable functions as sets: the **image** `image f x` of a definable function $f$ on $x$, its insertion lemma `image.mk` and characterization `mem_image`, and the **graph** `map f x`, which sends $a \in x$ to the pair $(a, f\,a)$. Together with `ZFC_pair_prod` this realizes functions inside the model.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_67.hex_81.Def_ZFC_core
import Definitions.hex_2a.hex_09.Def_ZFC_definable
import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod

/-!
# Image and graph (`map`) of a definable ZFC function

Transplanted verbatim from `Mathlib/SetTheory/ZFC/Basic.lean`
(mathlib4, commit 2dc7c52a612156bc7b283c0c429483a9529a5d29), with every declaration placed in the mission
namespace `ZFC` (Mathlib's own `ZFSet` namespace is deliberately not imported
by mission files).
-/

universe u

namespace ZFC

variable {x y z : ZFC.{u}}

open PSet

/-- The image of a (definable) ZFC set function -/
def image (f : ZFC → ZFC) [Definable₁ f] : ZFC → ZFC :=
  let r := Definable₁.out f
  Quotient.map (PSet.image r)
    fun _ _ e =>
      Mem.ext fun _ =>
        (mem_image (fun _ _ ↦ Definable₁.out_equiv _)).trans <|
          Iff.trans
              ⟨fun ⟨w, h1, h2⟩ => ⟨w, (Mem.congr_right e).1 h1, h2⟩, fun ⟨w, h1, h2⟩ =>
                ⟨w, (Mem.congr_right e).2 h1, h2⟩⟩ <|
            (mem_image (fun _ _ ↦ Definable₁.out_equiv _)).symm

theorem image.mk (f : ZFC.{u} → ZFC.{u}) [Definable₁ f] (x) {y} : y ∈ x → f y ∈ image f x :=
  Quotient.inductionOn₂ x y fun ⟨_, _⟩ _ ⟨a, ya⟩ => by
    simp only [mk_eq, ← Definable₁.mk_out (f := f)]
    exact ⟨a, Definable₁.out_equiv f ya⟩

@[simp]
theorem mem_image {f : ZFC.{u} → ZFC.{u}} [Definable₁ f] {x y : ZFC.{u}} :
    y ∈ image f x ↔ ∃ z ∈ x, f z = y :=
  Quotient.inductionOn₂ x y fun ⟨_, A⟩ _ =>
    ⟨fun ⟨a, ya⟩ => ⟨⟦A a⟧, Mem.mk A a, ((Quotient.sound ya).trans Definable₁.mk_out).symm⟩,
      fun ⟨_, hz, e⟩ => e ▸ image.mk _ _ hz⟩

/-- Graph of a function: `map f x` is the ZFC function which maps `a ∈ x` to `f a` -/
def map (f : ZFC → ZFC) [Definable₁ f] : ZFC → ZFC :=
  image fun y => pair y (f y)

end ZFC


