-- Prove2me | solution 1 for LaarakkerOttenVanDenBerg2026.V2.model_category_results
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-29T19:00:07.964134+00:00
-- url     : https://prove2.me/submissions/2a33dc81-c31b-4291-a504-aabeff2a1ad2

import Definitions.hex_b5.hex_c7.Def_LaarakkerOttenVanDenBerg2026_ModelRevision2

open CategoryTheory
open LaarakkerOttenVanDenBerg2026.V2

universe u

theorem solution :
    Nonempty (PER ≌ Modest.{u}) ∧
    Nonempty (modestReflection.{u} ⊣ modestInclusion.{u}) ∧
    ∀ (A : Assembly.{u}) (B : A.Carrier → Assembly.{u}),
      (∀ a, Assembly.IsModest (B a)) → Assembly.IsModest (Assembly.pi A B) :=
  ⟨⟨liftedPerModestEquivalence⟩, ⟨reflectionAdjunction⟩, Assembly.pi_isModest⟩
