-- Prove2me | solution 1 for PeterfalviProblem.FrobFam.comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:39:21.91392+00:00
-- url     : https://prove2.me/submissions/80253e7a-70f4-4ce7-8e41-10b3a6d4ab04

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_b9.hex_0a.Thm_PeterfalviProblem_SkewPair_comp

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.FrobFam
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.FrobFam
theorem _root_.solution {A B C X₁ Y₁ X₂ Y₂ : GaloisField p q} (h₁ : FrobFam data e A B X₁ Y₁)
    (h₂ : FrobFam data e B C X₂ Y₂) : FrobFam data e A C (X₁ + X₂) (Y₁ + Y₂) := by
  intro j
  have hcomp := (h₁ j).comp (h₂ j)
  rwa [← add_pow_char_pow, ← add_pow_char_pow] at hcomp
end PeterfalviProblem.FrobFam
