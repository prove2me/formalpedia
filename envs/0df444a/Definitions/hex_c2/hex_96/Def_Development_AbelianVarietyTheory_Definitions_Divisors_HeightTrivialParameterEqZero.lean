-- Prove2me | Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T19:16:41.507723+00:00
-- url     : https://prove2.me/theorems/c29668e0-5685-5d98-a733-3dba1a796768
-- title:
--   Height Trivial Parameter Eq Zero
-- statement:
--   Definitions and structural lemmas for Height Trivial Parameter Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HeightTrivialParameterEqZero.lean

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published.CharAboveModel
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD
namespace GlobalTheory.ExpFrame.Tests
section Jumps
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
end Jumps
section RankOne
variable (l : ℕ) [Fact l.Prime]
def parOne : Par := { k := 1, m := 0, t := 1, f := 1, n := 1, Nr := 1, L := 0, x := 1, b' := 1, η := 0, S := -3 }
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
def invFrame : Frame l Unit 1 where
  O := ℤ_[l]
  emb := Inhab.embZ l
  G := GL (Fin 1) ℤ_[l]
  Γ := ⊤
  K := ⊤
  kap := MonoidHom.pi fun _ => (⊤ : Subgroup (GL (Fin 1) ℤ_[l])).subtype
  chi := 1
  I := Unit
  tr _ := {1}
  cst _ := 1
end RankOne
section Small
end Small
end GlobalTheory.ExpFrame.Tests
end


