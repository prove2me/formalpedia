-- Prove2me | Definitions.hex_a6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTorsionFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTorsionFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T22:39:41.972789+00:00
-- url     : https://prove2.me/theorems/a61a612a-afec-5c5d-a3ef-e7c84572dad1
-- title:
--   Exists Universal Torsion Family
-- statement:
--   Definitions and structural lemmas for Exists Universal Torsion Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalTorsionFamily.lean

import Mathlib
import Definitions.hex_94.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompPowPts
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
namespace GlobalTheory.TorsionFamily
section General
variable {S : Scheme.{0}}
noncomputable def torsionLift (G : Over S) [GrpObj G] {T : Over S} (f : T ⟶ G) (n : ℕ) (hf : f ^ n = 1) :
    T ⟶ torsion G n :=
  pullback.lift f (toUnit T) (by rw [GlobalTheory.GrpTangent.comp_mulN, hf, Hom.one_def])
noncomputable def fpow (X : Over S) : ℕ → Over S
  | 0 => 𝟙_ (Over S)
  | k + 1 => X ⊗ fpow X k
noncomputable def fproj (X : Over S) : (k : ℕ) → Fin k → (fpow X k ⟶ X)
  | 0 => fun i => i.elim0
  | k + 1 => fun i => Fin.cases (fst X (fpow X k)) (fun j => snd X (fpow X k) ≫ fproj X k j) i
noncomputable def flift (X : Over S) {T : Over S} : (k : ℕ) → (Fin k → (T ⟶ X)) → (T ⟶ fpow X k)
  | 0 => fun _ => toUnit T
  | k + 1 => fun f => lift (f 0) (flift X k (fun j => f j.succ))
end General
end GlobalTheory.TorsionFamily


