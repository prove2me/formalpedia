-- Prove2me | Definitions.hex_81.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:51:14.393902+00:00
-- url     : https://prove2.me/theorems/814f3ead-3e33-539d-837d-ae1d7a165da1
-- title:
--   ZD
-- statement:
--   Definitions and structural lemmas for ZD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean

import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
def Compat (eB : Per.Bcris l ≃+* Per6.Bcris l) (eD : Per.BdR l ≃+* Per6.BdR l) (eP : Per.BdRp l ≃+* Per6.BdRp l) :
    Prop :=
    (∀ z : ℤ_[l], eB (Per.zB l z) = Per6.zB l z) ∧
    (∀ z : ℤ_[l], eD (Per.zD l z) = Per6.zD l z) ∧
    (∀ y : Per.BdRp l, eD (algebraMap (Per.BdRp l) (Per.BdR l) y) = algebraMap (Per6.BdRp l) (Per6.BdR l) (eP y)) ∧
    (∀ y : Per.BdRp l, Per6.θD l (eP y) = Per.θD l y) ∧
    (∀ (g : GQ l) (b : Per.Bcris l), eB (Per.σB g b) = Per6.σB g (eB b)) ∧
    (∀ (g : GQ l) (x : Per.BdR l), eD (Per.σD g x) = Per6.σD g (eD x)) ∧
    (∀ b : Per.Bcris l, eB (Per.φB l b) = Per6.φB l (eB b)) ∧
    (∀ f : Per.Bcris l →+* Per.BdR l, Per.IsCrisDR l f ↔ Per6.IsCrisDR l ((eD.toRingHom.comp f).comp eB.symm.toRingHom)) ∧
    (∀ (a : ℤ) (x : Per.BdR l), x ∈ Per.FilD l a ↔ eD x ∈ Per6.FilD l a) ∧
    (∀ {P : LocPrime l} (AI : LocAinf l P) (y : Per.BdRp l), Per.IsLog l AI.ε y ↔ Per6.IsLog l AI.ε (eP y)) ∧
    (∀ a : Ainf l, eB (Per.aB l a) = Per6.aB l a)
def Cmp : Prop :=
  ∃ (eB : Per.Bcris l ≃+* Per6.Bcris l) (eD : Per.BdR l ≃+* Per6.BdR l) (eP : Per.BdRp l ≃+* Per6.BdRp l),
    Compat l eB eD eP
variable {l} {eB : Per.Bcris l ≃+* Per6.Bcris l} {eD : Per.BdR l ≃+* Per6.BdR l} {eP : Per.BdRp l ≃+* Per6.BdRp l}
end Formalism.BasicNotions.CmpTie


